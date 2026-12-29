module
public import EarlyColors.Upper
public import EarlyColors.Ranks

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {k : ℕ} (G : Graph V)

/-- false: initial degree. true: degree in the remaining induced graph. -/
def key (d : Bool) (s : Finset V) (v : V) :=
  if d then G.deg v - (G.N v ∩ s).card else G.deg v

theorem residual (s : Finset V) (v : V) : G.key true s v = (G.N v \ s).card := by
  simp only [key,ite_true,deg]
  rw [← sdiff_inter_self_left (G.N v) s,card_sdiff_of_subset inter_subset_left]

structure Win (d : Bool) (ρ : V → ℕ) (f : V → Fin k) (s : Finset V) (v : V) : Prop where
  out : v ∉ s
  sat : ∀ u, u ∉ s → G.sat f s u ≤ G.sat f s v
  key : ∀ u, u ∉ s → G.sat f s u = G.sat f s v → G.key d s u ≤ G.key d s v
  rank : ∀ u, u ∉ s → G.sat f s u = G.sat f s v → G.key d s u = G.key d s v → ρ u ≤ ρ v

variable [Fintype V]
inductive Trace (d : Bool) (ρ : V → ℕ) (f : V → Fin k) : Finset V → ℕ → Prop where
 | done : Trace d ρ f univ 0
 | step {s : Finset V} {v : V} {m : ℕ} : G.Win d ρ f s v →
     Trace d ρ f (insert v s) m → Trace d ρ f s (G.price f s v + m)

variable {G} {d : Bool} {ρ : V → ℕ} {f : V → Fin k} {s : Finset V} {u v : V} {m : ℕ}
omit [Fintype V] in
theorem Win.margin (h : G.Win d ρ f s v) (off : u ∉ s)
    (tie : G.sat f s u = G.sat f s v) {c : ℕ}
    (few : (G.N u ∩ s).card ≤ G.sat f s u + c) : G.deg u ≤ G.deg v + c := by
  have cmp := h.key u off tie
  have a : G.sat f s v ≤ (G.N v ∩ s).card := card_image_le
  have b : (G.N v ∩ s).card ≤ G.deg v := card_le_card inter_subset_left
  unfold Graph.key at cmp
  split at cmp <;> omega

omit [Fintype V] in
theorem Win.tight (h : G.Win d ρ f s v) (off : u ∉ s)
    (tie : G.sat f s u = G.sat f s v)
    (few : (G.N u ∩ s).card ≤ G.sat f s u) : G.deg u ≤ G.deg v :=
  h.margin (c := 0) off tie few

omit [Fintype V] in
theorem Win.best (h : G.Win d ρ f s v) (off : u ∉ s)
    (tie : G.sat f s u = G.sat f s v)
    (few : (G.N u ∩ s).card ≤ G.sat f s u) (deg : G.deg v ≤ G.deg u)
    (ord : ρ v ≤ ρ u) (inj : Function.Injective ρ) : v = u := by
  have a : G.sat f s v ≤ (G.N v ∩ s).card := card_image_le
  have b := h.key u off tie
  apply inj
  apply Nat.le_antisymm ord
  apply h.rank u off tie
  unfold Graph.key at b ⊢
  split_ifs at * <;> omega

theorem Trace.pop (r : G.Trace d ρ f s m) (off : u ∉ s) :
    ∃ v t, G.Win d ρ f s v ∧ G.Trace d ρ f (insert v s) t ∧ m = G.price f s v + t := by
  cases r with
  | done => exact False.elim (off (mem_univ _))
  | step h t => exact ⟨_,_,h,t,rfl⟩

theorem Trace.bound (r : G.Trace d ρ f s m) : m + (s.image f).card ≤ k := by
  induction r with
  | done => simpa using card_finset_fin_le ((univ : Finset V).image f)
  | @step s v _ _ _ ih => have := G.price_bound f s v; omega

theorem Trace.original (r : G.Trace false ρ f s m) (inj : Function.Injective ρ) :
    G.Ranked f ρ s m := by
  induction r with
  | done => exact .done
  | @step s v _ w _ ih =>
    refine .step ⟨w.out,fun u o => ⟨w.sat u o,w.key u o⟩⟩ ?_ ih
    intro u o ne a b
    exact lt_of_le_of_ne (w.rank u o a b) (fun e => ne (inj e))

theorem Ranked.trace (r : G.Ranked f ρ s m) : G.Trace false ρ f s m := by
  induction r with
  | done => exact .done
  | @step s v _ w top _ ih =>
    refine .step ⟨w.1,fun u o => (w.2 u o).1,fun u o => (w.2 u o).2,?_⟩ ih
    intro u o a b
    by_cases h : u = v
    · exact le_of_eq (congrArg ρ h)
    exact (top u o h a b).le

theorem via (G : Graph V) (d : Bool) (ρ : V → ℕ) (f : V → Fin k) (s : Finset V) :
    ∃ m, G.Trace d ρ f s m := by
  by_cases e : s = univ
  · subst s; exact ⟨_,.done⟩
  have ex : (univ \ s).Nonempty := by
    obtain ⟨u,hu,off⟩ := not_subset.mp (show ¬univ ⊆ s from fun h => e (eq_univ_of_forall (fun i => h (mem_univ i))))
    exact ⟨u,mem_sdiff.mpr ⟨hu,off⟩⟩
  obtain ⟨a,ma,sa⟩ := exists_max_image _ (G.sat f s) ex
  let L := (univ \ s).filter fun u => G.sat f s u = G.sat f s a
  obtain ⟨b,mb,sb⟩ := exists_max_image L (G.key d s)
    (show L.Nonempty from ⟨a,mem_filter.mpr ⟨ma,rfl⟩⟩)
  let M := L.filter fun u => G.key d s u = G.key d s b
  obtain ⟨v,mv,sv⟩ := exists_max_image M ρ (show M.Nonempty from ⟨b,mem_filter.mpr ⟨mb,rfl⟩⟩)
  obtain ⟨vl,kv⟩ := mem_filter.mp mv
  obtain ⟨vs,ev⟩ := mem_filter.mp vl
  have o := (mem_sdiff.mp vs).2
  have inn (u) (off : u ∉ s) : u ∈ univ \ s := mem_sdiff.mpr ⟨mem_univ _,off⟩
  have win : G.Win d ρ f s v := ⟨o,fun u h => (sa _ (inn _ h)).trans_eq ev.symm,
    fun u h t => (sb u (mem_filter.mpr ⟨inn _ h,t.trans ev⟩)).trans_eq kv.symm,
    fun u h t z => sv u (mem_filter.mpr ⟨mem_filter.mpr ⟨inn _ h,t.trans ev⟩,z.trans kv⟩)⟩
  obtain ⟨n,run⟩ := via G d ρ f (insert v s)
  exact ⟨_,.step win run⟩
termination_by Fintype.card V - s.card
decreasing_by have := card_insert_of_notMem o; have := card_le_univ (insert v s); omega

omit [Fintype V] in
theorem Win.head (h : G.Win d ρ f ∅ v) (maxi : ∀ w, w ≠ u → G.deg w < G.deg u) :
    v = u := by
  by_contra ne
  exact (maxi v ne).not_ge (h.tight (notMem_empty u) (by simp [Graph.sat,seen]) (by simp))

omit [Fintype V] in
theorem Win.next (h : G.Win d ρ f {u} v) {y : V} (ed : y ∈ G.N u)
    (maximum : ∀ w ∈ G.N u, w ≠ y → G.deg w < G.deg y) : v = y := by
  have e := G.symm _ _ ed
  have o : y ∉ ({u} : Finset V) := by simpa using (show y ≠ u from fun a => G.loopless u (a ▸ ed))
  have a := h.sat y o
  rw [sat_single,sat_single,ite_eq_left e] at a
  by_cases b : u ∈ G.N v
  · by_contra ne
    exact (maximum v (G.symm _ _ b) ne).not_ge
      (h.tight o (by simp [sat_single,e,b]) (by simp [sat_single,e]))
  simp [b] at a

theorem Trace.two (run : G.Trace d ρ f ∅ m) {x y : V} (edge : y ∈ G.N x)
    (first : ∀ w, w ≠ x → G.deg w < G.deg x)
    (second : ∀ w ∈ G.N x, w ≠ y → G.deg w < G.deg y) :
    G.Trace d ρ f {y,x} m := by
  obtain ⟨u,n,w,r,e⟩ := run.pop (notMem_empty x)
  obtain rfl := w.head first
  obtain ⟨v,t,b,q,j⟩ := r.pop (u := y) (by simpa using (show y ≠ u from fun a => G.loopless u (a ▸ edge)))
  obtain rfl := b.next edge second
  have f0 : G.price f ∅ u = 0 := by simp [price]
  have f1 : G.price f {u} v = 0 := by simp [price,seen,G.symm _ _ edge]
  have em : m = t := by simp_all
  exact em.symm ▸ q

end EarlyColors.Graph
