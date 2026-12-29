module
public import EarlyColors.Model

@[expose] public section

namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ} {x y : V}
  {A B : Finset V} {f : V → Fin k}

/-- A (k-1)-clique with a common neighbor determines a unique missing color. -/
theorem missing (hf : G.Proper f) (ca : G.Clique A)
    (sz : A.card + 1 = k) (xA : A ⊆ G.N x) {c : Fin k}
    (hc : c ∉ A.image f) : c = f x := by
  have hx : f x ∉ A.image f := by
    intro h
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    exact hf x a (xA ha) e
  by_contra ne
  have h := card_finset_fin_le (insert c (insert (f x) (A.image f)))
  rw [card_insert_of_notMem (by simp [ne,hc]),card_insert_of_notMem hx,
      card_image_of_injOn (G.clique_inj hf ca)] at h
  omega

theorem twins (hf : G.Proper f) (ca : G.Clique A) (sz : A.card + 1 = k)
    (xA : A ⊆ G.N x) (yA : A ⊆ G.N y) : f y = f x := by
  apply missing hf ca sz xA
  intro h
  obtain ⟨a,ha,e⟩ := mem_image.mp h
  exact hf y a (yA ha) e

/-- Combined certificate for both constructions. -/
theorem exclude (hf : G.Proper f) (ca : G.Clique A) (cb : G.Clique B)
    (sa : A.card + 1 = k) (sb : B.card + 1 = k) (xA : A ⊆ G.N x)
    (cover : (∀ a ∈ A, ∃ z, B ⊆ G.N z ∧ a ∈ G.N z) ∨
             (∀ b ∈ B, ∃ z, A ⊆ G.N z ∧ b ∈ G.N z)) :
    f x ∉ B.image f := by
  intro bad
  obtain ⟨b,hb,eb⟩ := mem_image.mp bad
  rcases cover with h | h
  · have ha0 : A.Nonempty := by
      by_contra h0
      have e := not_nonempty_iff_eq_empty.mp h0
      have h1 : 0 < B.card := card_pos.mpr ⟨b,hb⟩
      simp [e] at sa
      omega
    obtain ⟨a,ha⟩ := ha0
    obtain ⟨z,hz,_⟩ := h a ha
    have hz0 : f z ∉ A.image f := by
      intro mem
      obtain ⟨w,hw,ew⟩ := mem_image.mp mem
      obtain ⟨u,hu,huw⟩ := h w hw
      exact hf u w huw (ew.trans (twins hf cb sb hz hu).symm)
    exact hf z b (hz hb) (eb.trans (missing hf ca sa xA hz0).symm)
  · obtain ⟨u,hu,hub⟩ := h b hb
    exact hf u b hub (eb.trans (twins hf ca sa xA hu).symm)

/-- Conditions on edges and degrees only, with no quantification over runs. -/
structure Frame (G : Graph V) (x y : V) (B : Finset V) : Prop where
  notB : x ∉ B
  inB : y ∈ B
  edge : y ∈ G.N x
  cl : G.Clique B
  first : ∀ u, u ≠ x → G.deg u < G.deg x
  second : ∀ u ∈ G.N x, u ≠ y → G.deg u < G.deg y
  one : ∀ u, x ∈ G.N u → y ∉ G.N u
  apart : ∀ r ∈ B, r ≠ y → x ∉ G.N r
  priority : ∀ r ∈ B, r ≠ y → ∀ u, u ∉ B → u ≠ x →
    x ∈ G.N u ∨ y ∈ G.N u → G.deg u < G.deg r

namespace Frame
variable (H : G.Frame x y B)
include H

theorem head {v : V} (hv : G.Choice f ∅ v) : v = x := by
  by_contra e
  exact (H.first v e).not_ge ((hv.2 x (notMem_empty _)).2 (by simp [sat,seen]))

theorem second_choice {v : V} (hv : G.Choice f {x} v) : v = y := by
  have yn := G.symm _ _ H.edge
  have yx : y ∉ ({x} : Finset V) := by
    simp only [mem_singleton]
    intro e
    exact G.loopless x (e ▸ H.edge)
  obtain ⟨h, hd⟩ := hv.2 y yx
  by_cases xv : x ∈ G.N v
  · by_contra ne
    exact (H.second v (G.symm _ _ xv) ne).not_ge
      (hd (by simp [sat_single,yn,xv]))
  · simp [sat_single,yn,xv] at h

theorem pick {T : Finset V} (hf : G.Proper f) (sub : T ⊆ B) (hy : y ∈ T)
    {r : V} (hr : r ∈ B) (rt : r ∉ T) {v : V}
    (hv : G.Choice f (insert x T) v) : v ∈ B := by
  have nr : r ≠ y := fun e => rt (e.symm ▸ hy)
  have rx : r ∉ insert x T := by
    simp only [mem_insert,not_or]
    exact ⟨fun e => H.notB (e ▸ hr),rt⟩
  have low : T.card ≤ G.sat f (insert x T) r := by
    have c : T.image f ⊆ G.seen f (insert x T) r := by
      apply image_subset_image
      intro w hw
      exact mem_inter.mpr ⟨H.cl r hr w (sub hw) (fun e => rt (e.symm ▸ hw)),mem_insert_of_mem hw⟩
    have ht := card_le_card c
    rw [card_image_of_injOn (G.clique_inj hf
        (show G.Clique T from fun u hu w hw => H.cl u (sub hu) w (sub hw)))] at ht
    exact ht
  have hvx : v ≠ x := fun e => hv.1 (mem_insert.mpr (.inl e))
  obtain ⟨ge,hd⟩ := hv.2 r rx
  have hi : T.card ≤ (G.N v ∩ insert x T).card :=
    (low.trans ge).trans card_image_le
  have ct : (insert x T).card = T.card + 1 :=
    card_insert_of_notMem (fun h => H.notB (sub h))
  have strict : (G.N v ∩ insert x T).card < (insert x T).card := by
    apply card_lt_card
    refine ⟨inter_subset_right, fun back => ?_⟩
    have hx := (mem_inter.mp (back (mem_insert_self _ _))).1
    have hy' := (mem_inter.mp (back (mem_insert_of_mem hy))).1
    exact H.one v hx hy'
  have sx : G.sat f (insert x T) v ≤ (G.N v ∩ insert x T).card := card_image_le
  have hit : x ∈ G.N v ∨ y ∈ G.N v := by
    by_cases hx : x ∈ G.N v
    · exact .inl hx
    by_cases hy' : y ∈ G.N v
    · exact .inr hy'
    have lt : (G.N v ∩ insert x T).card < T.card := by
      apply card_lt_card
      constructor
      · intro w hw
        obtain ⟨a,b⟩ := mem_inter.mp hw
        rcases mem_insert.mp b with e|e
        · exact False.elim (hx (e ▸ a))
        · exact e
      · exact fun back => hy' (mem_inter.mp (back hy)).1
    omega
  by_contra out
  exact (H.priority r hr nr v out hvx hit).not_ge (hd (by omega))

variable [Fintype V]

theorem finish (hf : G.Proper f) (ex : f x ∉ B.image f) (T : Finset V)
    (sub : T ⊆ B) (hy : y ∈ T) {m : ℕ} (r : G.Run f (insert x T) m) :
    B.card ≤ m + T.card := by
  by_cases eq : B ⊆ T
  · exact (card_le_card eq).trans (by omega)
  obtain ⟨u,hu,hut⟩ := not_subset.mp eq
  have ux : u ∉ insert x T := by
    simp only [mem_insert,not_or]
    exact ⟨fun e => H.notB (e ▸ hu), hut⟩
  obtain ⟨v,n,hv,rest,hm⟩ := G.uncons r ux
  have vb := H.pick hf sub hy hu hut hv
  have vt : v ∉ T := fun h => hv.1 (mem_insert_of_mem h)
  have nv : v ≠ y := fun e => vt (e.symm ▸ hy)
  have fresh : f v ∉ (insert x T).image f := by
    intro h
    obtain ⟨w,hw,ew⟩ := mem_image.mp h
    rcases mem_insert.mp hw with e|e
    · subst w
      exact ex (mem_image.mpr ⟨v,vb,ew.symm⟩)
    · exact vt (G.clique_inj hf H.cl (sub e) vb ew ▸ e)
  have free : f x ∉ G.seen f (insert x T) v := by
    intro h
    obtain ⟨w,hw,ew⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_inter.mp hw
    rcases mem_insert.mp b with e|e
    · exact H.apart v vb nv (e ▸ a)
    · exact ex (mem_image.mpr ⟨w, sub e, ew⟩)
  have pr : G.price f (insert x T) v = 1 := by
    unfold price
    apply ite_eq_left
    exact ⟨fresh, f x, mem_sdiff.mpr ⟨mem_image_of_mem f (mem_insert_self _ _), free⟩⟩
  have sub' : insert v T ⊆ B := insert_subset vb sub
  have more : (insert v T).card = T.card + 1 := card_insert_of_notMem vt
  have lim := card_le_card sub'
  rw [insert_comm] at rest
  have ih := finish hf ex (insert v T) sub' (mem_insert_of_mem hy) rest
  omega
termination_by B.card - T.card
decreasing_by omega

theorem exact_budget (hf : G.Proper f) (ex : f x ∉ B.image f) (size : B.card + 1 = k)
    {m : ℕ} (r : G.Run f ∅ m) : m + 2 = k := by
  obtain ⟨v,a,hv,r1,e1⟩ := G.uncons r (notMem_empty x)
  have ev := H.head hv
  subst v
  have yx : y ∉ ({x} : Finset V) := by
    simp only [mem_singleton]
    intro e
    exact H.notB (e ▸ H.inB)
  change G.Run f {x} a at r1
  obtain ⟨u,b,hu,r2,e2⟩ := G.uncons r1 yx
  have eu := H.second_choice hu
  subst u
  have p0 : G.price f ∅ x = 0 := by simp [price]
  have p1 : G.price f {x} y = 0 := by
    have e := G.symm _ _ H.edge
    simp [price,seen,e]
  have hi := G.cost_bound r2
  have small : ((insert y {x} : Finset V).image f).card = 2 := by
    have ny := hf x y H.edge
    simp [ny]
  rw [show (insert y {x} : Finset V) = insert x {y} by ext; simp [or_comm]] at r2
  have lo := H.finish hf ex {y} (singleton_subset_iff.mpr H.inB) (mem_singleton_self _) r2
  rw [card_singleton] at lo
  omega

end Frame
end EarlyColors.Graph
