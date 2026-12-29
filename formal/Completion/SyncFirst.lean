module
public import Completion.SyncEdge
public import Completion.PrefixRoute

@[expose] public section
namespace EarlyColors.Graph.Sync
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G H : Graph V} {k : ℕ}
  {f : V → Fin k} {s : Finset V} {v u a y : V} {ρ : V → ℕ} {d : Bool}

inductive Common (G H : Graph V) (d : Bool) (ρ : V → ℕ) (f : V → Fin k) :
    Finset V → Prop where
  | nil : Common G H d ρ f ∅
  | next {s : Finset V} {v : V} :
    Common G H d ρ f s → H.Win d ρ f s v → G.Win d (fun _ => 0) f s v →
    H.seen f s v = G.seen f s v → H.price f s v = 0 → Common G H d ρ f (insert v s)

theorem Common.route (c : Common G H false ρ f s) : Growth.Route G f s := by
  induction c with
  | nil => exact .empty
  | next _ _ w _ _ ih => exact .step ih ⟨w.out,fun u h => ⟨w.sat u h,w.key u h⟩⟩

variable [Fintype V]

def Maximal (G : Graph V) (d : Bool) (f : V → Fin k) : Prop :=
  ∀ m, G.Trace d (fun _ => 0) f ∅ m → m+2=k

theorem Common.prepend (c : Common G H d ρ f s) {m : ℕ}
    (r : G.Trace d (fun _ => 0) f s m) : G.Trace d (fun _ => 0) f ∅ m := by
  induction c with
  | nil => exact r
  | @next t w _ _ p eq z ih =>
    have a : G.price f t w = 0 := by simpa only [price,eq] using z
    have b := Trace.step p r
    rw [a,zero_add] at b
    exact ih b

theorem Common.atMost (c : Common G H d ρ f s) (M : Maximal G d f) :
    (s.image f).card ≤ 2 := by
  obtain ⟨m,r⟩ := G.via d (fun _ => 0) f s
  have := M m (c.prepend r)
  have := r.bound
  omega

structure Hit (G H : Graph V) (d : Bool) (ρ : V → ℕ) (f : V → Fin k) (s : Finset V)
    (a y : V) : Prop where
  past : Common G H d ρ f s
  first : a ∈ s
  win : H.Win d ρ f s y
  rest : H.Trace d ρ f (insert y s) 0
  zero : H.price f s y = 0
  missing : f a ∉ G.seen f s y
  add : H.seen f s y = insert (f a) (G.seen f s y)

theorem necessary {s : Finset V} (E : Added G H a y) (last : Last ρ a y) (M : Maximal G d f)
    (hk : 3 ≤ k) (c : Common G H d ρ f s) (r : H.Trace d ρ f s 0) :
    ∃ t, s ⊆ t ∧ (Hit G H d ρ f t a y ∨ Hit G H d ρ f t y a) := by
  have ne : s ≠ univ := by
    rintro rfl
    have := M 0 (c.prepend .done)
    omega
  obtain ⟨u,_,off⟩ := not_subset.mp (show ¬univ ⊆ s from
    fun h => ne (eq_univ_of_forall (fun i => h (mem_univ i))))
  obtain ⟨v,m,w,tail,eq⟩ := r.pop off
  have z : H.price f s v = 0 := by omega
  have mz : m = 0 := by omega
  subst m
  by_cases seen : H.seen f s v = G.seen f s v
  · obtain ⟨t,sub,q⟩ := necessary E last M hk (.next c w (E.replay last w seen) seen z) tail
    exact ⟨t,(subset_insert v s).trans sub,q⟩
  refine ⟨s,Subset.rfl,?_⟩
  by_cases vy : v = y
  · subst v
    obtain ⟨h,n,i⟩ := E.change_at seen
    exact .inl ⟨c,h,w,tail,z,n,i⟩
  by_cases va : v = a
  · subst v
    obtain ⟨h,n,i⟩ := E.flip.change_at seen
    exact .inr ⟨c,h,w,tail,z,n,i⟩
  exact False.elim (seen (by simp [Graph.seen,E.unchanged va vy]))
termination_by Fintype.card V - s.card
decreasing_by
  have := card_insert_of_notMem w.out
  have := card_le_univ (insert v s)
  omega

theorem first_hit (E : Added G H a y) (last : Last ρ a y) (M : Maximal G d f)
    (hk : 3 ≤ k) (r : H.Trace d ρ f ∅ 0) :
    ∃ s, Hit G H d ρ f s a y ∨ Hit G H d ρ f s y a := by
  obtain ⟨t,_,q⟩ := necessary E last M hk .nil r
  exact ⟨t,q⟩

theorem Hit.alternatives (p : Hit G H d ρ f s a y) (M : Maximal G d f) (hf : H.Proper f) :
    (s.image f).card ≤ 2 ∧
    ((G.seen f s y = ∅ ∧ f y ≠ f a ∧
        ((s.image f).card = 1 ∧ f y ∉ s.image f ∨ f y ∈ s.image f)) ∨
     (G.sat f s y = 1 ∧ (s.image f).card = 2 ∧ f y ∉ s.image f)) := by
  have b := p.past.atMost M
  have sub : H.seen f s y ⊆ s.image f := image_subset_image inter_subset_right
  have no : f y ∉ H.seen f s y := by
    intro m
    obtain ⟨u,h,e⟩ := mem_image.mp m
    exact hf _ _ (mem_inter.mp h).1 e
  have sat := card_le_card sub
  have neq : f y ≠ f a := by
    rw [p.add] at no
    exact fun e => no (mem_insert.mpr (.inl e))
  rw [p.add,card_insert_of_notMem p.missing] at sat
  refine ⟨b,?_⟩
  by_cases h : G.seen f s y = ∅
  · refine .inl ⟨h,neq,?_⟩
    by_cases old : f y ∈ s.image f
    · exact .inr old
    have all : s.image f ⊆ H.seen f s y := by
      intro i hi
      by_contra m
      have t : (s.image f \ H.seen f s y).Nonempty := ⟨i,mem_sdiff.mpr ⟨hi,m⟩⟩
      have z := p.zero
      simp [price,old,t] at z
    rw [p.add,h] at all
    have ub := card_le_card all
    simp at ub
    exact .inl ⟨by omega,old⟩
  have nz : 0 < (G.seen f s y).card := card_pos.mpr (ne_empty_iff_nonempty.mp h)
  have eq := eq_of_subset_of_card_le sub (by rw [p.add,card_insert_of_notMem p.missing]; omega)
  exact .inr ⟨by unfold Graph.sat; omega,by omega,eq ▸ no⟩

theorem Hit.second_or_third (p : Hit G H d ρ f s a y) (M : Maximal G d f)
    (third : ∀ t, Common G H d ρ f t → 3 ≤ t.card → 3 ≤ (t.image f).card) :
    s.card + 1 = 2 ∨ s.card + 1 = 3 := by
  have b := p.past.atMost M
  have z : 0 < s.card := card_pos.mpr ⟨a,p.first⟩
  have n := third s p.past
  omega

theorem Hit.prefix_length {e b : ℕ} (p : Hit G H false ρ f s a y) (M : Maximal G false f)
    (h : G.Hard f) (size : Fintype.card V = 2*k+e) (hb : 1 ≤ b) (hs : 2 ≤ s.card) :
    k + (e+1)*s.card ≤ (e+1)*(e+8+10*b+(e+2)/b)+5 := by
  have le := p.past.atMost M
  have route := p.past.route
  have lower : 2 ≤ (s.image f).card := by
    cases route with
    | empty => simp at hs
    | @step t v _ w =>
      rw [card_insert_of_notMem w.1] at hs
      obtain ⟨i,hi⟩ := card_pos.mp (Growth.linked_step h.conn w (card_pos.mp (by omega)))
      obtain ⟨x,hx,eq⟩ := mem_image.mp hi
      have sub : ({f x,f v} : Finset (Fin k)) ⊆ (insert v t).image f :=
        insert_subset (mem_image_of_mem _ (mem_insert_of_mem (mem_inter.mp hx).2))
          (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_insert_self _ _)))
      simpa [h.proper v x (mem_inter.mp hx).1] using card_le_card sub
  exact Growth.prefix_estimate h size route (by omega) hb
end EarlyColors.Graph.Sync
