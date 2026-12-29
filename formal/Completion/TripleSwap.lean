module
public import Completion.TripleLimit

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}
namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F

theorem size (m : w ∈ T) : (cls f (f w)).card = 3 := (mem_filter.mp (F.touch w m).2.2).2

theorem nonroot (m : w ∈ T) : f w ∉ ({y,x} : Finset V).image f :=
  (mem_filter.mp (mem_filter.mp (F.touch w m).2.2).1).2.1

include D
theorem bills (m : w ∈ T) : J w ⊆ targets G f w := by
  classical
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,((F.privateFor _ m _ hj).1.self D.book.good).2.2.2⟩

theorem excess (m : w ∈ T) :
    (targets G f w \ J w).card ≤ trim k (d+a)+a+2 := by
  rw [card_sdiff_of_subset (F.bills D m)]
  have := local_degree _ (F.touch _ m).2.1
  have := D.max w
  have := F.many _ m
  omega

open scoped Classical in
theorem rare (m : w ∈ T) :
    (T.filter fun v => Twice G f w (f v)).card ≤ trim k (d+a)+a+2 := by
  classical
  let R := T.filter fun v => Twice G f w (f v)
  have sub : R.image f ⊆ targets G f w \ J w := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨p,b⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,?_⟩
    intro h
    have := (F.privateFor w m _ h).1.small
    have := F.size p
    omega
  have eq : (R.image f).card = R.card := card_image_of_injOn
    (F.injective.mono (show (R : Set V) ⊆ T from fun _ h => (mem_filter.mp h).1))
  exact eq ▸ (card_le_card sub).trans (F.excess D m)

omit F D [Fintype V] in
theorem switch (edge : u ∈ G.N w) (good : G.Proper f)
    (sw : ¬ Twice G f w (f u)) (su : ¬ Twice G f u (f w)) :
    ClosedPair G f (f u) (f w) {u} {w} := by
  refine ⟨good w u edge,by simp,by simp,?_⟩
  intro p q hp hq adj
  simp only [mem_singleton]
  constructor
  · rintro rfl
    exact by_contra (fun n => su ⟨q,adj,w,G.symm _ _ edge,n,hq,rfl⟩)
  · rintro rfl
    exact by_contra (fun n => sw ⟨p,G.symm _ _ adj,u,edge,n,hp,rfl⟩)

theorem moved (m : w ∈ T) (hj : j ∈ J w) (tj : f u ≠ j)
    (C : ClosedPair G f (f u) (f w) {u} {w}) (un : u ∉ S j) :
    Full G f u ∧ j ∈ targets G f u := by
  classical
  have R := (F.privateFor w m j hj).1
  have out := (R.self D.book.good).2.1
  rcases C.transport_full R.toRequest D.book.good tj (by simpa using out) (by simpa using un)
      with ⟨p,g,h⟩|⟨p,g,h,z⟩
  · exact False.elim (h (mem_singleton.mpr (R.unique _ g)))
  rw [mem_singleton] at g
  subst p
  exact ⟨h,mem_filter.mpr ⟨mem_univ _,z⟩⟩

theorem protect (m : w ∈ T) (r : u ∈ T)
    (C : ClosedPair G f (f u) (f w) {u} {w})
    (z : ∀ j ∈ J w, ∃ l ∈ J u, (S j).card ≤ (S l).card) :
    (J w).card + (J u).card ≤ d+1 := by
  have sub : J w ⊆ targets G f u := by
    intro j h
    obtain ⟨l,p,q⟩ := z j h
    have rw := (F.privateFor w m j h).1
    have ru := (F.privateFor u r l p).1
    have ne : f u ≠ j := by
      intro e
      have := rw.small
      rw [←e,F.size r] at this
      omega
    exact (F.moved D m h ne C fun h =>
      (ru.self D.book.good).2.1 (D.book.earlier rw.paid ru.paid q h)).2
  have dis : Disjoint (J w) (J u) := disjoint_left.mpr fun j p b =>
    C.diff (congrArg f (F.disjoint w u j p b).symm)
  have bound := card_le_card (union_subset sub (F.bills D r))
  rw [card_union_of_disjoint dis] at bound
  have := local_degree _ (F.touch _ r).2.1
  have := D.max u
  omega

theorem independent (m : w ∈ T) (r : u ∈ T)
    (sw : ¬ Twice G f w (f u)) (su : ¬ Twice G f u (f w))
    (big : d+1 < (J w).card + (J u).card) : u ∉ G.N w := by
  intro edge
  by_cases compare : ∀ j ∈ J w, ∃ l ∈ J u, (S j).card ≤ (S l).card
  · exact big.not_ge (F.protect D m r (switch edge D.book.good sw su) compare)
  push Not at compare
  obtain ⟨j,hj,cmp⟩ := compare
  apply big.not_ge
  rw [Nat.add_comm]
  exact F.protect D r m (switch (G.symm _ _ edge) D.book.good su sw)
    (fun l h => ⟨j,hj,(cmp l h).le⟩)

theorem second (m : w ∈ T) (edge : u ∈ G.N w) (lo : u ∈ G.N x)
    (late : f u ∉ ({y,x} : Finset V).image f) (old : f w ∈ (S (f u)).image f)
    (size : (cls f (f u)).card = 3) (sw : ¬ Twice G f w (f u))
    (big : a+1 < (J w).card) : Twice G f u (f w) := by
  by_contra su
  have C := switch edge D.book.good sw su
  have each (j) (h : j ∈ J w) : Full G f u ∧ j ∈ targets G f u := by
    have R := (F.privateFor w m j h).1
    have ne : f u ≠ j := by
      intro z
      have := R.small
      rw [←z,size] at this
      omega
    have out := (R.self D.book.good).2.1
    exact F.moved D m h ne C (C.outside D.greedy D.book.good late old R.paid D.book.tr
      (Or.inr (by simp)) (by simpa using out) u (mem_singleton_self _))
  have sub : J w ⊆ targets G f u := fun j h => (each j h).2
  obtain ⟨j,jh⟩ := card_pos.mp (show 0 < (J w).card by omega)
  have := local_degree _ (each j jh).1
  have := D.low _ lo
  have := card_le_card sub
  omega
end Family
end EarlyColors.Graph.Growth
