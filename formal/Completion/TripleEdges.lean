module
public import Completion.TripleSwap

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

def paired (f : V → Fin k) (x y : V) :=
  univ.filter fun j => j ∉ ({y,x} : Finset V).image f ∧ (cls f j).card = 2

def misses (G : Graph V) (f : V → Fin k) (x y : V) :=
  (paired f x y).filter fun j => cls f j ∩ G.N x = ∅

def gapsAt (G : Graph V) (f : V → Fin k) (T : Finset V) (t : Fin k) :=
  T.filter fun v => edges G f t (f v) = 2

theorem paired_iff : t ∈ paired f x y ↔ PairAt f x y t := by
  simp [paired,PairAt]

theorem Study.many_pairs (D : Study G f x y S d a) : k ≤ (paired f x y).card + (d+a+4) := by
  let s : Finset V := {y,x}
  have sub : univ ⊆ paired f x y ∪ (large f ∪ s.image f) := by
    intro i _
    by_cases m : i ∈ s.image f
    · exact mem_union_right _ (mem_union_right _ m)
    by_cases l : 2 < (cls f i).card
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ i,l⟩))
    exact mem_union_left _ (paired_iff.mpr ⟨m,le_antisymm (le_of_not_gt l) (D.book.paid_two m)⟩)
  have r := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (large f) (s.image f)
  have : (s.image f).card = 2 := D.book.two
  have := D.book.large_count
  rw [card_univ,Fintype.card_fin] at r
  omega

theorem Study.miss_count (D : Study G f x y S d a)
    (no : ∀ t, PairAt f x y t → ¬ cls f t ⊆ G.N x) :
    (misses G f x y).card ≤ d+2*a+4 := by
  let X := G.N x
  let s : Finset V := {y,x}
  have aux (i : Fin k) (_ : i ∈ univ) :
      pastCount f X i + 1 + (if i ∈ misses G f x y then 1 else 0) ≤
      (cls f i).card + (if i ∈ s.image f then 1 else 0) + (if i ∈ large f then 1 else 0) := by
    have := disjoint_counts f X ∅ i
    split
    · rename_i m
      obtain ⟨p,h⟩ := mem_filter.mp m
      have q := (paired_iff.mp p).2
      have e : pastCount f X i = 0 := by
        rw [←card_eq_zero] at h
        exact Nat.eq_zero_of_le_zero ((card_le_card
          (show X.filter (fun z => f z = i) ⊆ cls f i ∩ G.N x from
            fun z r => mem_inter.mpr ⟨mem_cls.mpr (mem_filter.mp r).2,(mem_filter.mp r).1⟩)).trans h.le)
      omega
    split
    · omega
    rename_i u
    by_cases size : (cls f i).card = 2
    · have sub : X.filter (fun z => f z = i) ⊆ cls f i := fun z m =>
        mem_cls.mpr (mem_filter.mp m).2
      have lt : pastCount f X i < (cls f i).card := card_lt_card
        ⟨sub,fun eq => no i ⟨u,size⟩ (eq.trans (filter_subset _ _))⟩
      omega
    have tr := D.book.paid_two u
    have m : i ∈ large f := mem_filter.mpr ⟨mem_univ _,by omega⟩
    rw [ite_eq_left m]
    omega
  have := D.book.large_count
  have sum := sum_le_sum aux
  have two : (s.image f).card = 2 := D.book.two
  simp only [sum_add_distrib,weight,past_sum,sum_cls,two,D.book.size] at sum
  simp at sum
  have : X.card = k+d := D.dx
  omega
end EarlyColors.Graph.Growth
