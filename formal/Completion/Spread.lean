module
public import Completion.Within

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1400000
variable {x y : V} {d a : ℕ}

def bulk (f : V → Fin k) (s X : Finset V) :=
  univ.filter (fun i => i ∉ s.image f ∧ 2 < (cls f i).card ∧ 2 ≤ pastCount f X i)

theorem disjoint_counts (f : V → Fin k) (X W : Finset V) (i : Fin k) :
    pastCount f X i + pastCount f (W \ X) i ≤ (cls f i).card := by
  let U := X.filter (fun w => f w = i)
  let Z := (W \ X).filter (fun w => f w = i)
  have ds : Disjoint U Z := disjoint_left.mpr fun z h m =>
    (mem_sdiff.mp (mem_filter.mp m).1).2 (mem_filter.mp h).1
  have sub : U ∪ Z ⊆ cls f i := by
    intro v h
    rcases mem_union.mp h with h|h <;> exact mem_cls.mpr (mem_filter.mp h).2
  have a := card_le_card sub
  rw [card_union_of_disjoint ds] at a
  exact a

omit [Fintype V] in
theorem target_capacity (G : Graph V) {W : Finset V} (full : ∀ x ∈ W, Full G f x)
    (limit : ∀ z, G.deg z ≤ k+d) (localBound : ∀ z ∈ G.N x, G.deg z ≤ k+a) (small : a ≤ d) :
    (W.biUnion (targets G f)).card ≤ (a+1)*W.card + (d-a)*(W \ G.N x).card := by
  have b (v) (h : v ∈ W) : (targets G f v).card ≤
      a+1 + (if v ∈ W \ G.N x then d-a else 0) := by
    have := local_degree _ (full _ h)
    by_cases m : v ∈ G.N x
    · have := localBound v m
      omega
    rw [ite_eq_left (mem_sdiff.mpr ⟨h,m⟩)]
    have := limit v
    omega
  have eq : W.filter (fun v => v ∈ W \ G.N x) = W \ G.N x := by
    ext; simp
  apply card_biUnion_le.trans
  apply (sum_le_sum b).trans
  rw [sum_add_distrib,←sum_filter,eq]
  simp [Nat.mul_comm]

namespace Study
variable (D : Study G f x y S d a)
include D

theorem capacity (no : ∀ j, PairAt f x y j → ¬ cls f j ⊆ G.N x) (L : ℕ) :
    ∃ W : Finset V, W.card ≤ (d+a)+4+(d+a+2)/(L+1) ∧
      (W \ G.N x).card ≤ a + (bulk f {y,x} (G.N x)).card + 2 + (d+a+2)/(L+1) ∧
      (∀ w ∈ W, Full G f w) ∧
      k ≤ (d+a)+4+cutoff (d+a) L+(W.biUnion (targets G f)).card := by
  classical
  let s : Finset V := {y,x}
  let X := G.N x
  let B : Book G f s S (d+a) := D.book
  choose U bound cover full using B.withinBudget D.roots L
  let W := univ.biUnion U
  have card : W.card ≤ ∑ i, (U i).card := card_biUnion_le
  have sum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => bound i)
  simp only [sum_add_distrib,weight,sum_cls,B.two,B.size] at sum
  simp at sum
  have rare := B.rare L
  have out (i) (_ : i ∈ (univ : Finset (Fin k))) :
      pastCount f X i + pastCount f (W \ X) i + 1 ≤ (cls f i).card +
        (if i ∈ s.image f then 1 else 0) + (if i ∈ bulk f s X then 1 else 0) +
        (if i ∈ huge f L then 1 else 0) := by
    have b := disjoint_counts f X W i
    by_cases u : i ∈ s.image f
    · rw [ite_eq_left u];omega
    by_cases m : i ∈ bulk f s X
    · rw [ite_eq_left m];omega
    have low : pastCount f X i ≤ 1 := by
      by_contra! hi
      have le : (cls f i).card ≤ 2 := le_of_not_gt (fun g =>
        m (mem_filter.mpr ⟨mem_univ _,u,g,by omega⟩))
      have p : PairAt f x y i := ⟨u,le_antisymm le (by omega)⟩
      have sub : X.filter (fun z => f z = i) ⊆ cls f i := fun _ h => mem_cls.mpr (mem_filter.mp h).2
      have eq := eq_of_subset_of_card_le sub (show (cls f i).card ≤ pastCount f X i by omega)
      exact no i p (by rw [← eq]; exact filter_subset _ _)
    have occ : pastCount f (W \ X) i ≤ (U i).card := by
      apply card_le_card
      intro z hz
      obtain ⟨h,zi⟩ := mem_filter.mp hz
      obtain ⟨j,_,h'⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
      have ji := (full j z h').2.symm.trans zi
      exact ji ▸ h'
    have q := bound i
    rw [ite_eq_right u] at q
    omega
  have all := sum_le_sum out
  simp only [sum_add_distrib,past_sum,weight,sum_cls,B.two,B.size] at all
  simp at all
  have sizeX : X.card = k+d := D.dx
  have goods (x) (hx : x ∈ W) : Full G f x := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (full i x hi).1
  refine ⟨W,by omega,?_,goods,?_⟩
  · change (W \ X).card ≤ a+(bulk f s X).card+2+_
    omega

  let T := tailSet f s S (cutoff (d+a) L)
  have group : (univ : Finset (Fin k)) ⊆ s.image f ∪ large f ∪ T ∪ W.biUnion (targets G f) := by
    intro j _
    by_cases hj : j ∈ s.image f
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hj))
    by_cases cj : 2 < (cls f j).card
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_univ _,cj⟩)))
    by_cases n : (rest f S j).card ≤ cutoff (d+a) L
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj,n⟩))
    obtain ⟨_,v,eq,M⟩ := B.tr.node j hj
    obtain ⟨i,hi,miss⟩ := M.avail
    by_cases ci : 2 < (cls f i).card
    · have R : Request G f s S i j := ⟨hj,by omega,hi,v,eq,M,miss⟩
      obtain ⟨w,hw,tw⟩ := (cover i (mem_filter.mpr ⟨mem_univ _,ci⟩)).2 j R (by omega)
      exact mem_union_right _ (mem_biUnion.mpr ⟨w,mem_biUnion.mpr ⟨i,mem_univ _,hw⟩,mem_filter.mpr ⟨mem_univ _,tw⟩⟩)
    have tail := B.suffix hj eq M hi miss (by omega) (by omega)
    unfold rest cutoff at n
    simp only [Nat.add_mul, Nat.one_mul] at n
    omega
  have total := (card_le_card group).trans (card_union_le _ _)
  have b := card_union_le (s.image f ∪ large f) T
  have c := card_union_le (s.image f) (large f)
  rw [card_univ,Fintype.card_fin] at total
  have t := B.two
  have l := B.large_count
  have r : T.card ≤ cutoff (d+a) L := B.tail_size _
  omega
end Study
end EarlyColors.Graph.Growth
