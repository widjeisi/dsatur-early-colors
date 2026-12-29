module
public import Completion.TripleEdges

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

theorem Study.three (D : Study G f x y S d a) (m : i ∉ ({y,x} : Finset V).image f)
    (old : t ∈ (S i).image f) :
    (cls f i).card ≤ edges G f i t := by
  have h (p) (r : p ∈ cls f i) : 1 ≤ cnt G f p t :=
    one_cnt (D.greedy.touch D.book.good m old (mem_cls.mp r))
  simpa [edges] using sum_le_sum h

namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F
include D

omit D in
theorem neq (m : w ∈ T) (p : PairAt f x y t) : f w ≠ t := by
  intro b
  have h := F.size m
  rw [b,p.2] at h
  contradiction

theorem gap_dense (p : PairAt f x y t) (b : w ∈ gapsAt G f T t)
    (h : j ∈ (J w).erase t) : j ∈ dense G f t := by
  obtain ⟨m,c⟩ := mem_filter.mp b
  obtain ⟨ne,u⟩ := mem_erase.mp h
  obtain ⟨r,tail⟩ := F.privateFor w m j u
  have old : f w ∈ (S t).image f := by
    rcases D.book.tr.ordered (f w) (F.nonroot m) t p.1 (F.neq m p) with a|a
    · exact a.2
    have e := D.three (F.nonroot m) a.2
    rw [F.size m, swap, c] at e
    contradiction
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! bad
  have eq : edges G f t j = 2 := by have := D.book.separation p.1 ne.symm; omega
  obtain ⟨U,cnt,s⟩ := D.book.pairCover D.greedy p.1 p.2.le old
  rw [c] at cnt
  have length : 4*(d+a)+5 < (rest f S j).card := by
    apply lt_of_le_of_lt _ tail
    unfold cutoff
    nlinarith [Nat.zero_le ((d+a+1)*Nat.sqrt (d+a+2))]
  obtain ⟨v,mv,_⟩ := s j ⟨r.toRequest,ne.symm,length,eq⟩
  have := card_pos.mpr ⟨v,mv⟩
  omega

theorem charge (p : PairAt f x y t) (long : ∀ w ∈ T, 3*(d+a) ≤ 4*(J w).card) :
    4*T.card+3*(d+a)*(gapsAt G f T t).card ≤
      4*(dense G f t).card+8*(gapsAt G f T t).card := by
  classical
  let U := gapsAt G f T t
  let L := U.biUnion (fun w => (J w).erase t)
  have sub : (T \ U).image f ∪ L ⊆ dense G f t := by
    intro j r
    rcases mem_union.mp r with z|z
    · obtain ⟨w,m,rfl⟩ := mem_image.mp z
      obtain ⟨b,c⟩ := mem_sdiff.mp m
      have e := D.book.separation p.1 (F.neq b p).symm
      have q : edges G f t (f w) ≠ 2 := fun a => c (mem_filter.mpr ⟨b,a⟩)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    obtain ⟨w,b,c⟩ := mem_biUnion.mp z
    exact F.gap_dense D p b c
  have dis : Disjoint ((T \ U).image f) L := by
    apply disjoint_left.mpr
    intro j a b
    obtain ⟨w,m,rfl⟩ := mem_image.mp a
    obtain ⟨v,n,h⟩ := mem_biUnion.mp b
    have := (F.privateFor v (mem_filter.mp n).1 _ (mem_erase.mp h).2).1.small
    rw [F.size (mem_sdiff.mp m).1] at this
    contradiction
  have val := card_le_card sub
  have small : U ⊆ T := filter_subset _ _
  rw [card_union_of_disjoint dis,card_image_of_injOn
    (F.injective.mono (show (↑(T \ U) : Set V) ⊆ T from fun _ h => (mem_sdiff.mp h).1)),
    card_sdiff_of_subset small] at val
  have one : L.card = ∑ w ∈ U, ((J w).erase t).card := by
    apply card_biUnion
    intro w _ z _ n
    exact disjoint_left.mpr (fun j a b =>
      n (F.disjoint w z j (mem_erase.mp a).2 (mem_erase.mp b).2))
  have le (w) (m : w ∈ U) : 3*(d+a) ≤ 4*((J w).erase t).card+4 := by
    have := long w (small m)
    rw [card_erase_eq_ite]
    split <;> omega
  have u := sum_le_sum le
  simp only [sum_add_distrib, sum_const,smul_eq_mul,←mul_sum,←one] at u
  change 4*T.card+3*(d+a)*U.card ≤ 4*(dense G f t).card+8*U.card
  rw [Nat.mul_comm _ U.card]
  omega
end Family
end EarlyColors.Graph.Growth
