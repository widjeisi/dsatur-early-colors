module
public import Completion.JoinCross

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}
variable {A : Finset (Fin k)} {W L B : Fin k → V}
open CoreClique
open scoped Classical
variable {C : Finset (Fin k)} {P Q : Fin k → V} {l b c : Fin k}
  {U : Finset V} {R : V → V}

noncomputable def outsideBudget (G : Graph V) (f : V → Fin k) (T : Finset V) (v : V) :=
  targets G f v \ T.image f
def earlierJobs (C : Finset (Fin k)) (S : Fin k → Finset V) (b : Fin k) :=
  C.filter (fun j => (S j).card < (S b).card)

namespace TopPairs
variable (H : TopPairs G f x y S C P Q)
  (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
  (M : Representatives G f x T J U R)
include H

include F D

theorem before_bound (cover : Covered G f S P C T J)
    (mb : b ∈ notCrowded G C P Q (d+a)) :
    (earlierJobs C S b).card +
      (outsideBudget G f T (Q b)).card*(d+a+1) ≤
      (d+a+1)^2+(d+a+1)+maxCross k (d+a) := by
  let L := T.filter (fun w => f w ∈ targets G f (Q b))
  obtain ⟨m,lim⟩ := mem_filter.mp mb
  have sub : L ⊆ T := filter_subset _ _
  have total : L.card+(outsideBudget G f T (Q b)).card ≤ d+a+1 := by
    have joined : L.image f ∪ outsideBudget G f T (Q b) ⊆ targets G f (Q b) := by
      intro i m
      rcases mem_union.mp m with h|h
      · obtain ⟨w,n,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp n).2
      exact (mem_sdiff.mp h).1
    have dis : Disjoint (L.image f) (outsideBudget G f T (Q b)) :=
      disjoint_left.mpr fun i h n => (mem_sdiff.mp n).2 (image_subset_image sub h)
    have a := (card_le_card joined).trans (D.book.few_of_full _ (H.visits _ m).full)
    rw [card_union_of_disjoint dis,card_image_of_injOn
      (F.injective.mono (show (L : Set V) ⊆ T from fun _ h => sub h))] at a
    exact a
  have jobs : (L.biUnion J).card ≤ L.card*(d+a+1) := by
    apply card_biUnion_le.trans
    apply sum_le_card_nsmul
    intro w n
    have := card_le_card (F.bills D (sub n))
    have := local_degree _ (F.touch w (sub n)).2.1
    have := D.max w
    omega
  have take : earlierJobs C S b ⊆ L.biUnion J ∪ doubles G C P Q b ∪ crosses G C P Q b := by
    intro j n
    by_cases p : j ∈ crosses G C P Q b
    · exact mem_union_right _ p
    by_cases q : j ∈ doubles G C P Q b
    · exact mem_union_left _ (mem_union_right _ q)
    obtain ⟨a,c⟩ := mem_filter.mp n
    obtain ⟨w,r,h,g⟩ := H.before F D cover m a c q p
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨r,g⟩,h⟩))
  have := (card_le_card take).trans (card_union_le _ _)
  have := card_union_le (L.biUnion J) (doubles G C P Q b)
  have := H.short D m
  linarith [Nat.mul_le_mul_right (d+a+1) total]

theorem limited (m : b ∈ C) : doubles G C P Q b ⊆ outsideBudget G f T (Q b) := by
  intro i h
  refine mem_sdiff.mpr ⟨H.charged_twice D m h,?_⟩
  intro u
  obtain ⟨v,n,rfl⟩ := mem_image.mp u
  exact H.noLabel F n (mem_filter.mp h).1

omit F in
theorem uniquely (m : j ∈ C) (n : t ∈ C) (ne : j ≠ t)
    (le : (S j).card ≤ (S t).card) : (S j).card < (S t).card := by
  have o := H.visits j m
  have q := H.visits t n
  have sub := D.book.earlier o.pair.1 q.pair.1 le
  have h := D.book.tr.ordered j o.pair.1 t q.pair.1 ne
  apply lt_of_le_of_ne le
  intro e
  have eq := eq_of_subset_of_card_le sub e.ge
  rcases h with a|a
  · exact o.lock.fresh (o.first.symm ▸ eq.symm ▸ a.2)
  exact q.lock.fresh (q.first.symm ▸ image_subset_image sub a.2)

theorem space (cover : Covered G f S P C T J) (h : ℕ) :
    C.card ≤ (enoughSpace G C P Q (d+a) h).card+
      2*maxCross k (d+a)+(h+11)*(d+a+1)+1 := by
  let L := notCrowded G C P Q (d+a)
  let E := enoughSpace G C P Q (d+a) h
  have sub : L ⊆ C := filter_subset _ _
  have e : E ⊆ L := filter_subset _ _
  have n := H.cross_count D
  have loss : (L \ E).card ≤ maxCross k (d+a)+(h+11)*(d+a+1)+1 := by
    by_cases p : (L \ E).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp p];simp
    obtain ⟨b,m,last⟩ := exists_max_image _ (fun i => (S i).card) p
    have i := (mem_sdiff.mp m).1
    have few : L \ E ⊆ insert b (earlierJobs C S b) := by
      intro t u
      have q := sub (mem_sdiff.mp u).1
      by_cases ne : t = b
      · exact mem_insert.mpr (Or.inl ne)
      exact mem_insert_of_mem (mem_filter.mpr ⟨q,H.uniquely D q (sub i) ne (last t u)⟩)
    have s := (card_le_card few).trans (card_insert_le _ _)
    have z := H.before_bound F D cover i
    have v : d+a+1 ≤ (outsideBudget G f T (Q b)).card + h + 10 := by
      have l := card_le_card (H.limited F D (sub i))
      by_contra! bad
      exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨i,by omega⟩)
    linarith [Nat.mul_le_mul_right (d+a+1) v]
  rw [card_sdiff_of_subset e] at loss
  change C.card ≤ L.card + maxCross k (d+a) at n
  change C.card ≤ E.card+_+_+_
  omega
end TopPairs
end EarlyColors.Graph.Growth
