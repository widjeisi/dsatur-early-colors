module
public import Completion.JoinCover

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

def crosses (G : Graph V) (C : Finset (Fin k)) (P Q : Fin k → V) (b : Fin k) :=
  C.filter fun z => Q z ∈ G.N (P b)
def doubles (G : Graph V) (C : Finset (Fin k)) (P Q : Fin k → V) (b : Fin k) :=
  C.filter fun z => P z ∈ G.N (Q b)
def maxCross (k n : ℕ) := Nat.sqrt (k*(n+1))+1
def notCrowded (G : Graph V) (C : Finset (Fin k)) (P Q : Fin k → V) (n : ℕ) :=
  C.filter fun z => (crosses G C P Q z).card ≤ maxCross k n
def enoughSpace (G : Graph V) (C : Finset (Fin k)) (P Q : Fin k → V) (n h : ℕ) :=
  (notCrowded G C P Q n).filter fun z => (doubles G C P Q z).card+h+10 ≤ n+1

def Covered (G : Graph V) (f : V → Fin k) (S : Fin k → Finset V) (P : Fin k → V)
    (C : Finset (Fin k)) (T : Finset V) (J : V → Finset (Fin k)) :=
  ∀ j ∈ C, ∃ w ∈ T, j ∈ J w ∧ edges G f (f w) j = 3 ∧ f w ∉ G.seen f (S j) (P j)

namespace TopPairs
variable (H : TopPairs G f x y S C P Q)
  (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
  (M : Representatives G f x T J U R)
include H

include F in
theorem noLabel (m : w ∈ T) : f w ∉ C := by
  intro p
  have := (H.visits _ p).pair.2
  have := F.size m
  omega

include D
theorem charged_twice (m : b ∈ C) :
    doubles G C P Q b ⊆ targets G f (Q b) := by
  intro j h
  obtain ⟨n,c⟩ := mem_filter.mp h
  have a := H.visits b m
  have ne : b ≠ j := fun e => D.book.good _ _ c
    ((H.low _ n).2.trans (e.symm.trans a.last.symm))
  exact mem_filter.mpr ⟨mem_univ _,P j,c,Q j,H.joined b m j n ne,H.diff _ n,(H.low _ n).2,(H.high _ n).2⟩

theorem short (m : b ∈ C) : (doubles G C P Q b).card ≤ d+a+1 :=
  (card_le_card (H.charged_twice D m)).trans (D.book.few_of_full _ (H.visits _ m).full)

theorem cross_count : C.card ≤ (notCrowded G C P Q (d+a)).card + maxCross k (d+a) := by
  have rev := flipFilter C C (fun i j => Q j ∈ G.N (P i))
  have bound : (∑ j ∈ C, (crosses G C P Q j).card) ≤ k*(d+a+1) := by
    unfold crosses
    rw [rev]
    have le : C.card ≤ k := by simpa using card_le_card (subset_univ C)
    apply le_trans _ (Nat.mul_le_mul_right _ le)
    apply sum_le_card_nsmul
    intro j h
    apply le_trans _ (H.short D h)
    apply card_le_card
    intro i m
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,G.symm _ _ (mem_filter.mp m).2⟩
  let Z := notCrowded G C P Q (d+a)
  let b := maxCross k (d+a)
  have sub : Z ⊆ C := filter_subset _ _
  have low (j) (h : j ∈ C \ Z) : b ≤ (crosses G C P Q j).card :=
    le_of_not_ge (fun r => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,r⟩))
  have l := sum_le_sum low
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at l
  have e := l.trans ((sum_le_sum_of_subset_of_nonneg (show C \ Z ⊆ C from sdiff_subset)
    (fun _ _ _ => Nat.zero_le _)).trans bound)
  have t : k*(d+a+1) < b*b := Nat.lt_succ_sqrt _
  change C.card ≤ Z.card+b
  by_contra! h
  exact t.not_ge ((Nat.mul_le_mul_right b (by omega : b ≤ C.card-Z.card)).trans e)

include F
theorem before (cover : Covered G f S P C T J)
    (mb : b ∈ C) (m : j ∈ C) (ord : (S j).card < (S b).card)
    (n : j ∉ doubles G C P Q b) (q : j ∉ crosses G C P Q b) :
    ∃ w ∈ T, j ∈ J w ∧ f w ∈ targets G f (Q b) := by
  obtain ⟨w,h,r,thin,free⟩ := cover _ m
  have o := H.visits _ m
  have ob := H.visits _ mb
  have ne : b ≠ j := fun eq => ord.ne (congrArg (fun i => (S i).card) eq.symm)
  have fr : b ∉ (S j).image f := fun e => ob.lock.fresh
    (ob.first.symm ▸ image_subset_image (D.book.earlier o.pair.1 ob.pair.1 ord.le) e)
  have off : P b ∉ G.N (Q j) := fun a => q (mem_filter.mpr ⟨m,G.symm _ _ a⟩)
  have miss : Q b ∉ G.N (P j) := fun a => n (mem_filter.mpr ⟨m,G.symm _ _ a⟩)
  have p := o.twice D.book.good fr ne ob.first ob.last ob.diff ob.pair.2.le
    off miss (F.privateFor w h j r).1 free thin
  exact ⟨w,h,r,mem_filter.mpr ⟨mem_univ _,p⟩⟩
end TopPairs
end EarlyColors.Graph.Growth
