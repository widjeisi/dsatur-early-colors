module
public import Completion.HighClique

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

structure GoodDegrees (G : Graph V) (k n : ℕ) (C : Finset (Fin k))
    (P Q : Fin k → V) (b : ℕ) : Prop where
  top : ∀ i ∈ C, G.deg (P i) ≤ k+b ∧ k ≤ G.deg (P i)+b
  endpt : ∀ i ∈ C, G.deg (Q i) ≤ k+n ∧ k+n ≤ G.deg (Q i)+b

theorem Study.degrees (D : Study G f x y S d a)
    (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y)
    (p : PairAt f x y t) (fp : f v = t) (fq : f u = t) (ne : v ≠ u) (m : v ∈ G.N x) :
    k ≤ G.deg v+trim k (d+a)+2 ∧ k+(d+a) ≤ G.deg u+trim k (d+a)+a+2 := by
  have one : (cls f t ∩ G.N x).Nonempty := ⟨v,mem_inter.mpr ⟨mem_cls.mpr fp,m⟩⟩
  obtain ⟨c,cost,le⟩ := D.pair_sums p one best
  let n := d+a
  let z := Nat.sqrt (n+2)
  let r := n+2-c
  have b : c+r = d+a+2 := by unfold r n;omega
  have count : k+(d+a)*r ≤ (d+a)^2+remainder (d+a) := by
    have h := D.book.weightedBound D.greedy D.roots p.1 p.2.le z cost.le
      (d:=d+a) (fun v => (D.max v).trans (by omega))
    have s := Nat.mul_le_mul_left (d+a+1) (sqrt_div (d+a))
    have w := Nat.mul_le_mul_left (d+a+2) b.le
    unfold cutoff z n at h
    unfold remainder
    set l := Nat.sqrt (d+a+2)
    zify at h s w ⊢
    have i : (0:ℤ) ≤ d := by positivity
    have j : (0:ℤ) ≤ a := by positivity
    have q : (0:ℤ) ≤ l := by positivity
    have f₀ : (0:ℤ) ≤ r := by positivity
    linarith [mul_nonneg i q,mul_nonneg j q]
  have small : r ≤ trim k (d+a)+2 := by
    rw [Nat.mul_comm] at count
    have q : r-2 ≤ d+a := by omega
    have u := Nat.mul_le_mul_right (d+a) (Nat.sub_le r 2)
    have e := loss_bound (k:=k) (by omega) q
    omega
  have sub : ({v,u} : Finset V) ⊆ cls f t :=
    insert_subset (mem_cls.mpr fp) (singleton_subset_iff.mpr (mem_cls.mpr fq))
  have eq := eq_of_subset_of_card_le sub (by rw [p.2,card_pair ne])
  unfold edges at cost
  rw [sum_comm] at cost
  simp only [sum_cnt,←eq] at cost
  rw [sum_insert (by simp [ne]),sum_singleton] at cost
  have := D.max u
  have := D.low v m
  omega

namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F
include D

theorem high_finite (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y)
    (big : 3*(d+a)+8 < k) (no : ∀ j, PairAt f x y j → ¬ cls f j ⊆ G.N x) :
    ∃ (C : Finset (Fin k)) (P Q : Fin k → V), TopPairs G f x y S C P Q ∧
      GoodDegrees G k (d+a) C P Q (trim k (d+a)+a+2) ∧
      (∀ j ∈ C, ∃ w ∈ T, j ∈ J w ∧ edges G f (f w) j = 3 ∧
        f w ∉ G.seen f (S j) (P j)) ∧
      T.card*(d+a) ≤ C.card+20*(d+a+1)+4*margin k (d+a) a+
        T.card*(trim k (d+a)+2*(a+1))+pairErrors G f x y T := by
  obtain ⟨A,W,L,B,H,m⟩ := F.sheet D best big no
  obtain ⟨P,Q,U⟩ := H.sides D
  have fact : T.card*(d+a+1) = T.card*(d+a)+T.card := by ring
  by_cases b : 8*(d+a+1)+5+2*margin k (d+a) a < A.card
  swap
  · exact ⟨∅,P,Q,⟨⟨by simp,by simp,by simp,by simp⟩,by simp,by simp⟩,⟨by simp,by simp⟩,by simp,by omega⟩
  obtain ⟨C,sub,top,h,sz⟩ := H.high U F D b
  have deg (i) (m : i ∈ C) := D.degrees best (top.visits i m).pair (U.low _ (sub m)).2
    (U.high _ (sub m)).2 (U.diff _ (sub m)) (U.low _ (sub m)).1
  refine ⟨C,P,Q,top,⟨?_,?_⟩,?_,by omega⟩
  · intro i n
    have := (deg i n).1
    have := D.low _ (U.low _ (sub n)).1
    omega
  · intro i n
    have := (deg i n).2
    have := D.max (Q i)
    omega
  intro i n
  obtain ⟨u,l,e⟩ := H.job i (sub n)
  exact ⟨W i,u,l,e,by rw [←(h i n).1];exact H.clear i (sub n)⟩

end Family
end EarlyColors.Graph.Growth
