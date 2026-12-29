module
public import Completion.TripleDeficit

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

open scoped Classical

def pairErrors (G : Graph V) (f : V → Fin k) (x y : V) (T : Finset V) :=
  ∑ w ∈ T, ((paired f x y).filter (fun j => edges G f (f w) j ≠ 3)).card

def Regular (G : Graph V) (f : V → Fin k) (w u : V) :=
  w ≠ u ∧ ¬ Twice G f w (f u) ∧ ¬ Twice G f u (f w) ∧ edges G f (f w) (f u) = 4

noncomputable def tripleErrors (G : Graph V) (f : V → Fin k) (T : Finset V) :=
  ∑ w ∈ T, (T.filter (fun u => ¬ Regular G f w u)).card

theorem countFlag {U : Type} (A : Finset U) (p : U → Prop) [DecidablePred p] (b : ℕ) :
    (∑ w ∈ A, if p w then b else 0) = (A.filter p).card * b := by
  rw [←sum_filter,sum_const,smul_eq_mul]

namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F
include D

theorem account (m : w ∈ T) :
    (∑ j ∈ paired f x y, edges G f (f w) j) + (∑ v ∈ T, edges G f (f w) (f v)) ≤
    3*k+d+2*a := by
  have dis : Disjoint (paired f x y) (T.image f) := by
    apply disjoint_left.mpr
    intro j h b
    obtain ⟨v,p,rfl⟩ := mem_image.mp b
    exact F.neq p (paired_iff.mp h) rfl
  let U := paired f x y ∪ T.image f
  have bound := sum_le_sum_of_subset_of_nonneg (f:=edges G f (f w)) (subset_univ U)
    (fun _ _ _ => Nat.zero_le _)
  unfold U at bound
  rw [sum_union dis,sum_image F.injective] at bound
  apply bound.trans
  unfold edges
  rw [sum_comm]
  simp only [sum_cnt]
  have p : w ∈ cls f (f w) := mem_cls.mpr rfl
  have q := D.max w
  rw [←sum_erase_add _ _ p]
  have r := sum_le_card_nsmul ((cls f (f w)).erase w) (fun z => G.deg z) (k+a)
    (fun v h => D.low _ ((Allocation.single_out D (F.touch _ m).1 (F.touch _ m).2.2).2 _
      (mem_cls.mp (mem_erase.mp h).2) (mem_erase.mp h).1))
  rw [card_erase_of_mem p,F.size m,smul_eq_mul] at r
  omega

variable (R : Rich T J (d+a) a)
include R

theorem four (m : w ∈ T) (r : u ∈ T) (ne : w ≠ u)
    (sw : ¬ Twice G f w (f u)) (su : ¬ Twice G f u (f w)) :
    4 ≤ edges G f (f w) (f u) := by
  rcases D.book.tr.ordered _ (F.nonroot m) _ (F.nonroot r)
      (fun e => ne (F.injective m r e)) with b|b
  · exact (F.links D R m r ne sw su b.2).2.2
  rw [swap]
  exact (F.links D R r m ne.symm su sw b.2).2.2

theorem row (m : w ∈ T) :
    3*(paired f x y).card+4*T.card+
      ((paired f x y).filter (fun j => edges G f (f w) j ≠ 3)).card+
      (T.filter (fun v => ¬ Regular G f w v)).card ≤
      3*k+d+2*a+5+2*((paired f x y).filter (fun j => edges G f j (f w) = 2)).card+
      5*(T.filter (fun v => Twice G f w (f v))).card+
      5*(T.filter (fun v => Twice G f v (f w))).card := by
  have p (j) (h : j ∈ paired f x y) :
      3+(if edges G f (f w) j ≠ 3 then 1 else 0) ≤ edges G f (f w) j+
        (if edges G f j (f w) = 2 then 2 else 0) := by
    have u := D.book.separation (F.nonroot m) (F.neq m (paired_iff.mp h))
    rw [swap G f j]
    split_ifs <;> omega
  have q (v) (h : v ∈ T) :
      4+(if ¬ Regular G f w v then 1 else 0) ≤
        edges G f (f w) (f v)+(if v = w then 5 else 0)+
        (if Twice G f w (f v) then 5 else 0)+(if Twice G f v (f w) then 5 else 0) := by
    by_cases n : v = w
    · rw [ite_eq_left n];split_ifs <;> omega
    by_cases b : Twice G f w (f v)
    · rw [ite_eq_left b];split_ifs <;> omega
    by_cases c : Twice G f v (f w)
    · rw [ite_eq_left c];split_ifs <;> omega
    have := F.four D R m h (Ne.symm n) b c
    simp [Regular,Ne.symm n,b,c]
    split_ifs <;> omega
  have p1 := sum_le_sum p
  have q1 := sum_le_sum q
  simp only [sum_add_distrib,sum_const,smul_eq_mul,countFlag,mul_one] at p1 q1
  rw [filter_eq' _ w,ite_eq_left m,card_singleton] at q1
  have := F.account D m
  omega

end Family
end EarlyColors.Graph.Growth
