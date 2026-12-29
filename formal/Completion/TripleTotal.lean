module
public import Completion.TripleSum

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
theorem flipFilter {U W : Type} (A : Finset U) (B : Finset W) (p : U → W → Prop)
    [∀ u, DecidablePred (p u)] [∀ w, DecidablePred fun u => p u w] :
    (∑ u ∈ A, (B.filter (p u)).card) = ∑ w ∈ B, (A.filter fun u => p u w).card := by
  calc
    _ = ∑ u ∈ A, ∑ w ∈ B, if p u w then 1 else 0 := by
      apply sum_congr rfl
      intro u _
      rw [countFlag, mul_one]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [countFlag, mul_one]

namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F
include D

theorem total_errors (R : Rich T J (d+a) a)
    (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y)
    (no : ∀ j, PairAt f x y j → ¬ cls f j ⊆ G.N x) :
    pairErrors G f x y T + tripleErrors G f T + 4*T.card^2 ≤
    T.card*(4*(d+a)+11*a+37+10*trim k (d+a))+6*(2*(d+a)+4) := by
  let P := paired f x y
  have sum := sum_le_sum (fun w h => F.row D R (w:=w) h)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at sum
  have v := flipFilter T P (fun w j => edges G f j (f w) = 2)
  have v' : (∑ w ∈ T, (P.filter fun j => edges G f j (f w) = 2).card) ≤
      3*(d+2*a+4) := v.le.trans (F.losses D R best no)
  have rev := flipFilter T T (fun w u => Twice G f u (f w))
  have bound := sum_le_card_nsmul T (fun w => (T.filter fun u => Twice G f w (f u)).card)
    (trim k (d+a)+a+2) (fun w h => F.rare D h)
  rw [smul_eq_mul] at bound
  have m := Nat.mul_le_mul_left T.card D.many_pairs
  unfold pairErrors tripleErrors
  unfold P at v'
  rw [rev] at sum
  linarith [Nat.zero_le d]
end Family
end EarlyColors.Graph.Growth
