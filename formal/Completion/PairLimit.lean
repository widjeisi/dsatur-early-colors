module
public import Completion.PairStartOrder
public import Completion.FLimits

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

open Filter Real Topology
set_option maxHeartbeats 1700000
variable {x y : V} {d a : ℕ}
def remainder (s : ℕ) := (s+1)*(30+12*Nat.sqrt (s+2))

theorem sqrt_div (s : ℕ) : (s+2)/(Nat.sqrt (s+2)+1) ≤ Nat.sqrt (s+2) := by
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_succ_sqrt _))

theorem Study.lowpair_finite (D : Study G f x y S d a)
    (h : PairAt f x y t) (inside : cls f t ⊆ G.N x) :
    k ≤ 2*(a+1)*(d+1)+remainder (d+a) ∧
    2*k ≤ (d+a)^2+2*remainder (d+a) := by
  let z := Nat.sqrt (d+a+2)
  have u := D.lowpair_bound h inside z
  have v := Nat.mul_le_mul_left (d+1) (sqrt_div (d+a))
  have w : 2*(a*d) ≤ a*a+d*d := by
    have t : 2*((a:ℤ)*d) ≤ (a:ℤ)*a+(d:ℤ)*d := by nlinarith [sq_nonneg ((a:ℤ)-d)]
    exact_mod_cast t
  unfold cutoff at u
  unfold remainder
  dsimp [z] at u
  have r := Nat.zero_le (Nat.sqrt (d+a+2))
  constructor <;> nlinarith [Nat.zero_le d, Nat.zero_le a]

theorem small_remainder {n : ℕ} (h : 1 ≤ n) :
    (remainder n:ℝ) ≤ 108*(n:ℝ)*√(n:ℝ) := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast h
  have b : (1:ℝ) ≤ √(n:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa)
  have c : (Nat.sqrt (n+2):ℝ) ≤ 2*√(n:ℝ) := by
    apply (EarlyColors.Paper.nat_sqrt_bound _).trans
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    linarith
  unfold remainder
  push_cast
  have u := mul_le_mul (show (n:ℝ)+1 ≤ 2*n by linarith)
    (show 30+12*(Nat.sqrt (n+2):ℝ) ≤ 54*√(n:ℝ) by linarith)
    (by positivity) (by positivity)
  linarith

theorem pair_lower {n : ℕ} (h : 1 ≤ n) (hk : 1 ≤ k)
    (u : 2*k ≤ n^2+2*remainder n) :
    √2 - 216/√(√(k:ℝ)) ≤ (n:ℝ)/√(k:ℝ) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have sk := Real.sqrt_pos.mpr hp
  have tk := Real.sqrt_pos.mpr sk
  have c : 2*(k:ℝ) ≤ (n:ℝ)^2+2*(remainder n:ℝ) := by exact_mod_cast u
  have l : √2*√(k:ℝ) ≤ (n:ℝ)+108*√(n:ℝ) := by
    rw [←Real.sqrt_mul (by norm_num),Real.sqrt_le_left (by positivity)]
    nlinarith [small_remainder h,Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]
  rw [le_div_iff₀ sk,sub_mul,show (216:ℝ)/√(√(k:ℝ))*√(k:ℝ)=216*√(√(k:ℝ)) from by
    rw [div_mul_eq_mul_div,div_eq_iff tk.ne']; nlinarith [Real.sq_sqrt sk.le]]
  by_cases z : (n:ℝ) ≤ 2*√(k:ℝ)
  · have b : √(n:ℝ) ≤ 2*√(√(k:ℝ)) := by
      rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt sk.le]
      linarith
    linarith
  have r : √2 ≤ (2:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  nlinarith

theorem pair_liminf {K N : ℕ → ℕ} (inf : Tendsto K atTop atTop)
    (h : ∀ᶠ j in atTop, 1 ≤ N j ∧ 2*K j ≤ (N j)^2+2*remainder (N j))
    (c : ℝ) (hc : c < √2) :
    ∀ᶠ j in atTop, c ≤ (N j:ℝ)/√(K j:ℝ) := by
  have l : Tendsto (fun n : ℕ => √2-(216:ℝ)/√(√(n:ℝ))) atTop (𝓝 (√2)) := by
    simpa using (tendsto_const_nhds (x:=(√2:ℝ))).sub
      ((Real.tendsto_sqrt_atTop.comp EarlyColors.Paper.sqrtInf).const_div_atTop 216)
  filter_upwards [h,inf.eventually (eventually_ge_atTop 1),(l.comp inf).eventually (lt_mem_nhds hc)]
    with j a b t
  exact le_trans (le_of_lt t) (pair_lower a.1 b a.2)
end EarlyColors.Graph.Growth
