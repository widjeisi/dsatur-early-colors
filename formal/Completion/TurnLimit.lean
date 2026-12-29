module
public import Completion.TripleLimit
public import Completion.SyncRank
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Sync
open Finset Real EarlyColors.Flex EarlyColors.Paper
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem delay_inequality {k n l : ℕ}
    (h : ∀ b : ℕ, 1 ≤ b → k + (n+1)*l ≤ (n+1)*(n+8+10*b+(n+2)/b)+5) :
    ((l+1:ℕ):ℝ) ≤ (n:ℝ)-(k:ℝ)/(n+1)+24+11*Nat.sqrt (n+2) := by
  let z := Nat.sqrt (n+2)
  have p := h (z+1) (by omega)
  have d := Growth.sqrt_div n
  have c : k + (n+1)*(l+1) ≤ (n+1)*(n+24+11*z) := by
    have w := Nat.mul_le_mul_left (n+1) d
    unfold z at *
    nlinarith
  have u : (k:ℝ) + ((n:ℝ)+1)*((l:ℝ)+1) ≤ ((n:ℝ)+1)*((n:ℝ)+24+11*(z:ℝ)) := by exact_mod_cast c
  push_cast
  have nz : (0:ℝ) < n+1 := by positivity
  have b : (k:ℝ)/(n+1) ≤ (n:ℝ)+24+11*(z:ℝ)-((l:ℝ)+1) := by
    rw [div_le_iff₀ nz]
    linarith
  change _ ≤ (n:ℝ)-(k:ℝ)/(n+1)+24+11*(z:ℝ)
  linarith

theorem turn_bound {k n l : ℕ} (big : 338 ≤ k)
    (minim : 2*k+n = M₀ k)
    (h : 2 ≤ l → ∀ b : ℕ, 1 ≤ b → k + (n+1)*l ≤ (n+1)*(n+8+10*b+(n+2)/b)+5) :
    ((l+1:ℕ):ℝ) ≤ (√(8/3:ℝ)-√(3/8:ℝ))*√(k:ℝ)+122*√(√(k:ℝ)) := by
  have up : (n:ℝ) ≤ coeff*√(k:ℝ)+21 := by
    have a := joint k big
    have z : n ≤ Nat.sqrt (8*k/3)+21 := by omega
    exact (show (n:ℝ) ≤ (Nat.sqrt (8*k/3):ℝ)+21 by exact_mod_cast z).trans
      (by linarith [rootFloor k])
  have pos : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have p : 1 ≤ √(k:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using pos)
  have q : 1 ≤ √(√(k:ℝ)) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using p)
  have le : √(3/8:ℝ) ≤ √(8/3:ℝ) := Real.sqrt_le_sqrt (by norm_num)
  have hi : √(8/3:ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have pr : √(3/8:ℝ)*√(8/3:ℝ) = 1 := by
    rw [←Real.sqrt_mul (by norm_num)]
    norm_num
  unfold coeff at up
  have low : √(3/8:ℝ)*√(k:ℝ)-22 ≤ (k:ℝ)/(n+1) := by
    rw [le_div_iff₀ (by positivity)]
    by_cases a : 0 ≤ √(3/8:ℝ)*√(k:ℝ)-22
    · apply (mul_le_mul_of_nonneg_left (show (n:ℝ)+1 ≤ √(8/3:ℝ)*√(k:ℝ)+22 by linarith) a).trans
      nlinarith [mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg (k:ℝ)),
        congrArg (fun t => t*(√(k:ℝ))^2) pr,Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge a) (by positivity)) (by positivity)
  have root : (Nat.sqrt (n+2):ℝ) ≤ 5*√(√(k:ℝ)) := by
    apply (nat_sqrt_bound _).trans
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg (k:ℝ))]
  by_cases lg : 2 ≤ l
  · linarith [delay_inequality (h lg)]
  have b : ((l+1:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show l+1 ≤ 2 by omega)
  nlinarith [mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg (k:ℝ))]

theorem Hit.minimum_turn {V : Type} [DecidableEq V] [Fintype V] {G H : Graph V}
    {k n : ℕ} {ρ : V → ℕ} {f : V → Fin k} {s : Finset V} {a y : V}
    (p : Hit G H false ρ f s a y) (M : Maximal G false f)
    (h : G.Hard f) (size : Fintype.card V = 2*k+n) (big : 338 ≤ k) (minim : 2*k+n = M₀ k) :
    ((s.card+1:ℕ):ℝ) ≤ (√(8/3:ℝ)-√(3/8:ℝ))*√(k:ℝ)+122*√(√(k:ℝ)) :=
  turn_bound big minim (fun hs _ hb => p.prefix_length M h size hb hs)
end EarlyColors.Graph.Sync
end
