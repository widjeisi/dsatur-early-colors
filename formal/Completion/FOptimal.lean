module
public import Completion.FBarrier
public import Completion.FPairResult
public import Completion.FParameters
@[expose] public section
namespace EarlyColors.Flex
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem universal (k : ℕ) (hk : 338 ≤ k) :
    ∃ h, fits k h ∧ (∀ j, fits k j → h ≤ j) ∧
    DropAt k (2*k+(4*h+15)) ∧ 4*h+15 ≤ Nat.sqrt (8*k/3)+21 := by
  obtain ⟨p,eq,lo,fit,min,up⟩ := parameters k hk
  have ex := pair p lo
  rw [eq] at ex
  exact ⟨_,fit,min,ex,up⟩

theorem barrier_arith {d e z b q t : ℕ}
    (hq : 0 < q) (dz : t ≤ d*z) (dr : z+(q-1)*b ≤ d)
    (el : z ≤ e+b) (er : z ≤ q*e) :
    8*t ≤ 3*(d+e)^2 ∧ (q=1 → 4*t ≤ (d+e)^2) ∧ (3 ≤ q → 3*t ≤ (d+e)^2) := by
  have one (h : q=1) : 4*t ≤ (d+e)^2 := by
    have a : z ≤ e := by simpa [h] using er
    have h1 : 4*t ≤ 4*(d*e) := by nlinarith
    zify at h1 ⊢
    nlinarith [sq_nonneg ((d:ℤ)-e)]
  have many (h : 3 ≤ q) : 3*t ≤ (d+e)^2 := by
    have m := Nat.mul_le_mul_right b (show 2 ≤ q-1 by omega)
    have l : d+3*z ≤ 2*(d+e) := by omega
    have a := Nat.pow_le_pow_left l 2
    zify at a dz ⊢
    nlinarith [sq_nonneg ((d:ℤ)-3*z)]
  refine ⟨?_,one,many⟩
  by_cases a : q=1
  · have := one a;omega
  by_cases h : 3 ≤ q
  · have := many h;omega
  have eq : q=2 := by omega
  rw [eq] at dr er
  have l : 2*z ≤ d+e := by omega
  have h1 := Nat.mul_le_mul_right z er
  zify at h1 l dz ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr l) (by linarith : (0:ℤ) ≤ 3*(d+e)-2*z)]

theorem barrier {V : Type} [DecidableEq V] [Fintype V] {k q s : ℕ} {G : Graph V}
    {f : V → Fin k} (hard : G.Hard f) (size : Fintype.card V = 2*k+s) (P : Shape G k q) :
    8*(k-1) ≤ 3*(s+2)^2 ∧ (q=1 → 4*(k-1) ≤ (s+2)^2) ∧ (3 ≤ q → 3*(k-1) ≤ (s+2)^2) := by
  have hk : 1 ≤ k := by have := P.sizeD;have := P.bp;omega
  obtain ⟨d,e,xd,ye,dz,dr,el,er⟩ := resources P hk
  have le := (disjoint_starts hard.proper P.root P.edge P.best (hard.cost _ hard.proper)).2
  have sq := Nat.pow_le_pow_left (by omega : d+e ≤ s+2) 2
  obtain ⟨h,a,b⟩ := barrier_arith P.qp dz dr el er
  exact ⟨by omega,fun eq => (a eq).trans sq,fun qg => (b qg).trans sq⟩

end EarlyColors.Flex
