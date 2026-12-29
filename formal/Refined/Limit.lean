module
public import Refined.Estimate

@[expose] public section
namespace EarlyColors.Compact
set_option autoImplicit false

def margin (b : ℕ) := 22*b+20*b*b+5

theorem dominate {b e k : ℕ} (h : k ≤ (e+1)*(e+8+10*b+(e+2)/b)+5)
    (big : margin b ≤ e) : b*k ≤ (b+2)*(e*e) := by
  have first := Nat.mul_le_mul_left b h
  have sec := Nat.mul_le_mul_left (e+1) (Nat.mul_div_le (e+2) b)
  have pos : 1 ≤ e := by unfold margin at big; omega
  have third := Nat.mul_le_mul_left e big
  have fourth := Nat.mul_le_mul_left (13*b+10*b*b+2) pos
  unfold margin at third
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
    Nat.mul_comm,Nat.mul_left_comm] at first sec third fourth ⊢
  simp only [← Nat.mul_assoc] at first sec third fourth ⊢
  omega

/-- Integer version of liminf (m(k)-2k)/√k ≥ 1. For every positive d,
eventually d k ≤ (d+1)(m(k)-2k)². -/
theorem liminf_one (d : ℕ) (hd : 1 ≤ d) :
    ∃ K, ∀ k, K ≤ k → (∃ n, LeastSize k n) ∧
      ∀ n, LeastSize k n → d*k ≤ (d+1)*((n-2*k)*(n-2*k)) := by
  let C := margin (2*d)
  refine ⟨2*C*C+11*C+14,?_⟩
  intro k hk
  have high := gap_tends_to_infinity C k hk
  refine ⟨high.1,?_⟩
  intro n h
  have growth := high.2 n h
  have a := refined_min (by omega) h (b := 2*d) (by omega)
  have l : C ≤ n-2*k := by omega
  have b := dominate a l
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc] at b
  rw [Nat.add_mul, Nat.one_mul]
  omega
end EarlyColors.Compact

