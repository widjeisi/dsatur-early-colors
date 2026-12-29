module
public import Completion.FIndex
@[expose] public section
namespace EarlyColors.Flex
set_option autoImplicit false

def fits (k j : ℕ) := k + 6*j ≤ 6*j*j+1

theorem parameters (k : ℕ) (hk : 338 ≤ k) :
    ∃ p : Par, p.m+1 = k ∧ 2*p.h*(p.h+7) < p.m ∧
    fits k p.h ∧ (∀ j, fits k j → p.h ≤ j) ∧
    4*p.h+15 ≤ Nat.sqrt (8*k/3)+21 := by
  classical
  have ex : ∃ j, fits k j := ⟨k, by unfold fits; nlinarith⟩
  let h := Nat.find ex
  have fit : fits k h := Nat.find_spec ex
  have least : ∀ j, fits k j → h ≤ j := fun _ b => Nat.find_min' ex b
  have f : k+6*h ≤ 6*h*h+1 := fit
  have hi : 9 ≤ h := by
    by_contra! lt
    have := Nat.mul_le_mul (show h ≤ 8 by omega) (show h ≤ 8 by omega)
    nlinarith
  have prev : ¬fits k (h-1) := fun a => by have := least _ a;omega
  unfold fits at prev
  have e : 6*h*h+14 ≤ k+18*h := by
    have ht : h = (h-1)+1 := by omega
    generalize h-1 = t at prev ht
    rw [ht]
    nlinarith
  have long : 2*h*(h+7) < k-1 := by
    have : k-1+1=k := by omega
    nlinarith [Nat.mul_le_mul_left h hi]
  have cap : k-1 ≤ 2*h*(3*h-3) := by
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    have : k-1+1=k := by omega
    nlinarith
  have room : h+10 ≤ k-1 := by nlinarith
  refine ⟨⟨k-1,h,hi,room,cap⟩,by dsimp;omega,long,fit,least,?_⟩
  have b : 4*h-6 ≤ Nat.sqrt (8*k/3) := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    have t : 4*h-6+6 = 4*h := by omega
    generalize 4*h-6 = u at t ⊢
    nlinarith [congrArg (fun v : ℕ => v*v) t]
  change 4*h + 15 ≤ _
  omega

end EarlyColors.Flex
