module
public import Completion.Price
@[expose] public section
namespace EarlyColors.Paired
open Finset SplitBound Graph
set_option autoImplicit false

theorem pair (p : Par) (long : 3*p.h*(2*p.h+3) < p.m) :
    DropAt (p.m+1) (2*(p.m+1)+(6*p.h+9)) := by
  have := p.high
  let j : p.T := ⟨0,by omega⟩
  refine ⟨V p,inferInstance,inferInstance,V.g p false,V.g p true,V.order p,
    ⟨V.mark p,V.y,by simp [V.mark],?_,V.one⟩,V.connected p,?_,
    ⟨V.paint j,V.proper j⟩,V.same_palette,fun _ _ _ hf _ run => V.high hf run,V.low long⟩
  · change V.mark p ∉ V.nbr false V.y
    simp [V.nbr,V.mark,V.W,V.R,V.Z]
  · intro c f hf
    rw [← V.base_card p]
    exact (V.g p false).clique_bound hf (V.is_base p)

theorem large_pair (k : ℕ) (large : 432 ≤ k) :
    ∃ n, DropAt k n ∧ n ≤ 2*k + Nat.sqrt (3*k) + 16 := by
  let z := Nat.sqrt (3*k)
  have a : z*z ≤ 3*k := Nat.sqrt_le _
  have b : 3*k < (z+1)*(z+1) := Nat.lt_succ_sqrt _
  have ge : 36 ≤ z := by
    by_contra! h
    have := Nat.mul_le_mul (show z+1 ≤ 36 by omega) (show z+1 ≤ 36 by omega)
    omega
  have sm : 36*z ≤ 3*k := (Nat.mul_le_mul_right z ge).trans a
  let h := (z+1)/6+1
  have lo : z+2 ≤ 6*h := by unfold h; omega
  have hi : 6*h ≤ z+7 := by unfold h; omega
  have gt : 7 ≤ h := by omega
  have sq := Nat.mul_le_mul lo lo
  have cap : k-1 ≤ 3*h*(4*h-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have prod (i j : ℕ) : i*h*(j*h) = (i*j)*(h*h) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm h j, ← Nat.mul_assoc]
    rw [prod] at sq ⊢
    simp only [Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm] at sq b
    omega
  let p : Par := ⟨k-1,h,gt,by omega,cap⟩
  have eq : p.m+1 = k := by change k-1+1 = k; omega
  have long : 3*p.h*(2*p.h+3) < p.m := by
    change 3*h*(2*h+3) < k-1
    have l := Nat.mul_le_mul_left h gt
    have lower : (6*h-7)*(6*h-7) ≤ 3*k :=
      (Nat.mul_le_mul (by omega : 6*h-7 ≤ z) (by omega : 6*h-7 ≤ z)).trans a
    have eq1 : 6*h-7+7=6*h := by omega
    let x := 6*h-7
    have sc : (x+7)*(x+7)=36*(h*h) := by
      change (6*h-7+7)*(6*h-7+7) = _
      rw [eq1,Nat.mul_assoc,Nat.mul_left_comm h 6,← Nat.mul_assoc]
    rw [Nat.mul_comm h 7] at l
    rw [Nat.add_mul x 7,Nat.mul_add x x 7,Nat.mul_add 7 x 7,Nat.mul_comm x 7] at sc
    unfold x at sc
    rw [Nat.mul_add (3*h) (2*h) 3,show 3*h*(2*h) = 6*(h*h) by
        rw [Nat.mul_assoc,Nat.mul_left_comm h 2,← Nat.mul_assoc],
        Nat.mul_comm (3*h) 3,← Nat.mul_assoc 3 3 h]

    omega
  have ex := pair p long
  rw [eq] at ex
  exact ⟨_,ex,by change 2*k+(6*h+9) ≤ 2*k+z+16; omega⟩

end EarlyColors.Paired
