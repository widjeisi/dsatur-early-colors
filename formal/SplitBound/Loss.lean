module
public import SplitBound.Result

@[expose] public section
namespace EarlyColors.SplitBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Compact Graph.Growth.Rigid

theorem square_bound (b c : ℕ) : 2*b*c ≤ b*b+c*c := by
  rw [Nat.mul_assoc, Nat.two_mul]
  rcases Nat.le_total b c with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.mul_comm]
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.mul_add,Nat.mul_comm]
  omega

theorem loss {k d : ℕ} (h : 4*k+4 ≤ (Nat.sqrt (3*k)+2*d)*(Nat.sqrt (3*k)+2*d)) :
    k+7 ≤ 56*(d*d) := by
  let z := Nat.sqrt (3*k)
  have a : z*z ≤ 3*k := Nat.sqrt_le _
  have b := square_bound z (14*d)
  have prod (i j : ℕ) : i*d*(j*d) = (i*j)*(d*d) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm d j, ← Nat.mul_assoc]
  rw [prod] at b
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,prod] at h
  rw [Nat.mul_assoc, Nat.mul_left_comm z 14, ←Nat.mul_assoc 2 14] at b
  rw [Nat.mul_left_comm _ 2,Nat.mul_assoc 2 d,Nat.mul_comm d (Nat.sqrt _)] at h
  unfold z at *
  omega

/-- An integer certificate of failure of the little-o condition. -/
theorem no_small_defect {W : Type} [DecidableEq W] [Fintype W] {G : Graph W}
    {k : ℕ} {f : W → Fin k} {x y : W} {R : Finset W}
    (hk : 432 ≤ k) (H : G.Hard f) (min : LeastSize k (Fintype.card W))
    (first : G.First x) (xy : y ∈ G.N x) (best : ∀ v ∈ G.N x, G.deg v ≤ G.deg y)
    (rain : Rainbow G k R) (rx : x ∈ R) (ry : y ∈ R) :
    let d := k-R.card+11
    k+7 ≤ 56*(d*d) := by
  apply loss
  have b := obstruction hk H min first xy best rain rx ry
  exact b.trans (Nat.mul_le_mul (by omega) (by omega))

end EarlyColors.SplitBound
