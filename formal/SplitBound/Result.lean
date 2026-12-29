module
public import SplitBound.Run

@[expose] public section
namespace EarlyColors.SplitBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Compact Graph.Growth.Rigid

theorem construction (p : Par) : Attained (p.m+1) (2*(p.m+1)+(6*p.h+8)) := by
  refine ⟨V p,inferInstance,inferInstance,V.g p,V.order p,V.connected p,
    ?_,⟨V.paint,V.proper p,(V.g p).replay V.paint ∅⟩,fun _ hf => V.cost hf⟩
  intro c g proper
  rw [← V.base_card p]
  exact (V.g p).clique_bound proper (V.is_base p)

/-- The integer part of sqrt(3k) plus a constant. -/
theorem smaller (k : ℕ) (large : 432 ≤ k) :
    ∃ n, Attained k n ∧ n ≤ 2*k + Nat.sqrt (3*k) + 15 := by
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
  have ex := construction p
  rw [eq] at ex
  exact ⟨_,ex,by change 2*k+(6*h+8) ≤ 2*k+z+15; omega⟩

theorem upper {k n : ℕ} (hk : 432 ≤ k) (min : LeastSize k n) :
    n ≤ 2*k + Nat.sqrt (3*k) + 15 := by
  obtain ⟨m,ex,b⟩ := smaller k hk
  exact (min.2 m ex).trans b

variable {W : Type} [DecidableEq W] [Fintype W] {G : Graph W}
  {k : ℕ} {f : W → Fin k} {x y : W} {R : Finset W}

/-- Applies to every minimum graph, every admissible first edge,
and every set through that edge that is rainbow in all k-colourings. -/
theorem obstruction (hk : 432 ≤ k) (H : G.Hard f) (min : LeastSize k (Fintype.card W))
    (first : G.First x) (xy : y ∈ G.N x) (best : ∀ v ∈ G.N x, G.deg v ≤ G.deg y)
    (rain : Rainbow G k R) (rx : x ∈ R) (ry : y ∈ R) :
    let a := k-R.card
    4*k+4 ≤ (Nat.sqrt (3*k)+2*a+22)*(Nat.sqrt (3*k)+2*a+22) := by
  have inj : Set.InjOn f R := by
    intro v hv u hu e
    by_contra ne
    exact rain v hv u hu ne f H.proper e
  have le : R.card ≤ k := by
    rw [←card_image_of_injOn inj]
    exact card_finset_fin_le _
  have low := necessary H.hk min.1
  have up := upper hk min
  let a := k-R.card
  let e := Fintype.card W-2*k
  have sz : Fintype.card W = 2*k+e := by unfold e; omega
  have dif : R.card + a = k := by unfold a; omega
  have t := near_rainbow H first xy best rain rx ry sz dif
  have he : e + 2*a + 7 ≤ Nat.sqrt (3*k)+2*a+22 := by omega
  apply Nat.le_trans _ (Nat.mul_le_mul he he)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at t ⊢
  omega

end EarlyColors.SplitBound
