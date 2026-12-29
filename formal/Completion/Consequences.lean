module
public import Completion.Limits
@[expose] public section
noncomputable section
namespace EarlyColors.Paper
open Filter Topology Real Compact Graph Graph.Growth.Rigid Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The order of the graph is minimum, but the rainbow set need not be maximum. -/
def Deficit (k a : ℕ) : Prop :=
  ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (G : Graph W)
    (f : W → Fin k) (x y : W) (R : Finset W),
    LeastSize k (Fintype.card W) ∧ G.Hard f ∧ (∀ c, ∀ g : W → Fin c, G.Proper g → k ≤ c) ∧
    G.First x ∧ y ∈ G.N x ∧ (∀ v ∈ G.N x, G.deg v ≤ G.deg y) ∧
    Rainbow G k R ∧ x ∈ R ∧ y ∈ R ∧ a = k-R.card

theorem deficit {k a : ℕ} (hk : 432 ≤ k) (H : Deficit k a) :
    √((k:ℝ)+1) - √(3*k:ℝ)/2 - 11 ≤ a := by
  obtain ⟨W,inst,fin,G,f,x,y,R,min,H,_,first,xy,best,rain,rx,ry,rfl⟩ := H
  have b := SplitBound.obstruction hk H min first xy best rain rx ry
  have c : 4*(k:ℝ)+4 ≤ ((Nat.sqrt (3*k):ℝ) + 2*((k-R.card:ℕ):ℝ) + 22)^2 := by
    rw [sq];exact_mod_cast b
  have le : √((k:ℝ)+1) ≤ ((Nat.sqrt (3*k):ℝ) + 2*((k-R.card:ℕ):ℝ) + 22)/2 :=
    (Real.sqrt_le_left (by positivity)).mpr (by linarith)
  have := nat_sqrt_bound (3*k)
  push_cast at this
  linarith

theorem deficit_limit (a : ℕ → ℕ) (D : ∀ᶠ k in atTop, Deficit k (a k)) :
    ∀ x : ℝ, x < 1-√3/2 → ∀ᶠ (k : ℕ) in atTop, x ≤ (a k:ℝ)/√(k:ℝ) := by
  have point : ∀ᶠ (k : ℕ) in atTop, 1-√3/2-11/√(k:ℝ) ≤ (a k:ℝ)/√(k:ℝ) := by
    refine (D.and (eventually_ge_atTop 432)).mono ?_
    intro k h
    have le := deficit h.2 h.1
    rw [Real.sqrt_mul (by norm_num)] at le
    have pos : (0:ℝ) < k := by exact_mod_cast (by have := h.2;omega : 0 < k)
    have sp := Real.sqrt_pos.mpr pos
    rw [le_div_iff₀ sp,sub_mul,div_mul_cancel₀ _ sp.ne']
    linarith [Real.sqrt_le_sqrt (by linarith : (k:ℝ) ≤ (k:ℝ)+1)]
  have ev (x : ℝ) (hx : x < 1-√3/2) : ∀ᶠ k in atTop, x ≤ (a k:ℝ)/√(k:ℝ) :=
    (((below (1-√3/2) 11).eventually (lt_mem_nhds hx)).and point).mono
      (fun _ z => le_trans (le_of_lt z.1) z.2)
  exact ev

theorem with_clique {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
    {k s : ℕ} {f : V → Fin k} (H : G.Hard f) (size : Fintype.card V = 2*k+s)
    (big : 10*s+18 ≤ k) :
    ∃ U, G.Clique U ∧ k ≤ U.card + 3*s+6 ∧
    ∀ d ρ (g : V → Fin k), G.Proper g → ∀ n, G.Trace d ρ g U n → n ≤ 3*s+6 := by
  obtain ⟨U,cl,b⟩ := Growth.CoreClique.hard_clique H size big
  refine ⟨U,cl,b,?_⟩
  intro _ _ g good n run
  have := run.bound
  rw [card_image_of_injOn (G.clique_inj good cl)] at this
  omega

end EarlyColors.Paper
end
