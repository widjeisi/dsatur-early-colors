module
public import Completion.Boundary
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Real Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K D A : ℕ → ℕ} {V : ℕ → Type} [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)]
  {G : ∀ j, Graph (V j)} {f : ∀ j, V j → Fin (K j)}
  {S : ∀ j, Fin (K j) → Finset (V j)} {x y : ∀ j, V j}

open EarlyColors.Paper

theorem excess_large {N : ℕ → ℕ} (kn : Tendsto K atTop atTop)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 1)) : Tendsto N atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hyp.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    (sqrtInf.comp kn).eventually (eventually_ge_atTop (2*(b:ℝ)+1))] with j t u
  change 2*(b:ℝ)+1 ≤ √(K j:ℝ) at u
  have pos : 0 < √(K j:ℝ) := by linarith
  have lt := (lt_div_iff₀ pos).mp t
  exact_mod_cast (show (b:ℝ) ≤ N j by linarith)

theorem clique_boundary {N : ℕ → ℕ} (kn : Tendsto K atTop atTop)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (size : ∀ j, Fintype.card (V j) = 2*K j+N j) (hard : ∀ j, (G j).Hard (f j))
    (chi : ∀ j c, ∀ p : V j → Fin c, (G j).Proper p → K j ≤ c)
    (first : ∀ j, (G j).First (x j)) (edge : ∀ j, y j ∈ (G j).N (x j))
    (best : ∀ j, ∀ z ∈ (G j).N (x j), (G j).deg z ≤ (G j).deg (y j)) :
    Boundary G K x y := by
  choose g S d a facts using fun j => investigate (hard j) (size j) (first j) (edge j) (best j)
  have eq : N = fun j => d j+a j := funext (fun j => (facts j).1)
  have sn := excess_large kn hyp
  rw [eq] at sn hyp
  exact extremal_structure kn sn hyp (fun j => (facts j).2.2) (fun j => (facts j).2.1) best chi

/-- Along any subsequence approaching the lower endpoint. No claim that such
a subsequence exists is used outside this implication. -/
theorem minimum_cliques (kn : Tendsto K atTop atTop)
    (hyp : Tendsto (fun j => normExcess m (K j)) atTop (𝓝 1))
    (size : ∀ j, Fintype.card (V j) = m (K j)) (hard : ∀ j, (G j).Hard (f j))
    (chi : ∀ j c, ∀ p : V j → Fin c, (G j).Proper p → K j ≤ c)
    (first : ∀ j, (G j).First (x j)) (edge : ∀ j, y j ∈ (G j).N (x j))
    (best : ∀ j, ∀ z ∈ (G j).N (x j), (G j).deg z ≤ (G j).deg (y j)) :
    Boundary G K x y := by
  have le (j) : 2*K j ≤ m (K j) := by
    have := Compact.strong_lower (hard j).hk (least_m (hard j).hk).1
    omega
  apply clique_boundary (N:=fun j => m (K j)-2*K j) kn _ _ hard chi first edge best
  · exact hyp.congr fun j => by simp [normExcess,Nat.cast_sub (le j)]
  intro j
  rw [size j,Nat.add_sub_of_le (le j)]

end EarlyColors.Graph.Growth
end
