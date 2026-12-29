module
public import Completion.TripleTotal
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Real Topology
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K N A T E : ℕ → ℕ}

theorem error_limit (kn : Tendsto K atTop atTop) (sn : Tendsto N atTop atTop)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (ta : Tendsto (fun j => (A j:ℝ)/N j) atTop (𝓝 0))
    (tt : Tendsto (fun j => (T j:ℝ)/N j) atTop (𝓝 1))
    (bound : ∀ᶠ j in atTop, E j + 4*(T j)^2 ≤
      T j*(4*N j+11*A j+37+10*trim (K j) (N j))+6*(2*N j+4)) :
    Tendsto (fun j => (E j:ℝ)/(N j:ℝ)^2) atTop (𝓝 0) := by
  have th := trim_small kn sn hyp
  have b (c : ℝ) : Tendsto (fun j => c/(N j:ℝ)) atTop (𝓝 0) :=
    (natReal.comp sn).const_div_atTop c
  have high : Tendsto (fun j =>
      ((T j:ℝ)/N j)*(4+11*((A j:ℝ)/N j)+37/N j+10*((trim (K j) (N j):ℝ)/N j))+
      (6/(N j:ℝ))*(2+4/(N j:ℝ))-4*((T j:ℝ)/N j)^2) atTop (𝓝 0) := by
    simpa using ((tt.mul ((((ta.const_mul 11).const_add 4).add (b 37)).add (th.const_mul 10))).add
      ((b 6).mul ((b 4).const_add 2))).sub ((tt.pow 2).const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [sn.eventually (eventually_ge_atTop 1),bound] with j q c
  have nz : (0:ℝ) < N j := by exact_mod_cast q
  have e : (E j:ℝ) + 4*(T j:ℝ)^2 ≤
      (T j:ℝ)*(4*N j+11*A j+37+10*trim (K j) (N j))+6*(2*N j+4) := by exact_mod_cast c
  field_simp
  linarith

theorem ready (kn : Tendsto K atTop atTop) (sn : Tendsto N atTop atTop)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 1)) :
    ∀ᶠ j in atTop, 16 ≤ N j ∧ 3*N j+8 < K j ∧
      (N j)^2 + 2*remainder (N j) < 2*K j := by
  filter_upwards [sn.eventually (eventually_ge_atTop 16),
    eventual_gap kn sn (by norm_num : (0:ℝ)<1) (by rw [Real.lt_sqrt (by norm_num)];norm_num) hyp] with j n h
  have p : 0 < (N j:ℝ) := by exact_mod_cast (show 0 < N j by omega)
  have u := normalized (show 1 ≤ N j by omega) h.1
  have m := mul_pos h.2 (sq_pos_of_pos p)
  have q : (N j:ℝ)^2 + 2*(remainder (N j):ℝ) < 2*(K j:ℝ) := by linarith
  have r : (N j)^2 + 2*remainder (N j) < 2*K j := by exact_mod_cast q
  exact ⟨n,by nlinarith [Nat.zero_le (remainder (N j))],r⟩

theorem proportions (sn : Tendsto N atTop atTop)
    (ta : Tendsto (fun j => (A j:ℝ)/N j) atTop (𝓝 0))
    (tt : Tendsto (fun j => (T j:ℝ)/N j) atTop (𝓝 1))
    (th : Tendsto (fun j => ((trim (K j) (N j):ℝ)+2*((A j:ℝ)+1))/N j) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, 4*A j ≤ N j ∧ 3*N j ≤ 4*T j ∧
      4*(trim (K j) (N j)+2*(A j+1)) ≤ N j := by
  filter_upwards [sn.eventually (eventually_ge_atTop 1),ta.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<1/4)),tt.eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4<1)),
    th.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with j n a t h
  have p : (0:ℝ) < N j := by exact_mod_cast n
  constructor
  · have u : 4*(A j:ℝ) ≤ N j := by linarith [(div_lt_iff₀ p).mp a]
    exact_mod_cast u
  constructor
  · have u : 3*(N j:ℝ) ≤ 4*T j := by linarith [(lt_div_iff₀ p).mp t]
    exact_mod_cast u
  have u : 4*((trim (K j) (N j):ℝ)+2*((A j:ℝ)+1)) ≤ N j := by linarith [(div_lt_iff₀ p).mp h]
  exact_mod_cast u
end EarlyColors.Graph.Growth
end
