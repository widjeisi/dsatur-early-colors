module
public import Completion.CoreSides
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Real Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Strong
variable {N K C : ℕ → ℕ}

theorem ratio (n c b : ℕ) (p : 1 ≤ n) :
    (((b-c)/n:ℕ):ℝ)/(n:ℝ) ≤ |(b:ℝ)/(n:ℝ)^2-(c:ℝ)/(n:ℝ)^2| := by
  by_cases e : c ≤ b
  · rw [←sub_div,←Nat.cast_sub e]
    apply le_trans _ (le_abs_self _)
    have hn : (0:ℝ)<n := by exact_mod_cast p
    rw [div_le_div_iff₀ hn (by positivity),pow_two,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self (b-c) n)
      (by positivity)
  rw [Nat.sub_eq_zero_of_le (not_le.mp e).le,Nat.zero_div,Nat.cast_zero,zero_div]
  exact abs_nonneg _

theorem result (sn : Tendsto N atTop atTop)
    (kr : Tendsto (fun j => (K j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1))
    (tc : Tendsto (fun j => (C j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1)) :
    Tendsto (fun j => (shortage (K j) (N j) (C j):ℝ)/N j) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, maxCross (K j) (N j) + 16*(N j+1) < C j) := by
  have self : Tendsto (fun j => (N j:ℝ)/N j) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j m
    exact (div_self (by positivity : (N j:ℝ) ≠ 0)).symm
  have p : Tendsto (fun j => ((N j+1:ℕ):ℝ)/N j) atTop (𝓝 1) := by
    simpa [add_div,Function.comp_def] using self.add ((natReal.comp sn).const_div_atTop 1)
  have one : Tendsto (fun j => (N j:ℝ)^2/(N j:ℝ)^2) atTop (𝓝 1) := by
    simpa only [Nat.cast_pow] using (show Tendsto (fun j => ((N j^2:ℕ):ℝ)/((N j^2:ℕ):ℝ))
      atTop (𝓝 1) from by
        apply tendsto_const_nhds.congr'
        filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j m
        exact (div_self (by positivity : ((N j^2:ℕ):ℝ) ≠ 0)).symm)
  have r := oSquare sn p
  have b := crossLimit sn kr
  have total : Tendsto (fun j => ((N j^2+32*(N j+1)+2*maxCross (K j) (N j):ℕ):ℝ)/(N j:ℝ)^2)
      atTop (𝓝 1) := by
    simpa [add_div,mul_div_assoc] using (one.add (r.const_mul 32)).add (b.const_mul 2)
  constructor
  · have up := (total.sub tc).abs
    rw [sub_self,abs_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
      (Eventually.of_forall (fun _ => by positivity)) ?_
    filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j m
    exact ratio _ _ _ m
  have t : Tendsto (fun j => ((maxCross (K j) (N j)+16*(N j+1):ℕ):ℝ)/(N j:ℝ)^2)
      atTop (𝓝 0) := by
    simpa [add_div,mul_div_assoc] using b.add (r.const_mul 16)
  filter_upwards [sn.eventually (eventually_ge_atTop 1),
    t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    tc.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))] with j m p q
  exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : 0 < (N j:ℝ)^2)).mp (lt_trans p q)
end Strong

end EarlyColors.Graph.Growth
end
