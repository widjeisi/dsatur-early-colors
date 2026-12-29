module
public import Completion.TripleExtract
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Topology Real
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {K N B A T : ℕ → ℕ}

theorem trim_finite {k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (trim k n:ℝ)/n ≤ √|1-budgetRatio k n| + 1/n := by
  have u := normalized hn hk
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have h : ((n^2+remainder n-k:ℕ):ℝ) ≤ |1-budgetRatio k n| * (n:ℝ)^2 := by
    by_cases old : k ≤ n^2+remainder n
    · rw [Nat.cast_sub old]
      push_cast
      have t := mul_le_mul_of_nonneg_right (le_abs_self (1-budgetRatio k n))
        (sq_nonneg (n:ℝ))
      have w : (0:ℝ) ≤ |1-budgetRatio k n| *(n:ℝ)^2 := by positivity
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge old)]
    simp only [Nat.cast_zero]
    positivity
  have b := (EarlyColors.Paper.nat_sqrt_bound _).trans (Real.sqrt_le_sqrt h)
  rw [Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq a.le] at b
  rw [div_le_iff₀ a,add_mul,div_mul_cancel₀ _ a.ne']
  unfold trim
  push_cast
  linarith

theorem trim_small (kn : Tendsto K atTop atTop) (sn : Tendsto N atTop atTop)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => (trim (K j) (N j):ℝ)/N j) atTop (𝓝 0) := by
  have r := ratio_limit sn (by norm_num : (0:ℝ)<1) hyp
  norm_num at r
  have u : Tendsto (fun j => √|1-budgetRatio (K j) (N j)|+1/(N j:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (((tendsto_const_nhds (x:=(1:ℝ))).sub r).abs.sqrt.add ((natReal.comp sn).const_div_atTop 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [kn.eventually (eventually_ge_atTop 1),sn.eventually (eventually_ge_atTop 1)]
    with j p q
  exact trim_finite q p

theorem little_root (sn : Tendsto N atTop atTop) :
    Tendsto (fun j => (Nat.sqrt (N j+2):ℝ)/N j) atTop (𝓝 0) := by
  have up : Tendsto (fun j => 2/√(N j:ℝ)) atTop (𝓝 0) :=
    (EarlyColors.Paper.sqrtInf.comp sn).const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j hn
  have a : (1:ℝ) ≤ N j := by exact_mod_cast hn
  have t : (0:ℝ) < N j := by linarith
  have c : (Nat.sqrt (N j+2):ℝ) ≤ 2*√(N j:ℝ) := by
    apply (EarlyColors.Paper.nat_sqrt_bound _).trans
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    linarith
  rw [div_le_div_iff₀ t (Real.sqrt_pos.mpr t)]
  nlinarith [Real.sq_sqrt t.le,Real.sqrt_nonneg (N j:ℝ)]

theorem family_limit (kn : Tendsto K atTop atTop) (sn : Tendsto N atTop atTop)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (data : ∀ j, Data (K j) (N j) (B j) (A j))
    (count : ∀ᶠ j in atTop, N j+2*B j ≤ T j+2*N j+6+Nat.sqrt (N j+2)+
      3*trim (K j) (N j)+A j ∧ T j ≤ N j+2+Nat.sqrt (N j+2)) :
    Tendsto (fun j => (T j:ℝ)/N j) atTop (𝓝 1) ∧
    Tendsto (fun j => ((trim (K j) (N j):ℝ)+2*((A j:ℝ)+1))/N j) atTop (𝓝 0) := by
  obtain ⟨p,q⟩ := sharp kn sn hyp data
  have u := trim_small kn sn hyp
  have z := little_root sn
  have b (c : ℝ) : Tendsto (fun j => c/(N j:ℝ)) atTop (𝓝 0) :=
    (natReal.comp sn).const_div_atTop c
  have lo : Tendsto (fun j => 2*((B j:ℝ)/N j)-1-6/N j-(Nat.sqrt (N j+2):ℝ)/N j-
      3*((trim (K j) (N j):ℝ)/N j)-(A j:ℝ)/N j) atTop (𝓝 1) := by
    have h := (((((p.const_mul 2).sub_const 1).sub (b 6)).sub z).sub (u.const_mul 3)).sub q
    norm_num at h
    exact h
  have hi : Tendsto (fun j => 1+2/(N j:ℝ)+(Nat.sqrt (N j+2):ℝ)/N j) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add (b 2)).add z
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_,?_⟩
  · filter_upwards [count] with j h
    have e : (0:ℝ) < N j := by exact_mod_cast (data j).pos
    have c : (N j:ℝ)+2*B j ≤ (T j:ℝ)+2*N j+6+Nat.sqrt (N j+2)+
        3*trim (K j) (N j)+A j := by exact_mod_cast h.1
    field_simp
    linarith
  · filter_upwards [count] with j h
    have e : (0:ℝ) < N j := by exact_mod_cast (data j).pos
    have c : (T j:ℝ) ≤ (N j:ℝ)+2+Nat.sqrt (N j+2) := by exact_mod_cast h.2
    field_simp
    linarith
  simpa [add_div,mul_div_assoc] using u.add ((q.add (b 1)).const_mul 2)
end EarlyColors.Graph.Growth
end
