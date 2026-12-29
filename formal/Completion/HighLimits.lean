module
public import Completion.HighDegree
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Real Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {N K A T C E : ℕ → ℕ}

theorem k_ratio (kn : Tendsto K atTop atTop)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => (K j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1) := by
  have h := (hyp.inv₀ (by norm_num)).pow 2
  rw [inv_one,one_pow] at h
  apply h.congr'
  filter_upwards [kn.eventually (eventually_ge_atTop 1)] with j _
  simp only [inv_div,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem margin_tiny (sn : Tendsto N atTop atTop)
    (kr : Tendsto (fun j => (K j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1))
    (ta : Tendsto (fun j => (A j:ℝ)/N j) atTop (𝓝 0)) :
    Tendsto (fun j => (margin (K j) (N j) (A j):ℝ)/(N j:ℝ)^2) atTop (𝓝 0) := by
  have b (c : ℝ) := (natReal.comp sn).const_div_atTop c
  let E := fun j => K j*((A j+4)*(N j+1))
  have tt : Tendsto (fun j => (E j:ℝ)/((N j^2:ℕ):ℝ)^2) atTop (𝓝 0) := by
    have q := (kr.mul (ta.add (b 4))).mul ((b 1).const_add 1)
    rw [add_zero,mul_zero,add_zero,zero_mul] at q
    apply q.congr'
    filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j h
    have u : (0:ℝ) < N j := by exact_mod_cast h
    change ((K j:ℝ)/_)*((A j:ℝ)/_+4/(N j:ℝ))*(1+1/(N j:ℝ)) = _
    unfold E
    push_cast
    field_simp
  have t : Tendsto (fun j => N j^2) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_self_pow (by decide : 2 ≠ 0) (N j)) sn
  simpa only [Nat.cast_pow, E,margin] using sqrtTiny t tt

theorem high_count (kn : Tendsto K atTop atTop) (sn : Tendsto N atTop atTop)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (ta : Tendsto (fun j => (A j:ℝ)/N j) atTop (𝓝 0))
    (tt : Tendsto (fun j => (T j:ℝ)/N j) atTop (𝓝 1))
    (he : Tendsto (fun j => (E j:ℝ)/(N j:ℝ)^2) atTop (𝓝 0))
    (good : ∀ᶠ j in atTop, C j ≤ K j ∧ T j*N j ≤ C j+20*(N j+1)+
      4*margin (K j) (N j) (A j)+T j*(trim (K j) (N j)+2*(A j+1))+E j) :
    Tendsto (fun j => (C j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1) ∧
    Tendsto (fun j => (C j:ℝ)/(K j:ℝ)) atTop (𝓝 1) := by
  have kr := k_ratio kn hyp
  have mt := margin_tiny sn kr ta
  have h := trim_small kn sn hyp
  have b (c : ℝ) : Tendsto (fun j => c/(N j:ℝ)) atTop (𝓝 0) :=
    (natReal.comp sn).const_div_atTop c
  have low := (((tt.sub ((b 20).mul ((b 1).const_add 1))).sub (mt.const_mul 4)).sub
    (tt.mul (h.add ((ta.add (b 1)).const_mul 2)))).sub he
  simp only [zero_mul,mul_zero,add_zero,sub_zero] at low
  have r : Tendsto (fun j => (C j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low kr ?_ ?_
    · filter_upwards [sn.eventually (eventually_ge_atTop 1),good] with j h q
      have u : (0:ℝ) < N j := by exact_mod_cast h
      have p : (T j:ℝ)*N j ≤ (C j:ℝ)+20*(N j+1)+4*margin (K j) (N j) (A j)+
          (T j:ℝ)*(trim (K j) (N j)+2*((A j:ℝ)+1))+E j := by exact_mod_cast q.2
      field_simp
      linarith
    filter_upwards [good] with j q
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr q.1) (sq_nonneg _)
  refine ⟨r,?_⟩
  have val := r.div kr (by norm_num)
  rw [div_one] at val
  apply val.congr'
  filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j h
  have u : (0:ℝ) < N j := by exact_mod_cast h
  exact div_div_div_cancel_right₀ (by positivity : (N j:ℝ)^2 ≠ 0) _ _
end EarlyColors.Graph.Growth
end
