module
public import Completion.JoinTotal
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Real Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {N K A T C E B U I Z W : ℕ → ℕ}

theorem clipFraction (sn : Tendsto N atTop atTop)
    (tt : Tendsto (fun j => (T j:ℝ)/N j) atTop (𝓝 1))
    (bb : Tendsto (fun j => (B j:ℝ)/N j) atTop (𝓝 0))
    (cut : ∀ᶠ j in atTop, U j ≤ T j ∧ T j ≤ U j+B j) :
    Tendsto (fun j => (U j:ℝ)/N j) atTop (𝓝 1) := by
  have l := tt.sub bb
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tt ?_ ?_
  · filter_upwards [cut,sn.eventually (eventually_ge_atTop 1)] with j h _
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add]
    exact_mod_cast h.2
  filter_upwards [cut] with j h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (by positivity)

theorem sqTop (sn : Tendsto N atTop atTop) : Tendsto (fun j => (N j)^2) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_self_pow (by decide : 2 ≠ 0) (N j)) sn

theorem oSquare (sn : Tendsto N atTop atTop)
    {l : ℝ} (t : Tendsto (fun j => (B j:ℝ)/N j) atTop (𝓝 l)) :
    Tendsto (fun j => (B j:ℝ)/(N j:ℝ)^2) atTop (𝓝 0) := by
  simpa only [Function.comp_def,div_div,pow_two] using
    t.div_atTop (natReal.comp sn)

theorem crossLimit (sn : Tendsto N atTop atTop)
    (kr : Tendsto (fun j => (K j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1)) :
    Tendsto (fun j => (maxCross (K j) (N j):ℝ)/(N j:ℝ)^2) atTop (𝓝 0) := by
  have n : Tendsto (fun j => (N j:ℝ)/N j) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j h
    exact (div_self (by positivity : (N j:ℝ) ≠ 0)).symm
  have up : Tendsto (fun j => ((N j+1:ℕ):ℝ)/N j) atTop (𝓝 1) := by
    simpa [add_div,Function.comp_def] using n.add ((natReal.comp sn).const_div_atTop 1)
  let H := fun j => K j*(N j+1)
  have g : Tendsto (fun j => (H j:ℝ)/((N j^2:ℕ):ℝ)^2) atTop (𝓝 0) := by
    have u := kr.mul (oSquare sn up)
    rw [mul_zero] at u
    apply u.congr'
    filter_upwards with j
    simp only [H,Nat.cast_mul,Nat.cast_pow,div_mul_div_comm,←pow_two]
  simpa only [Nat.cast_pow,maxCross,H] using sqrtTiny (sqTop sn) g

theorem cutLimit (sn : Tendsto N atTop atTop)
    (kr : Tendsto (fun j => (K j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1))
    (hb : Tendsto (fun j => (B j:ℝ)/N j) atTop (𝓝 0)) :
    Tendsto (fun j => (cutCost (K j) (N j) (B j):ℝ)/(N j:ℝ)^2) atTop (𝓝 0) := by
  have b (c : ℝ) : Tendsto (fun j => c/(N j:ℝ)) atTop (𝓝 0) := (natReal.comp sn).const_div_atTop c
  have ss : Tendsto (fun j => 1/(N j:ℝ)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_pow] using (natReal.comp (sqTop sn)).const_div_atTop 1
  have h := (((crossLimit sn kr).const_mul 2).add ((hb.add (b 11)).mul ((b 1).const_add 1))).add ss
  norm_num at h
  apply h.congr'
  filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j h
  unfold cutCost
  push_cast
  field_simp

theorem smallDrop (sn : Tendsto N atTop atTop)
    (kr : Tendsto (fun j => (K j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1))
    (c : Tendsto (fun j => (C j:ℝ)/(N j:ℝ)^2) atTop (𝓝 1))
    (le : ∀ j, C j ≤ K j) :
    Tendsto (fun j => ((Nat.sqrt (K j-C j)+1:ℕ):ℝ)/(N j:ℝ)) atTop (𝓝 0) := by
  apply sqrtTiny sn
  have q := kr.sub c
  rw [sub_self] at q
  apply q.congr'
  filter_upwards with j
  rw [Nat.cast_sub (le j),sub_div]

theorem patternsLimit (sn : Tendsto N atTop atTop)
    (ta : Tendsto (fun j => (A j:ℝ)/N j) atTop (𝓝 0))
    (tb : Tendsto (fun j => (B j:ℝ)/N j) atTop (𝓝 0))
    (ti : Tendsto (fun j => (I j:ℝ)/N j) atTop (𝓝 1))
    (he : Tendsto (fun j => (E j:ℝ)/(N j:ℝ)^2) atTop (𝓝 0))
    (good : ∀ᶠ j in atTop, W j+2*I j^2 ≤ E j + 2*I j*(N j+A j+B j+5)) :
    Tendsto (fun j => (W j:ℝ)/(N j:ℝ)^2) atTop (𝓝 0) := by
  have q : Tendsto (fun j => 5/(N j:ℝ)) atTop (𝓝 0) := (natReal.comp sn).const_div_atTop 5
  have hi := (he.add ((ti.const_mul 2).mul ((((ta.const_add 1).add tb).add q)))).sub
    ((ti.pow 2).const_mul 2)
  norm_num at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [good,sn.eventually (eventually_ge_atTop 1)] with j h n
  have e : (W j:ℝ)+2*(I j:ℝ)^2 ≤ (E j:ℝ) + 2*I j*((N j:ℝ)+A j+B j+5) := by exact_mod_cast h
  field_simp
  linarith
end EarlyColors.Graph.Growth
end
