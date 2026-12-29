module
public import Completion.FMin
@[expose] public section
noncomputable section
namespace EarlyColors.Flex
open Graph Filter Topology Paper Real
set_option autoImplicit false
set_option maxHeartbeats 2200000

def coeff : ℝ := √(8/3 : ℝ)

theorem joint (k : ℕ) (hk : 338 ≤ k) :
    m k ≤ M₀ k ∧ M₀ k ≤ M k ∧ M k ≤ 2*k + Nat.sqrt (8*k/3)+21 := by
  obtain ⟨a,b⟩ := sandwich (k:=k) (by omega)
  obtain ⟨_,_,_,c,d⟩ := sandwichStar k hk
  exact ⟨a,b,c.trans d⟩

theorem rootFloor (k : ℕ) :
    (Nat.sqrt (8*k/3) : ℝ) ≤ coeff * √(k:ℝ) := by
  have a := Nat.div_mul_le_self (8*k) 3
  have le : ((8*k/3:ℕ):ℝ) * 3 ≤ 8*k := by exact_mod_cast a
  unfold coeff
  rw [←Real.sqrt_mul (by norm_num)]
  exact (nat_sqrt_bound _).trans (Real.sqrt_le_sqrt (by linarith))

theorem realUpper (k : ℕ) (hk : 338 ≤ k) :
    (M k:ℝ) ≤ ms₂ k ∧ (ms₂ k:ℝ)-2*k ≤ coeff * √(k:ℝ)+21 := by
  obtain ⟨_,_,_,a,b⟩ := sandwichStar k hk
  have h : (ms₂ k:ℝ) ≤ 2*k+(Nat.sqrt (8*k/3):ℝ)+21 := by exact_mod_cast b
  exact ⟨by exact_mod_cast a,by linarith [rootFloor k]⟩

theorem realLower (k : ℕ) (hk : 338 ≤ k) :
    √(8*((k:ℝ)-1)/3) - 2 ≤ (ms k:ℝ)-2*k := by
  obtain ⟨_,t,h⟩ := starLower k hk
  have a : 8*((k-1:ℕ):ℝ) ≤ 3*(((ms k-2*k:ℕ):ℝ)+2)^2 := by exact_mod_cast h
  rw [Nat.cast_sub t,Nat.cast_sub (by omega : 1 ≤ k)] at a
  push_cast at a
  have pos : 2*(k:ℝ) ≤ ms k := by exact_mod_cast t
  rw [sub_le_iff_le_add,Real.sqrt_le_left (by linarith)]
  linarith

theorem gap23 (k : ℕ) (hk : 338 ≤ k) : ms₂ k ≤ ms k + 23 := by
  obtain ⟨_,t,h⟩ := starLower k hk
  have q := (sandwichStar k hk).2.2.2.2
  have r := Nat.sqrt_le (8*k/3)
  have u := Nat.div_mul_le_self (8*k) 3
  by_contra! gt
  let z := ms k-2*k+2
  have g : 1 ≤ z := by unfold z;omega
  have z1 : 8*(k-1) ≤ 3*z^2 := h
  have l : (z+1)^2 ≤ (Nat.sqrt (8*k/3))^2 :=
    Nat.pow_le_pow_left (by unfold z;omega) 2
  have e : k-1+1=k := by omega
  nlinarith

theorem gaps (k : ℕ) (h : 432 ≤ k) :
    (M₀ k:ℝ)-m k ≤ (coeff-1)*√(k:ℝ)+33*√(√(k:ℝ))+21 ∧
    (2-coeff)*√(k:ℝ)-27 ≤ (mR k:ℝ)-m k := by
  obtain ⟨a,b⟩ := sandwich (k:=k) (by omega)
  have u : (m k:ℝ) ≤ M₀ k := by exact_mod_cast a
  have v : (M₀ k:ℝ) ≤ M k := by exact_mod_cast b
  obtain ⟨w,z⟩ := realUpper k (by omega)
  have le := Real.sqrt_le_sqrt (by linarith : (k:ℝ) ≤ (k:ℝ)+1)
  constructor
  · linarith [(main_bounds k h).1]
  linarith [(full_bounds k (by omega)).1]

theorem starLimit {g : ℕ → ℕ}
    (h : ∀ᶠ k in atTop, ms k ≤ g k ∧ g k ≤ ms₂ k) :
    Tendsto (normExcess g) atTop (𝓝 coeff) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (below coeff 3) (above coeff 21)
  · refine (h.and (eventually_ge_atTop 338)).mono ?_
    intro k b
    have hk := b.2
    have l : (ms k:ℝ) ≤ g k := by exact_mod_cast b.1.1
    have pos : (338:ℝ) ≤ k := by exact_mod_cast hk
    have sp := Real.sqrt_pos.mpr (by linarith : (0:ℝ) < k)
    have big : 1 ≤ √(8*((k:ℝ)-1)/3) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have le : coeff*√(k:ℝ) ≤ √(8*((k:ℝ)-1)/3)+1 := by
      unfold coeff
      rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by linarith)]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 8*((k:ℝ)-1)/3)]
    unfold normExcess
    rw [le_div_iff₀ sp,sub_mul,div_mul_cancel₀ _ sp.ne']
    linarith [realLower k hk]
  refine (h.and (eventually_ge_atTop 338)).mono ?_
  intro k b
  have hk := b.2
  have l : (g k:ℝ) ≤ ms₂ k := by exact_mod_cast b.1.2
  have sp := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k) : (0:ℝ) < k)
  unfold normExcess
  rw [div_le_iff₀ sp,add_mul,div_mul_cancel₀ _ sp.ne']
  linarith [(realUpper k hk).2]

theorem threeStar :
    Tendsto (normExcess ms) atTop (𝓝 coeff) ∧
    Tendsto (normExcess ms₀) atTop (𝓝 coeff) ∧
    Tendsto (normExcess ms₂) atTop (𝓝 coeff) := by
  have ev := eventually_ge_atTop (338:ℕ)
  refine ⟨starLimit (ev.mono ?_),starLimit (ev.mono ?_),starLimit (ev.mono ?_)⟩
  all_goals
    intro k hk
    obtain ⟨_,u,v,_,_⟩ := sandwichStar k hk
    constructor <;> omega

theorem conditional (h : ∀ᶠ k in atTop, restricted none k (m k)) :
    (∀ᶠ k in atTop, M₀ k ≤ m k + 23) ∧
    ∀ g : ℕ → ℕ, (∀ᶠ k in atTop, m k ≤ g k ∧ g k ≤ M k) →
      Tendsto (normExcess g) atTop (𝓝 coeff) := by
  have l : ∀ᶠ k in atTop, ms k ≤ m k :=
    h.mono (fun _ a => (least_spec ⟨_,a⟩).2 _ a)
  constructor
  · refine (l.and (eventually_ge_atTop 338)).mono ?_
    intro k a
    exact (joint k a.2).2.1.trans ((sandwichStar k a.2).2.2.2.1.trans
      ((gap23 k a.2).trans (Nat.add_le_add_right a.1 _)))
  intro g hg
  apply starLimit
  exact ((l.and hg).and (eventually_ge_atTop 338)).mono (fun k a =>
    ⟨a.1.1.trans a.1.2.1,a.1.2.2.trans (sandwichStar k a.2).2.2.2.1⟩)

theorem asymptotic {g : ℕ → ℕ}
    (between : ∀ k, 432 ≤ k → m k ≤ g k ∧ g k ≤ M k) :
    1 ≤ liminf (normExcess g) atTop ∧
    liminf (normExcess g) atTop ≤ limsup (normExcess g) atTop ∧
    limsup (normExcess g) atTop ≤ coeff := by
  have low : Tendsto (fun n : ℕ => (1:ℝ)-33/√(√(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((Real.tendsto_sqrt_atTop.comp sqrtInf).const_div_atTop 33)
  refine limits low (above coeff 21) ((eventually_ge_atTop 432).mono ?_)
  intro k hk
  have l := (main_bounds k hk).1
  obtain ⟨u,r⟩ := realUpper k (by omega)
  have a : (m k:ℝ) ≤ g k := by exact_mod_cast (between _ hk).1
  have b : (g k:ℝ) ≤ M k := by exact_mod_cast (between _ hk).2
  have pos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have sp := Real.sqrt_pos.mpr pos
  have qpos := Real.sqrt_pos.mpr sp
  unfold normExcess
  constructor
  · rw [le_div_iff₀ sp,sub_mul,one_mul,show (33:ℝ) / √(√(k:ℝ)) * √(k:ℝ) = 33*√(√(k:ℝ)) from by
      rw [div_mul_eq_mul_div,div_eq_iff qpos.ne']
      nlinarith [Real.sq_sqrt sp.le]]
    linarith
  rw [div_le_iff₀ sp,add_mul,div_mul_cancel₀ _ sp.ne']
  linarith

theorem limits_m :
    1 ≤ liminf (normExcess m) atTop ∧
    liminf (normExcess m) atTop ≤ limsup (normExcess m) atTop ∧
    limsup (normExcess m) atTop ≤ coeff :=
  asymptotic (fun k h => ⟨le_rfl,(one_edge k (by omega)).2.1⟩)

theorem limits_M :
    1 ≤ liminf (normExcess M) atTop ∧
    liminf (normExcess M) atTop ≤ limsup (normExcess M) atTop ∧
    limsup (normExcess M) atTop ≤ coeff :=
  asymptotic (fun k h => ⟨(one_edge k (by omega)).2.1,le_rfl⟩)

theorem limits_original :
    1 ≤ liminf (normExcess M₀) atTop ∧
    liminf (normExcess M₀) atTop ≤ limsup (normExcess M₀) atTop ∧
    limsup (normExcess M₀) atTop ≤ coeff :=
  asymptotic (fun k h => sandwich (by omega))

end EarlyColors.Flex
end
