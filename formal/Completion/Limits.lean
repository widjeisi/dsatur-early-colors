module
public import Completion.Bounds
@[expose] public section
noncomputable section
namespace EarlyColors.Paper
open Filter Topology Real Compact Graph Graph.Growth.Rigid Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def normExcess (g : ℕ → ℕ) (k : ℕ) := ((g k:ℝ)-2*k)/√(k:ℝ)

theorem sqrtInf : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  apply tendsto_atTop.2
  intro b
  obtain ⟨n,h⟩ := exists_nat_gt b
  exact (eventually_ge_atTop n).mono (fun m a => h.le.trans (by exact_mod_cast a))

theorem below (c a : ℝ) : Tendsto (fun n : ℕ => c-a/√(n:ℝ)) atTop (𝓝 c) := by
  simpa using (tendsto_const_nhds (x:=c)).sub (sqrtInf.const_div_atTop a)
theorem above (c a : ℝ) : Tendsto (fun n : ℕ => c+a/√(n:ℝ)) atTop (𝓝 c) := by
  simpa using (tendsto_const_nhds (x:=c)).add (sqrtInf.const_div_atTop a)

theorem limits {u v w : ℕ → ℝ} {a b : ℝ}
    (l : Tendsto v atTop (𝓝 a)) (r : Tendsto w atTop (𝓝 b))
    (bounds : ∀ᶠ k in atTop, v k ≤ u k ∧ u k ≤ w k) :
    a ≤ liminf u atTop ∧ liminf u atTop ≤ limsup u atTop ∧ limsup u atTop ≤ b := by
  have lower (x : ℝ) (h : x < a) : ∀ᶠ k in atTop, x ≤ u k :=
    ((l.eventually (lt_mem_nhds h)).and bounds).mono (fun _ z => le_trans (le_of_lt z.1) z.2.1)
  have upper (x : ℝ) (h : b < x) : ∀ᶠ k in atTop, u k ≤ x :=
    ((r.eventually (gt_mem_nhds h)).and bounds).mono (fun _ z => z.2.2.trans (le_of_lt z.1))
  have A := isBoundedUnder_of_eventually_ge (lower (a-1) (by linarith))
  have B := isBoundedUnder_of_eventually_le (upper (b+1) (by linarith))
  refine ⟨?_,liminf_le_limsup B A,?_⟩
  · by_contra! h
    obtain ⟨x,hx,xa⟩ := exists_between h
    exact hx.not_ge (le_liminf_of_le B.isCoboundedUnder_ge (lower _ xa))
  by_contra! h
  obtain ⟨x,hx,xa⟩ := exists_between h
  exact xa.not_ge (limsup_le_of_le A.isCoboundedUnder_le (upper _ hx))

theorem asymptotic {g : ℕ → ℕ}
    (between : ∀ k, 432 ≤ k → m k ≤ g k ∧ g k ≤ M k) :
    1 ≤ liminf (normExcess g) atTop ∧
    liminf (normExcess g) atTop ≤ limsup (normExcess g) atTop ∧
    limsup (normExcess g) atTop ≤ √3 := by
  have low : Tendsto (fun n : ℕ => (1:ℝ)-33/√(√(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((Real.tendsto_sqrt_atTop.comp sqrtInf).const_div_atTop 33)
  refine limits low (above (√3) 16) ((eventually_ge_atTop 432).mono ?_)
  intro k hk
  obtain ⟨l,_,_,r⟩ := main_bounds k hk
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
    limsup (normExcess m) atTop ≤ √3 :=
  asymptotic (fun k h => ⟨le_rfl,(one_edge k (by omega)).2.1⟩)

theorem limits_M :
    1 ≤ liminf (normExcess M) atTop ∧
    liminf (normExcess M) atTop ≤ limsup (normExcess M) atTop ∧
    limsup (normExcess M) atTop ≤ √3 :=
  asymptotic (fun k h => ⟨(one_edge k (by omega)).2.1,le_rfl⟩)

theorem full_bounds (k : ℕ) (h : 3 ≤ k) :
    2*√((k:ℝ)+1) - 6 ≤ (mR k:ℝ)-2*k ∧ (mR k:ℝ)-2*k ≤ 2*√(k:ℝ)+1 := by
  obtain ⟨t,a,b⟩ := rigid_finite h
  have l : 4*(k:ℝ)+4 ≤ (((mR k-2*k:ℕ):ℝ)+6)^2 := by exact_mod_cast a
  rw [Nat.cast_sub t] at l
  push_cast at l
  have z : ((k:ℝ)+1) ≤ (((mR k:ℝ)-2*k+6)/2)^2 := by linarith
  have lo : √((k:ℝ)+1) ≤ ((mR k:ℝ)-2*k+6)/2 := by
    have := (show 2*(k:ℝ) ≤ mR k by exact_mod_cast t)
    exact (Real.sqrt_le_left (by linarith)).mpr z
  have up : (mR k:ℝ) ≤ 2*k+(rootUp (4*(k-1)):ℝ) := by exact_mod_cast b
  constructor <;> linarith [ceil_bound h]

theorem limit_full : Tendsto (normExcess mR) atTop (𝓝 2) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (below 2 6) (above 2 1)
  · refine (eventually_ge_atTop 3).mono ?_
    intro k hk
    have h : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have t := Real.sqrt_pos.mpr h
    unfold normExcess
    rw [le_div_iff₀ t,sub_mul,div_mul_cancel₀ _ t.ne']
    linarith [(full_bounds k hk).1,Real.sqrt_le_sqrt (by linarith : (k:ℝ) ≤ k+1)]
  refine (eventually_ge_atTop 3).mono ?_
  intro k hk
  have h : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have t := Real.sqrt_pos.mpr h
  unfold normExcess
  rw [div_le_iff₀ t,add_mul,div_mul_cancel₀ _ t.ne']
  exact (full_bounds k hk).2

theorem gap (k : ℕ) (h : 432 ≤ k) :
    (2-√3)*√(k:ℝ)-21 ≤ (mR k:ℝ)-m k := by
  have le := Real.sqrt_le_sqrt (by linarith : (k:ℝ) ≤ (k:ℝ)+1)
  linarith [(full_bounds k (by omega)).1,(main_bounds k h).2.1]
end EarlyColors.Paper
end
