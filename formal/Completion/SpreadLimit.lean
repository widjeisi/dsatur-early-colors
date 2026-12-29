module
public import Completion.Concentration
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Topology Real
set_option autoImplicit false
set_option maxHeartbeats 2500000

structure Data (k n b a : ℕ) : Prop where
  pos : 1 ≤ n
  count : b ≤ n+2
  gap : n^2+2*remainder n < 2*k →
    2*(k:ℝ)+(2*(a:ℝ)+b-n)^2 ≤ (n:ℝ)^2+(b:ℝ)^2+2*(remainder n:ℝ)

theorem Study.data {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
    {k d a : ℕ} {f : V → Fin k} {x y : V} {S : Fin k → Finset V}
    (D : Study G f x y S d a) (h : 1 ≤ d) :
    Data k (d+a) (bulk f {y,x} (G.N x)).card a :=
  ⟨by omega,D.bulkle,fun z => (D.square z).2.2⟩

def budgetRatio (k n : ℕ) := 2 / ((n:ℝ)/√(k:ℝ))^2 - 1 - 216/√(n:ℝ)

theorem normalized {k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    budgetRatio k n * (n:ℝ)^2 ≤ 2*(k:ℝ) - (n:ℝ)^2 - 2*(remainder n:ℝ) := by
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have b : (0:ℝ) < k := by exact_mod_cast hk
  have r := small_remainder hn
  unfold budgetRatio
  rw [div_pow,Real.sq_sqrt b.le,sub_mul,sub_mul,one_mul,div_div_eq_mul_div,
    div_mul_cancel₀ _ (by positivity)]
  have eq : 216/√(n:ℝ)*(n:ℝ)^2 = 216*(n:ℝ)*√(n:ℝ) := by
    rw [div_mul_eq_mul_div,div_eq_iff (Real.sqrt_pos.mpr a).ne']
    nlinarith [congrArg (fun y : ℝ => (n:ℝ)*y) (Real.sq_sqrt a.le)]
  linarith

theorem large_gap {k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p : 0 < budgetRatio k n) :
    n^2+2*remainder n < 2*k := by
  have t : (0:ℝ) < n := by exact_mod_cast hn
  have u := normalized hn hk
  have l : (n:ℝ)^2 + 2*(remainder n:ℝ) < 2*(k:ℝ) := by
    linarith [mul_pos p (sq_pos_of_pos t)]
  exact_mod_cast l

theorem Data.bounds {k n b a : ℕ} (D : Data k n b a) (hk : 1 ≤ k)
    (p : 0 < budgetRatio k n) :
    √(budgetRatio k n) ≤ (b:ℝ)/n ∧ (b:ℝ)/n ≤ 1+2/n ∧
    (2*((a:ℝ)/n)+(b:ℝ)/n-1)^2 ≤ ((b:ℝ)/n)^2 - budgetRatio k n := by
  have h := D.gap (large_gap D.pos hk p)
  have t : (0:ℝ) < n := by exact_mod_cast D.pos
  have q := normalized D.pos hk
  have count : (b:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast D.count
  refine ⟨?_,?_,?_⟩
  · rw [Real.sqrt_le_left (by positivity),div_pow,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*(a:ℝ)+b-n)]
  · rw [div_le_iff₀ t,add_mul,div_mul_cancel₀ _ t.ne'];linarith
  field_simp
  linarith

variable {K N B A : ℕ → ℕ} {c : ℝ}

theorem natReal : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n,h⟩ := exists_nat_gt b
  exact (eventually_ge_atTop n).mono (fun m a => h.le.trans (by exact_mod_cast a))

theorem ratio_limit (sn : Tendsto N atTop atTop)
    (hc : 0 < c) (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun j => budgetRatio (K j) (N j)) atTop (𝓝 (2/c^2-1)) := by
  have m := ((tendsto_const_nhds (x:=(2:ℝ))).div (hyp.pow 2) (by positivity)).sub
    (tendsto_const_nhds (x:=(1:ℝ)))
  simpa [budgetRatio,Function.comp_def] using
    m.sub ((EarlyColors.Paper.sqrtInf.comp sn).const_div_atTop 216)

theorem eventual_gap (kn : Tendsto K atTop atTop) (sn : Tendsto N atTop atTop)
    (hc : 0 < c) (lt : c < √2)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 c)) :
    ∀ᶠ j in atTop, 1 ≤ K j ∧ 0 < budgetRatio (K j) (N j) := by
  have pos : 0 < 2/c^2-1 := by
    rw [sub_pos,lt_div_iff₀ (by positivity),one_mul]
    exact (Real.lt_sqrt hc.le).mp lt
  exact (kn.eventually (eventually_ge_atTop 1)).and ((ratio_limit sn hc hyp).eventually
    (lt_mem_nhds pos))

theorem beta_lower (kn : Tendsto K atTop atTop) (sn : Tendsto N atTop atTop)
    (hc : 0 < c) (lt : c < √2)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 c))
    (data : ∀ j, Data (K j) (N j) (B j) (A j)) :
    √(2/c^2-1) ≤ liminf (fun j => (B j:ℝ)/(N j:ℝ)) atTop := by
  have hi : Tendsto (fun j => 1+(2:ℝ)/N j) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((natReal.comp sn).const_div_atTop 2)
  refine (EarlyColors.Paper.limits (ratio_limit sn hc hyp).sqrt hi ?_).1
  filter_upwards [eventual_gap kn sn hc lt hyp] with j p
  have h := (data j).bounds p.1 p.2
  exact ⟨h.1,h.2.1⟩

theorem sharp (kn : Tendsto K atTop atTop) (sn : Tendsto N atTop atTop)
    (hyp : Tendsto (fun j => (N j:ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (data : ∀ j, Data (K j) (N j) (B j) (A j)) :
    Tendsto (fun j => (B j:ℝ)/(N j:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun j => (A j:ℝ)/(N j:ℝ)) atTop (𝓝 0) := by
  have l : Tendsto (fun j => budgetRatio (K j) (N j)) atTop (𝓝 1) := by
    have u := ratio_limit sn (by norm_num : (0:ℝ)<1) hyp
    norm_num at u;exact u
  have hi : Tendsto (fun j => 1+(2:ℝ)/N j) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((natReal.comp sn).const_div_atTop 2)
  have h := eventual_gap kn sn (by norm_num : (0:ℝ)<1)
    (by rw [Real.lt_sqrt (by norm_num)]; norm_num) hyp
  have beta : Tendsto (fun j => (B j:ℝ)/(N j:ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using l.sqrt :
      Tendsto (fun j => √(budgetRatio (K j) (N j))) atTop (𝓝 1)) hi ?_ ?_
    · exact h.mono fun j p => ((data j).bounds p.1 p.2).1
    exact h.mono fun j p => ((data j).bounds p.1 p.2).2.1
  refine ⟨beta,?_⟩
  have upper : Tendsto (fun j => (√(((B j:ℝ)/N j)^2-budgetRatio (K j) (N j)) +
      1-(B j:ℝ)/N j)/2) atTop (𝓝 0) := by
    simpa using (((((beta.pow 2).sub l).sqrt.add (tendsto_const_nhds (x:=(1:ℝ)))).sub beta).div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · exact Eventually.of_forall (fun j => by positivity)
  filter_upwards [h] with j p
  have z := ((data j).bounds p.1 p.2).2.2
  have m := Real.sqrt_le_sqrt z
  rw [Real.sqrt_sq_eq_abs] at m
  linarith [(le_abs_self _).trans m]
end EarlyColors.Graph.Growth
end
