module
public import Completion.ClipResult
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Real Topology
set_option autoImplicit false
set_option maxHeartbeats 2800000

theorem sqrtTiny {N E : ℕ → ℕ} (sn : Tendsto N atTop atTop)
    (he : Tendsto (fun j => (E j:ℝ)/(N j:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun j => ((Nat.sqrt (E j)+1:ℕ):ℝ)/(N j:ℝ)) atTop (𝓝 0) := by
  have up := he.sqrt.add ((natReal.comp sn).const_div_atTop 1)
  rw [Real.sqrt_zero,zero_add] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards with j
  change _ ≤ √((E j:ℝ)/(N j:ℝ)^2)+1/(N j:ℝ)
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),Nat.cast_add,Nat.cast_one,add_div]
  exact add_le_add_left (div_le_div_of_nonneg_right (EarlyColors.Paper.nat_sqrt_bound _)
    (by positivity)) _

variable {K D A : ℕ → ℕ} {V : ℕ → Type} [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)]
  {G : ∀ j, Graph (V j)} {f : ∀ j, V j → Fin (K j)}
  {S : ∀ j, Fin (K j) → Finset (V j)} {x y : ∀ j, V j}
  {T : ∀ j, Finset (V j)} {J : ∀ j, V j → Finset (Fin (K j))}

theorem forced_clique
    (sn : Tendsto (fun j => D j + A j) atTop atTop)
    (study : ∀ j, Study (G j) (f j) (x j) (y j) (S j) (D j) (A j))
    (chi : ∀ j c, ∀ p : V j → Fin c, (G j).Proper p → K j ≤ c)
    (good : ∀ᶠ j in atTop, Family (G j) (f j) (x j) (y j) (S j) (D j+A j) (A j) (T j) (J j) ∧
      Rich (T j) (J j) (D j+A j) (A j))
    (tt : Tendsto (fun j => ((T j).card:ℝ)/((D j+A j:ℕ):ℝ)) atTop (𝓝 1))
    (he : Tendsto (fun j => ((pairErrors (G j) (f j) (x j) (y j) (T j) +
      tripleErrors (G j) (f j) (T j):ℕ):ℝ) / ((D j+A j:ℕ):ℝ)^2) atTop (𝓝 0)) :
    ∃ (U : ∀ j, Finset (V j)) (r : ∀ j, V j → V j),
      (∀ᶠ j in atTop, Representatives (G j) (f j) (x j) (T j) (J j) (U j) (r j)) ∧
      Tendsto (fun j => ((U j).card:ℝ)/((D j+A j:ℕ):ℝ)) atTop (𝓝 1) := by
  classical
  let b := fun j => radius (G j) (f j) (x j) (y j) (T j)
  let N := fun j => D j+A j
  have tiny : Tendsto (fun j => (b j:ℝ)/(N j:ℝ)) atTop (𝓝 0) := sqrtTiny sn he
  let valid := fun j U r => Representatives (G j) (f j) (x j) (T j) (J j) U r ∧
      (T j).card ≤ U.card + 4*b j
  have ok : ∀ᶠ j in atTop, ∃ U r, valid j U r := by
    filter_upwards [good, tiny.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<3/4))]
      with j h l
    have pos : 0 < (N j:ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0<16) h.2.large)
    have q : 4*(b j:ℝ) ≤ 3*N j := by linarith [(div_lt_iff₀ pos).mp l]
    have w : 4*b j ≤ 3*N j := by exact_mod_cast q
    exact h.1.forced (study j) h.2 (chi j) (show b j ≤ 3*N j/4 by omega)
  have all (j) : ∃ U r, (∃ Z p, valid j Z p) → valid j U r := by
    by_cases h : ∃ Z p, valid j Z p
    · obtain ⟨U,r,a⟩ := h
      exact ⟨U,r,fun _ => a⟩
    exact ⟨∅,id,fun k => (h k).elim⟩
  choose U r h using all
  refine ⟨U,r,ok.mono (fun j c => (h j c).1),?_⟩
  have lo := tt.sub (tiny.const_mul 4)
  rw [mul_zero,sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tt ?_ ?_
  · filter_upwards [ok] with j q
    have z : ((T j).card:ℝ) ≤ (U j).card+4*(b j:ℝ) := by exact_mod_cast (h j q).2
    change ((T j).card:ℝ)/(N j:ℝ) - 4*((b j:ℝ)/(N j:ℝ)) ≤ ((U j).card:ℝ)/(N j:ℝ)
    rw [←mul_div_assoc, ←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  filter_upwards [ok] with j q
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (h j q).1.sub)) (by positivity)
end EarlyColors.Graph.Growth
end
