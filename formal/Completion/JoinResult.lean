module
public import Completion.JoinLimits
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Real Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K D A : ℕ → ℕ} {V : ℕ → Type} [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)]
  {G : ∀ j, Graph (V j)} {f : ∀ j, V j → Fin (K j)}
  {S : ∀ j, Fin (K j) → Finset (V j)} {x y : ∀ j, V j}
  {T : ∀ j, Finset (V j)} {J : ∀ j, V j → Finset (Fin (K j))}
  {U : ∀ j, Finset (V j)} {R : ∀ j, V j → V j}
  {C : ∀ j, Finset (Fin (K j))} {P Q : ∀ j, Fin (K j) → V j}

theorem joint_clique
    (kn : Tendsto K atTop atTop) (sn : Tendsto (fun j => D j + A j) atTop atTop)
    (hyp : Tendsto (fun j => ((D j+A j:ℕ):ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (study : ∀ j, Study (G j) (f j) (x j) (y j) (S j) (D j) (A j))
    (pos : ∀ j, 1 ≤ D j)
    (good : ∀ᶠ j in atTop, Family (G j) (f j) (x j) (y j) (S j) (D j+A j) (A j) (T j) (J j) ∧
      Rich (T j) (J j) (D j+A j) (A j))
    (he : Tendsto (fun j => ((pairErrors (G j) (f j) (x j) (y j) (T j) +
      tripleErrors (G j) (f j) (T j):ℕ):ℝ) / ((D j+A j:ℕ):ℝ)^2) atTop (𝓝 0))
    (chi : ∀ j c, ∀ p : V j → Fin c, (G j).Proper p → K j ≤ c)
    (rep : ∀ᶠ j in atTop, Representatives (G j) (f j) (x j) (T j) (J j) (U j) (R j))
    (tu : Tendsto (fun j => ((U j).card:ℝ)/((D j+A j:ℕ):ℝ)) atTop (𝓝 1))
    (top : ∀ᶠ j in atTop, TopPairs (G j) (f j) (x j) (y j) (S j) (C j) (P j) (Q j) ∧
       Covered (G j) (f j) (S j) (P j) (C j) (T j) (J j))
    (tc : Tendsto (fun j => ((C j).card:ℝ)/((D j+A j:ℕ):ℝ)^2) atTop (𝓝 1)) :
    ∃ (I : ∀ j, Finset (V j)) (Z : ∀ j, Finset (Fin (K j))),
      (∀ᶠ j in atTop, Joined (G j) (f j) (x j) (y j) (I j) (U j) (R j) (Z j) (C j) (Q j)
        (radius (G j) (f j) (x j) (y j) (T j))) ∧
      Tendsto (fun j => ((I j).card:ℝ)/((D j+A j:ℕ):ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun j => ((Z j).card:ℝ)/(K j:ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun j => (patternErrors (G j) (f j) (R j) (I j):ℝ)/((D j+A j:ℕ):ℝ)^2)
        atTop (𝓝 0) := by
  classical
  let N := fun j => D j+A j
  let B := fun j => radius (G j) (f j) (x j) (y j) (T j)
  let H := fun j => quota (K j) (N j) (A j) (C j).card
  let L := fun j => Nat.sqrt (K j-(C j).card)+1
  have kr := k_ratio kn hyp
  have ta := (sharp kn sn hyp (fun j => (study j).data (pos j))).2
  have tb : Tendsto (fun j => (B j:ℝ)/N j) atTop (𝓝 0) := sqrtTiny sn he
  have tl : Tendsto (fun j => (L j:ℝ)/N j) atTop (𝓝 0) :=
    smallDrop sn kr tc (fun j => by simpa using card_le_card (subset_univ (C j)))
  have c (m : ℝ) : Tendsto (fun j => m/(N j:ℝ)) atTop (𝓝 0) :=
    (natReal.comp sn).const_div_atTop m
  have th : Tendsto (fun j => (H j:ℝ)/N j) atTop (𝓝 0) := by
    have t := ((trim_small kn sn hyp).add ((ta.add (c 1)).const_mul 2)).add tl
    simpa [H,N,L,quota,add_div,mul_div_assoc] using t
  have t0 : Tendsto (fun j => ((maxCross (K j) (N j)+N j+10:ℕ):ℝ)/(N j:ℝ)^2)
      atTop (𝓝 0) := by
    have r : Tendsto (fun j => (N j:ℝ)/N j) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j m
      exact (div_self (by positivity : (N j:ℝ) ≠ 0)).symm
    have b : Tendsto (fun j => 10/(N j:ℝ)^2) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Nat.cast_pow] using (natReal.comp (sqTop sn)).const_div_atTop 10
    simpa [add_div,N] using ((crossLimit sn kr).add (oSquare sn r)).add b
  let valid := fun j I Z =>
    Joined (G j) (f j) (x j) (y j) I (U j) (R j) Z (C j) (Q j) (B j) ∧
      (U j).card ≤ I.card+L j+B j ∧
      (C j).card ≤ Z.card+cutCost (K j) (N j) (H j)+B j
  have ok : ∀ᶠ j in atTop, ∃ I Z, valid j I Z := by
    have low := th.add (c 10)
    rw [add_zero] at low
    filter_upwards [good,rep,top,low.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      t0.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      tc.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))] with j g p r u v t
    have nz : (0:ℝ)<N j := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0<16) g.2.large)
    have l : (H j:ℝ)+10 < N j := by
      rw [←add_div,div_lt_one nz] at u
      exact u
    have small : H j + 10 ≤ N j + 1 := by
      have a : H j + 10 < N j := by exact_mod_cast l
      omega
    have hold : maxCross (K j) (N j)+N j+10 < (C j).card := by
      have b := lt_trans v t
      have h := (div_lt_div_iff_of_pos_right (sq_pos_of_pos nz)).mp b
      exact_mod_cast h
    exact g.1.joined (study j) p r.1 g.2 (chi j) r.2 small hold
  have all (j) : ∃ I Z, (∃ i z, valid j i z) → valid j I Z := by
    by_cases h : ∃ i z, valid j i z
    · obtain ⟨i,z,e⟩ := h
      exact ⟨i,z,fun _ => e⟩
    exact ⟨∅,∅,fun k => (h k).elim⟩
  choose I Z e using all
  have ti := clipFraction (U:=fun j => (I j).card) (B:=fun j => L j+B j) sn tu
    (by simpa [add_div,N] using tl.add tb) (ok.mono (fun j m =>
      ⟨card_le_card (e j m).1.left,by rw [←add_assoc];exact (e j m).2.1⟩))
  have tz : Tendsto (fun j => ((Z j).card:ℝ)/(N j:ℝ)^2) atTop (𝓝 1) := by
    have c1 : Tendsto (fun j => ((C j).card:ℝ)/((N j^2:ℕ):ℝ)) atTop (𝓝 1) := by
      simpa only [Nat.cast_pow] using tc
    have c2 : Tendsto (fun j => ((cutCost (K j) (N j) (H j)+B j:ℕ):ℝ)/((N j^2:ℕ):ℝ))
        atTop (𝓝 0) := by simpa [add_div,N] using (cutLimit sn kr th).add (oSquare sn tb)
    simpa only [Nat.cast_pow] using clipFraction (U:=fun j => (Z j).card) (sqTop sn) c1 c2
      (ok.mono (fun j m => ⟨card_le_card (e j m).1.right,by rw [←add_assoc];exact (e j m).2.2⟩))
  refine ⟨I,Z,ok.mono (fun j h => (e j h).1),ti,?_,patternsLimit sn ta tb ti he ?_⟩
  · have h := tz.div kr (by norm_num)
    rw [div_one] at h
    apply h.congr'
    filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j q
    have n : (0:ℝ) < N j := by exact_mod_cast q
    exact div_div_div_cancel_right₀ (by positivity : (N j:ℝ)^2 ≠ 0) _ _
  filter_upwards [ok,good,rep] with j h g m
  exact ((e j h).1.totals g.1 (study j) m g.2).trans
    (Nat.add_le_add_right (Nat.le_add_left _ _) _)
end EarlyColors.Graph.Growth
end
