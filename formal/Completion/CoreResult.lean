module
public import Completion.CoreLimits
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
  {C : ∀ j, Finset (Fin (K j))} {P Q : ∀ j, Fin (K j) → V j}

theorem strong_core (kn : Tendsto K atTop atTop) (sn : Tendsto (fun j => D j + A j) atTop atTop)
    (hyp : Tendsto (fun j => ((D j+A j:ℕ):ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (study : ∀ j, Study (G j) (f j) (x j) (y j) (S j) (D j) (A j))
    (pos : ∀ j, 1 ≤ D j)
    (good : ∀ᶠ j in atTop, Family (G j) (f j) (x j) (y j) (S j) (D j+A j) (A j) (T j) (J j))
    (top : ∀ᶠ j in atTop, TopPairs (G j) (f j) (x j) (y j) (S j) (C j) (P j) (Q j) ∧
       Covered (G j) (f j) (S j) (P j) (C j) (T j) (J j))
    (tc : Tendsto (fun j => ((C j).card:ℝ)/((D j+A j:ℕ):ℝ)^2) atTop (𝓝 1))
    (ck : Tendsto (fun j => ((C j).card:ℝ)/(K j:ℝ)) atTop (𝓝 1)) :
    ∃ E r : ℕ → ℕ, Tendsto (fun j => (E j:ℝ)/((D j+A j:ℕ):ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun j => (r j:ℝ)/(K j:ℝ)) atTop (𝓝 1) ∧
      ∀ᶠ j in atTop, ∃ U W : Finset (V j), (G j).Clique U ∧ (G j).Clique W ∧
        W ⊆ (G j).N (y j) ∧ r j ≤ W.card ∧ K j ≤ U.card+(D j+A j)+E j ∧
        (r j ≤ (U ∩ (G j).N (y j)).card ∨
        Disjoint U W ∧ r j ≤ (U ∩ (G j).N (x j)).card) := by
  let N := fun j => D j+A j
  have kr := k_ratio kn hyp
  have ta := (sharp kn sn hyp (fun j => (study j).data (pos j))).2
  obtain ⟨small,big⟩ := Strong.result (C:=fun j => (C j).card) sn kr tc
  let E := fun j => 2*(A j+1+Strong.shortage (K j) (N j) (C j).card)+6
  let B := fun j => 2*N j+E j+1
  let r := fun j => (C j).card-B j
  have c (i : ℝ) : Tendsto (fun j => i/(N j:ℝ)) atTop (𝓝 0) := (natReal.comp sn).const_div_atTop i
  have te : Tendsto (fun j => (E j:ℝ)/N j) atTop (𝓝 0) := by
    simpa [E,N,add_div,mul_div_assoc] using (((ta.add (c 1)).add small).const_mul 2).add (c 6)
  have self : Tendsto (fun j => (N j:ℝ)/N j) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j m
    exact (div_self (by positivity : (N j:ℝ) ≠ 0)).symm
  have tb : Tendsto (fun j => (B j:ℝ)/N j) atTop (𝓝 2) := by
    simpa [B,add_div,mul_div_assoc] using ((self.const_mul 2).add te).add (c 1)
  have bk : Tendsto (fun j => (B j:ℝ)/(K j:ℝ)) atTop (𝓝 0) := by
    have h := (oSquare sn tb).div kr (by norm_num)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j m
    exact div_div_div_cancel_right₀ (by positivity : (N j:ℝ)^2 ≠ 0) _ _
  refine ⟨E,r,te,clipFraction kn ck bk (Eventually.of_forall fun j => by unfold r;omega),?_⟩
  filter_upwards [good,top,big] with j f h b
  obtain ⟨U,cl,le⟩ := Strong.build (study j) h.1 f h.2 b (pos j)
  have l : K j ≤ U.card+(D j+A j)+E j := by unfold E N;omega
  obtain ⟨W,w,s,n,o⟩ := Strong.sides (study j) h.1 cl l
  refine ⟨U,W,cl,w,s,by unfold r;omega,l,?_⟩
  unfold r B N
  rcases o with m|⟨m,t⟩
  · exact .inl (by omega)
  exact .inr ⟨m,by omega⟩

end EarlyColors.Graph.Growth
end
