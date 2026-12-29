module
public import Completion.CoreResult
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Real Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K D A : ℕ → ℕ} {V : ℕ → Type} [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)]
  {G : ∀ j, Graph (V j)} {f : ∀ j, V j → Fin (K j)}
  {S : ∀ j, Fin (K j) → Finset (V j)} {x y : ∀ j, V j}

def Boundary (G : ∀ j, Graph (V j)) (K : ℕ → ℕ) (x y : ∀ j, V j) : Prop :=
  ∃ l h r b : ℕ → ℕ,
    Tendsto (fun j => (l j:ℝ)/√(K j:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun j => (h j:ℝ)/(K j:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun j => (r j:ℝ)/(K j:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun j => (b j:ℝ)/√(K j:ℝ)) atTop (𝓝 1) ∧
    ∀ᶠ j in atTop, ∃ X Y U W : Finset (V j),
      X ⊆ (G j).N (x j) ∧ Y ⊆ (G j).N (y j) ∧ X.card = l j ∧ Y.card = h j ∧
      (G j).Clique (X ∪ Y) ∧ (G j).Clique U ∧ (G j).Clique W ∧
      W ⊆ (G j).N (y j) ∧ r j ≤ W.card ∧ K j ≤ U.card+b j ∧
      (r j ≤ (U ∩ (G j).N (y j)).card ∨
       Disjoint U W ∧ r j ≤ (U ∩ (G j).N (x j)).card) ∧
      ∀ Z, (G j).Clique Z → Z.card ≤ K j

theorem extremal_structure (kn : Tendsto K atTop atTop) (sn : Tendsto (fun j => D j + A j) atTop atTop)
    (hyp : Tendsto (fun j => ((D j+A j:ℕ):ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (study : ∀ j, Study (G j) (f j) (x j) (y j) (S j) (D j) (A j))
    (pos : ∀ j, 1 ≤ D j)
    (best : ∀ j, ∀ z ∈ (G j).N (x j), (G j).deg z ≤ (G j).deg (y j))
    (chi : ∀ j c, ∀ p : V j → Fin c, (G j).Proper p → K j ≤ c) : Boundary G K x y := by
  classical
  obtain ⟨T,J,good,tt,_,he⟩ := rigid_triples kn sn hyp study pos best
  obtain ⟨U,R,rep,tu⟩ := forced_clique sn study chi good tt he
  obtain ⟨C,P,Q,_,hs,_,tc,ck⟩ := high_clique kn sn hyp study pos best good tt he
  have top : ∀ᶠ j in atTop, TopPairs (G j) (f j) (x j) (y j) (S j) (C j) (P j) (Q j) ∧
       Covered (G j) (f j) (S j) (P j) (C j) (T j) (J j) :=
    hs.mono fun _ q => ⟨q.1,q.2.2⟩
  obtain ⟨I,Z,joined,ti,tz,_⟩ := joint_clique kn sn hyp study pos good he chi rep tu top tc
  obtain ⟨E,r,e,m,side⟩ := strong_core kn sn hyp study pos (good.mono fun _ q => q.1) top tc ck
  let N := fun j => D j+A j
  have change (c : ℕ → ℕ) (hc : Tendsto (fun j => (c j:ℝ)/N j) atTop (𝓝 1)) :
      Tendsto (fun j => (c j:ℝ)/√(K j:ℝ)) atTop (𝓝 1) := by
    have h := hc.mul hyp
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j a
    exact div_mul_div_cancel₀ (by positivity : (N j:ℝ) ≠ 0)
  refine ⟨fun j => (I j).card,fun j => (Z j).card,r,fun j => N j+E j,
    change _ ti,tz,m,?_,?_⟩
  · have self : Tendsto (fun j => (N j:ℝ)/N j) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [sn.eventually (eventually_ge_atTop 1)] with j a
      exact (div_self (by positivity : (N j:ℝ) ≠ 0)).symm
    exact change _ (by simpa [N,add_div] using self.add e)
  filter_upwards [joined,rep,top,side] with j h u t s
  obtain ⟨cl,le,ri,sx,sy,_⟩ := h.merge u t.1
  obtain ⟨M,W,cm,cw,sw,wm,lim,o⟩ := s
  refine ⟨(I j).image (R j),(Z j).image (Q j),M,W,sx,sy,le,ri,cl,cm,cw,sw,wm,
    by unfold N;omega,o,?_⟩
  intro L clique
  have inj : Set.InjOn (f j) L := fun z mz w mw eq => by
    by_contra ne
    exact (study j).book.good z w (clique z mz w mw ne) eq.symm
  simpa [card_image_of_injOn inj] using card_le_univ (L.image (f j))

end EarlyColors.Graph.Growth
end
