module
public import Completion.HighLimits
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

theorem high_clique
    (kn : Tendsto K atTop atTop) (sn : Tendsto (fun j => D j + A j) atTop atTop)
    (hyp : Tendsto (fun j => ((D j+A j:ℕ):ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (study : ∀ j, Study (G j) (f j) (x j) (y j) (S j) (D j) (A j))
    (pos : ∀ j, 1 ≤ D j) (best : ∀ j, ∀ z ∈ (G j).N (x j), (G j).deg z ≤ (G j).deg (y j))
    (good : ∀ᶠ j in atTop, Family (G j) (f j) (x j) (y j) (S j) (D j+A j) (A j) (T j) (J j) ∧
      Rich (T j) (J j) (D j+A j) (A j))
    (tt : Tendsto (fun j => ((T j).card:ℝ)/((D j+A j:ℕ):ℝ)) atTop (𝓝 1))
    (he : Tendsto (fun j => ((pairErrors (G j) (f j) (x j) (y j) (T j) +
      tripleErrors (G j) (f j) (T j):ℕ):ℝ) / ((D j+A j:ℕ):ℝ)^2) atTop (𝓝 0)) :
    ∃ (C : ∀ j, Finset (Fin (K j))) (P Q : ∀ j, Fin (K j) → V j) (b : ℕ → ℕ),
    (∀ᶠ j in atTop, TopPairs (G j) (f j) (x j) (y j) (S j) (C j) (P j) (Q j) ∧
       GoodDegrees (G j) (K j) (D j+A j) (C j) (P j) (Q j) (b j) ∧
       ∀ i ∈ C j, ∃ w ∈ T j, i ∈ J j w ∧ edges (G j) (f j) (f j w) i = 3 ∧
         f j w ∉ (G j).seen (f j) (S j i) (P j i)) ∧
    Tendsto (fun j => (b j:ℝ)/((D j+A j:ℕ):ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun j => ((C j).card:ℝ)/((D j+A j:ℕ):ℝ)^2) atTop (𝓝 1) ∧
    Tendsto (fun j => ((C j).card:ℝ)/(K j:ℝ)) atTop (𝓝 1) := by
  classical
  let N := fun j => D j + A j
  let b := fun j => trim (K j) (N j)+A j+2
  let E := fun j => pairErrors (G j) (f j) (x j) (y j) (T j)+tripleErrors (G j) (f j) (T j)
  have ta := (sharp kn sn hyp (fun j => (study j).data (pos j))).2
  have tb : Tendsto (fun j => (b j:ℝ)/(N j:ℝ)) atTop (𝓝 0) := by
    have q : Tendsto (fun j => (2:ℝ)/N j) atTop (𝓝 0) := (natReal.comp sn).const_div_atTop _
    simpa [b,N,add_div] using ((trim_small kn sn hyp).add ta).add q
  let valid := fun j (C : Finset (Fin (K j))) (P Q : Fin (K j) → V j) =>
    (TopPairs (G j) (f j) (x j) (y j) (S j) C P Q ∧
       GoodDegrees (G j) (K j) (N j) C P Q (b j) ∧
       ∀ i ∈ C, ∃ w ∈ T j, i ∈ J j w ∧ edges (G j) (f j) (f j w) i = 3 ∧
         f j w ∉ (G j).seen (f j) (S j i) (P i)) ∧
    (C.card ≤ K j ∧ (T j).card * N j ≤ C.card+20*(N j+1)+4*margin (K j) (N j) (A j)+
      (T j).card*(trim (K j) (N j)+2*(A j+1))+E j)
  have ok : ∀ᶠ j in atTop, ∃ C P Q, valid j C P Q := by
    filter_upwards [good,ready kn sn hyp] with j h r
    obtain ⟨C,P,Q,p,d,a,e⟩ := h.1.high_finite (study j) (best j) r.2.1 ((study j).square r.2.2).1
    exact ⟨C,P,Q,⟨p,d,a⟩,by simpa using card_le_card (subset_univ C),
      e.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  have all (j) : ∃ C P Q, (∃ Z p q, valid j Z p q) → valid j C P Q := by
    by_cases h : ∃ Z p q, valid j Z p q
    · obtain ⟨C,P,Q,a⟩ := h
      exact ⟨C,P,Q,fun _ => a⟩
    exact ⟨∅,fun _ => x j,fun _ => x j,fun k => (h k).elim⟩
  choose C P Q h using all
  exact ⟨C,P,Q,b,ok.mono (fun j c => (h j c).1),tb,
    high_count kn sn hyp ta tt he (ok.mono (fun j c => (h j c).2))⟩
end EarlyColors.Graph.Growth
end
