module
public import Completion.TripleLimits
@[expose] public section
noncomputable section
namespace EarlyColors.Graph.Growth
open Finset Filter Real Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K D A : ℕ → ℕ} {V : ℕ → Type} [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)]
  {G : ∀ j, Graph (V j)} {f : ∀ j, V j → Fin (K j)}
  {S : ∀ j, Fin (K j) → Finset (V j)} {x y : ∀ j, V j}

/-- The selected triples, their private pairs, and both error counts.
Pairs of triples are ordered, and even the diagonal is charged as exceptional. -/
theorem rigid_triples (kn : Tendsto K atTop atTop)
    (sn : Tendsto (fun j => D j + A j) atTop atTop)
    (hyp : Tendsto (fun j => ((D j+A j:ℕ):ℝ)/√(K j:ℝ)) atTop (𝓝 1))
    (study : ∀ j, Study (G j) (f j) (x j) (y j) (S j) (D j) (A j))
    (pos : ∀ j, 1 ≤ D j) (best : ∀ j, ∀ z ∈ (G j).N (x j), (G j).deg z ≤ (G j).deg (y j)) :
    ∃ (T : ∀ j, Finset (V j)) (J : ∀ j, V j → Finset (Fin (K j))),
    (∀ᶠ j in atTop, Family (G j) (f j) (x j) (y j) (S j) (D j+A j) (A j) (T j) (J j) ∧
      Rich (T j) (J j) (D j+A j) (A j)) ∧
    Tendsto (fun j => ((T j).card:ℝ)/((D j+A j:ℕ):ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun j => ((trim (K j) (D j+A j):ℝ)+2*((A j:ℝ)+1))/((D j+A j:ℕ):ℝ))
      atTop (𝓝 0) ∧
    Tendsto (fun j => ((pairErrors (G j) (f j) (x j) (y j) (T j) +
      tripleErrors (G j) (f j) (T j):ℕ):ℝ) / ((D j+A j:ℕ):ℝ)^2) atTop (𝓝 0) := by
  classical
  let N := fun j => D j + A j
  have data := fun j => (study j).data (pos j)
  have early := ready kn sn hyp
  have get (j) : ∃ (T : Finset (V j)) (J : V j → Finset (Fin (K j))),
      3*N j+8 < K j → Family (G j) (f j) (x j) (y j) (S j) (N j) (A j) T J := by
    by_cases c : 3*N j+8 < K j
    · obtain ⟨T,J,q⟩ := (study j).extract c (pos j) (best j)
      exact ⟨T,J,fun _ => q⟩
    exact ⟨∅,fun _ => ∅,fun q => (c q).elim⟩
  choose T J good using get
  have h := family_limit (T:=fun j => (T j).card) kn sn hyp data (by
    filter_upwards [early] with j hj
    exact ⟨(good j hj.2.1).count,(good j hj.2.1).upper⟩)
  have ta := (sharp kn sn hyp data).2
  have props := proportions sn ta h.1 h.2
  have strong : ∀ᶠ j in atTop, Family (G j) (f j) (x j) (y j) (S j) (N j) (A j) (T j) (J j) ∧
      Rich (T j) (J j) (N j) (A j) := by
    filter_upwards [early,props] with j hj b
    have g := good j hj.2.1
    refine ⟨g,hj.1,b.1,b.2.1,?_⟩
    intro w m
    have u := g.many w m
    have v := b.2.2
    unfold N at u ⊢
    omega
  refine ⟨T,J,strong,h.1,h.2,error_limit kn sn hyp ta h.1 ?_⟩
  filter_upwards [early,strong] with j hj q
  exact q.1.total_errors (study j) q.2 (best j) ((study j).square hj.2.2).1

end EarlyColors.Graph.Growth
end
