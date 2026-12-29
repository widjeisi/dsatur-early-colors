module
public import EarlyColors.Bags
@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false

/-- Construct a rooting for each point of an interval representation. -/
theorem path_root {V : Type} (bag : Fin 4 → Finset V) (left right : V → Fin 4)
    (bounds : ∀ u, left u ≤ right u)
    (occurs : ∀ u j, u ∈ bag j ↔ left u ≤ j ∧ j ≤ right u)
    (r : Fin 4) : Nonempty (Rooting bag r) := by
  let h (i : Fin 4) := (i.val - r.val) + (r.val - i.val)
  let anc (i j : Fin 4) := (r ≤ i ∧ i ≤ j) ∨ (j ≤ i ∧ i ≤ r)
  let rootOf (v : V) := if r < left v then left v else if right v < r then right v else r
  refine ⟨⟨anc,h,rootOf,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i; unfold anc; omega
  · intro i; unfold anc; omega
  · unfold h; omega
  · intro i j l; unfold anc; omega
  · intro i j l; unfold anc h; omega
  · intro i j; unfold anc h; omega
  · intro v
    rw [occurs]
    have := bounds v
    unfold rootOf
    split_ifs <;> omega
  · intro v i hvi
    rw [occurs] at hvi
    unfold anc rootOf
    split_ifs <;> omega
  · intro v i j vj
    rw [occurs] at vj ⊢
    unfold anc rootOf
    split_ifs <;> omega
end EarlyColors.Graph
