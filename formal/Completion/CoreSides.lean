module
public import Completion.CoreBuild

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}
variable {A : Finset (Fin k)} {W L B : Fin k → V}
open CoreClique
open scoped Classical
variable {C : Finset (Fin k)} {P Q : Fin k → V} {l b c : Fin k}
  {U : Finset V} {R : V → V}

namespace Strong

/-- If the large cliques meet, both are in one closed neighbourhood.
Otherwise most of the second clique must be in the first neighbourhood X. -/
theorem sides (D : Study G f x y S d a) (H : TopPairs G f x y S C P Q)
    (cl : G.Clique U) (size : k ≤ U.card+(d+a)+n) :
    ∃ W : Finset V, G.Clique W ∧ W ⊆ G.N y ∧ W.card = C.card ∧
      (C.card ≤ (U ∩ G.N y).card+2*(d+a)+n+1 ∨
      Disjoint U W ∧ C.card ≤ (U ∩ G.N x).card+2*(d+a)+n+1) := by
  let W := C.image Q
  have inj : Set.InjOn Q C := fun i m j h e =>
    (H.high _ m).2.symm.trans ((congrArg f e).trans (H.high _ h).2)
  have eq : W.card = C.card := card_image_of_injOn inj
  have sub : W ⊆ G.N y := by
    intro z m
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    exact (H.high i h).1
  have clsW : G.Clique W := by
    intro r m t l ne
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    obtain ⟨j,a,rfl⟩ := mem_image.mp l
    exact H.joined _ h _ a (fun e => ne (congrArg Q e))
  refine ⟨W,clsW,sub,eq,?_⟩
  by_cases dj : Disjoint U W
  · refine Or.inr ⟨dj,?_⟩
    have u : Disjoint (U ∪ G.N x) W := disjoint_union_left.mpr ⟨dj,D.apart.mono_right sub⟩
    have lim := card_le_univ (U ∪ G.N x ∪ W)
    rw [card_union_of_disjoint u,D.book.size] at lim
    have := card_union_add_card_inter U (G.N x)
    have dx : (G.N x).card = k+d := D.dx
    omega
  left
  obtain ⟨z,p,q⟩ := not_disjoint_iff.mp dj
  have inc : U ∪ W ⊆ insert z (G.N z) := by
    intro r m
    by_cases e : r = z
    · exact mem_insert.mpr (.inl e)
    rcases mem_union.mp m with a|b
    · exact mem_insert_of_mem (cl z p r a (Ne.symm e))
    exact mem_insert_of_mem (clsW z q r b (Ne.symm e))
  have h := (card_le_card inc).trans (card_insert_le _ _)
  have d : (G.N z).card ≤ k+d := D.max z
  have := card_union_add_card_inter U W
  have := card_le_card (inter_subset_inter (Subset.rfl : U ⊆ U) sub)
  omega

end Strong
end EarlyColors.Graph.Growth
