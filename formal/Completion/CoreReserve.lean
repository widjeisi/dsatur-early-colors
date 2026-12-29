module
public import Completion.CoreStage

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

namespace Stage
variable (Z : Stage G f g x y S n s v u A L B)
include Z
variable {W' : Finset (Fin k)} (sub : W' ⊆ A) (sz : 8*(n+1)+3 < W'.card)
include sub sz

theorem reserve (hi : i ∈ A) (hj : j ∈ A) (hl : l ∈ A) :
    ∃ m ∈ W', i ≠ m ∧ j ≠ m ∧ l ≠ m ∧
       L m ∉ G.N (B i) ∧ L m ∉ G.N (B j) ∧ m ∉ dense G f l := by
  let X := bad G f g i (B i)
  let Y := bad G f g j (B j)
  let T := insert l (dense G f l)
  have non : ¬ W' ⊆ X ∪ Y ∪ T := by
    intro h
    have := card_le_card h
    have := card_union_le (X ∪ Y) T
    have := card_union_le X Y
    have : X.card ≤ 3*(n+1)+1 := Z.bound hi
    have : Y.card ≤ 3*(n+1)+1 := Z.bound hj
    have : T.card ≤ 2*(n+1)+1 := (card_insert_le _ _).trans
      (Nat.add_le_add_right (Z.book.few_dense (Z.pair _ hl).1 (Z.pair _ hl).2.le) 1)
    omega
  obtain ⟨m,hm,h⟩ := not_subset.mp non
  simp only [X,Y,T,bad,mem_union,mem_insert,not_or] at h
  rcases h with ⟨⟨⟨mi,di,ui⟩,mj,dj,uj⟩,ml,dl⟩
  have a := sub hm
  exact ⟨m,hm,(Ne.symm mi),(Ne.symm mj),(Ne.symm ml),
    noCross Z.piv (Z.arm _ hi) (Z.arm _ a) (Ne.symm mi) (Z.thin hi a di) ui,
    noCross Z.piv (Z.arm _ hj) (Z.arm _ a) (Ne.symm mj) (Z.thin hj a dj) uj,dl⟩

variable (hl : l ∈ A) (later : ∀ m ∈ W', (S l).card ≤ (S m).card)
include hl later

theorem lastEdge (hi : i ∈ A) (il : i ≠ l) : B l ∈ G.N (B i) := by
  obtain ⟨m,hm,im,lm,_,bi,bl,thin⟩ := Z.reserve sub sz hi hl hl
  have no := Z.avoid hl (sub hm) (later _ hm) lm thin
  exact three_moves Z.piv (Z.arm _ hi) (Z.arm _ hl) (Z.arm _ (sub hm)) il im lm no bi bl

theorem edge (hi : i ∈ A) (hj : j ∈ A) (ij : i ≠ j) (one : j ∉ targets G g (B l)) :
    B j ∈ G.N (B i) := by
  by_cases il : i = l
  · subst i; exact G.symm _ _ (Z.lastEdge sub sz hl later hj ij.symm)
  by_cases jl : j = l
  · subst j; exact Z.lastEdge sub sz hl later hi ij
  have no : B l ∉ G.N (L j) := by
    intro hyp
    have z := Z.arm _ hj
    exact one (mem_filter.mpr ⟨mem_univ _,L j,G.symm _ _ hyp,
      B j,G.symm _ _ (Z.lastEdge sub sz hl later hj jl),z.ab,z.left,z.right⟩)
  obtain ⟨m,hm,im,jm,lm,bi,bj,thin⟩ := Z.reserve sub sz hi hj hl
  have step := Z.avoid hl (sub hm) (later _ hm) lm thin
  exact four_moves Z.piv (Z.arm _ hi) (Z.arm _ hj) (Z.arm _ hl) (Z.arm _ (sub hm))
    ij il im jl jm lm no step bi bj

theorem clique : ∃ U, G.Clique U ∧ A.card ≤ U.card + (A ∩ targets G g (B l)).card := by
  let I := A \ targets G g (B l)
  have inc : I ⊆ A := sdiff_subset
  refine ⟨I.image B,?_,?_⟩
  · intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact Z.edge sub sz hl later (inc hi) (inc hj) (fun h => ne (congrArg B h)) (mem_sdiff.mp hj).2
  have inj : Set.InjOn B I := by
    intro i hi j hj eq
    exact (Z.arm _ (inc hi)).right.symm.trans ((congrArg g eq).trans (Z.arm _ (inc hj)).right)
  rw [card_image_of_injOn inj]
  exact (card_sdiff_add_card_inter A _).ge
end Stage

end Strong
end EarlyColors.Graph.Growth
