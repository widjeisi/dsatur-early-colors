module
public import CoreClique.Arms

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

namespace CoreClique
variable {a b c d : V} {l : Fin k}


noncomputable def excluded (G : Graph V) (f : V → Fin k) (i : Fin k) (b : V) :=
  insert i (dense G f i ∪ targets G f b)

structure Pool (G : Graph V) (f : V → Fin k) (s : Finset V)
    (S : Fin k → Finset V) (e : ℕ) (v u : V) (D : Finset (Fin k))
    (A B : Fin k → V) : Prop where
  book : Book G f s S e
  piv : Pivot G f (S (f v)) v f u
  arm : ∀ i ∈ D, Arm G f (S (f v)) v u i (A i) (B i)
  paid : ∀ i ∈ D, i ∉ s.image f
  small : ∀ i ∈ D, (cls f i).card ≤ 2
  many : 8*(e+1)+3 < D.card

namespace Pool
variable {D : Finset (Fin k)} {A B : Fin k → V}
  (P : Pool G f s S e v u D A B)
include P

theorem badCount (hi : i ∈ D) : (excluded G f i (B i)).card ≤ 3*(e+1)+1 := by
  have := P.book.few_dense (P.paid _ hi) (P.small _ hi)
  have := P.book.few_of_full _ (P.arm _ hi).full
  unfold excluded
  have := card_union_le (dense G f i) (targets G f (B i))
  have := card_insert_le i (dense G f i ∪ targets G f (B i))
  omega

theorem reserve (hi : i ∈ D) (hj : j ∈ D) (hl : l ∈ D) :
    ∃ m ∈ D, i ≠ m ∧ j ≠ m ∧ l ≠ m ∧
       A m ∉ G.N (B i) ∧ A m ∉ G.N (B j) ∧ m ∉ dense G f l := by
  let X := excluded G f i (B i)
  let Y := excluded G f j (B j)
  let Z := insert l (dense G f l)
  have non : ¬ D ⊆ X ∪ Y ∪ Z := by
    intro sub
    have := card_le_card sub
    have := card_union_le (X ∪ Y) Z
    have := card_union_le X Y
    have : X.card ≤ 3*(e+1)+1 := P.badCount hi
    have : Y.card ≤ 3*(e+1)+1 := P.badCount hj
    have : Z.card ≤ 2*(e+1)+1 := (card_insert_le _ _).trans
      (Nat.add_le_add_right (P.book.few_dense (P.paid _ hl) (P.small _ hl)) 1)
    have := P.many
    omega
  obtain ⟨m,hm,n⟩ := not_subset.mp non
  simp only [X,Y,Z,excluded,mem_union,mem_insert,not_or] at n
  rcases n with ⟨⟨⟨mi,di,ui⟩,mj,dj,uj⟩,ml,dl⟩
  exact ⟨m,hm,(Ne.symm mi),(Ne.symm mj),(Ne.symm ml),
    noCross P.piv (P.arm _ hi) (P.arm _ hm) (Ne.symm mi) di ui,
    noCross P.piv (P.arm _ hj) (P.arm _ hm) (Ne.symm mj) dj uj,dl⟩

theorem first_edge (hl : l ∈ D) (first : ∀ m ∈ D, (S l).card ≤ (S m).card)
    (hi : i ∈ D) (il : i ≠ l) : B l ∈ G.N (B i) := by
  obtain ⟨m,hm,im,lm,_,bi,bl,thin⟩ := P.reserve hi hl hl
  have no := noEarlyCross P.book P.piv (P.arm _ hl) (P.arm _ hm)
    (P.paid _ hl) (P.paid _ hm) (first _ hm) lm thin
  exact three_moves P.piv (P.arm _ hi) (P.arm _ hl) (P.arm _ hm) il im lm no bi bl

theorem edge (hl : l ∈ D) (first : ∀ m ∈ D, (S l).card ≤ (S m).card)
    (hi : i ∈ D) (hj : j ∈ D) (ij : i ≠ j) (one : j ∉ targets G f (B l)) :
    B j ∈ G.N (B i) := by
  classical
  by_cases il : i = l
  · subst i; exact G.symm _ _ (P.first_edge hl first hj ij.symm)
  by_cases jl : j = l
  · subst j; exact P.first_edge hl first hi ij
  have no : B l ∉ G.N (A j) := by
    intro hyp
    have z := P.arm _ hj
    exact one (mem_filter.mpr ⟨mem_univ _,A j,G.symm _ _ hyp,
      B j,G.symm _ _ (P.first_edge hl first hj jl),z.ab,z.left,z.right⟩)
  obtain ⟨m,hm,im,jm,lm,bi,bj,thin⟩ := P.reserve hi hj hl
  have step := noEarlyCross P.book P.piv (P.arm _ hl) (P.arm _ hm)
    (P.paid _ hl) (P.paid _ hm) (first _ hm) lm thin
  exact four_moves P.piv (P.arm _ hi) (P.arm _ hj) (P.arm _ hl) (P.arm _ hm)
    ij il im jl jm lm no step bi bj

theorem clique : ∃ U, G.Clique U ∧ D.card ≤ U.card + e := by
  classical
  obtain ⟨l,hl,first⟩ := exists_min_image D (fun i => (S i).card)
    (card_pos.mp (by have := P.many; omega))
  let I := D \ targets G f (B l)
  have sub : I ⊆ D := sdiff_subset
  have inc : u ∉ I.image B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact G.loopless _ (eq ▸ (P.arm _ (sub hi)).edge)
  refine ⟨insert u (I.image B),?_,?_⟩
  · have all (x) (hx : x ∈ I.image B) : x ∈ G.N u := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (P.arm i (sub hi)).edge
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|a
    · exact all y ((mem_insert.mp hy).resolve_left ne.symm)
    rcases mem_insert.mp hy with rfl|b
    · exact G.symm _ _ (all _ a)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    obtain ⟨j,hj,rfl⟩ := mem_image.mp b
    exact P.edge hl first (sub hi) (sub hj) (fun h => ne (congrArg B h)) (mem_sdiff.mp hj).2
  have inj : Set.InjOn B I := by
    intro i hi j hj eq
    exact (P.arm _ (sub hi)).right.symm.trans ((congrArg f eq).trans (P.arm _ (sub hj)).right)
  rw [card_insert_of_notMem inc,card_image_of_injOn inj]
  have z : D.card - (targets G f (B l)).card ≤ I.card := le_card_sdiff _ _
  have := P.book.few_of_full _ (P.arm _ hl).full
  omega
end Pool

end CoreClique
end EarlyColors.Graph.Growth
