module
public import Completion.CoreLate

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

structure Stage (G : Graph V) (f g : V → Fin k) (x y : V) (S : Fin k → Finset V)
    (n : ℕ) (s : Finset V) (v u : V) (A : Finset (Fin k)) (L B : Fin k → V) : Prop where
  book : Book G f {y,x} S n
  piv : Pivot G g s v g u
  arm : ∀ i ∈ A, Arm G g s v u i (L i) (B i)
  pair : ∀ i ∈ A, PairAt f x y i
  same : ∀ i ∈ A, ∀ z, g z = i ↔ f z = i

namespace Stage
variable (Z : Stage G f g x y S n s v u A L B)
include Z

theorem thin (hi : i ∈ A) (hj : j ∈ A) (h : j ∉ dense G f i) : j ∉ dense G g i := by
  intro bad
  apply h
  simpa only [dense,mem_filter,sameEdges (Z.same _ hi) (Z.same _ hj)] using bad

theorem avoid (hi : i ∈ A) (hj : j ∈ A) (pre : (S i).card ≤ (S j).card)
    (ne : i ≠ j) (small : j ∉ dense G f i) : B j ∉ G.N (L i) := by
  intro hit
  have pi := (Z.pair _ hi).1
  have pj := (Z.pair _ hj).1
  have E := Z.arm _ hi
  have F := Z.arm _ hj
  have bd := aligned Z.piv E F ne (Z.thin hi hj small)
  have old : i ∈ (S j).image f := by
    rcases Z.book.tr.ordered i pi j pj ne with h|h
    · exact h.2
    obtain ⟨_,r,hr,K⟩ := Z.book.tr.node j pj
    exact False.elim (K.fresh (hr.symm ▸ image_subset_image (Z.book.earlier pi pj pre) h.2))
  obtain ⟨_,r,hr,K⟩ := Z.book.tr.node j pj
  have tw : Twice G f (B j) i := ⟨L i,G.symm _ _ hit,B i,G.symm _ _ bd,E.ab,
    (Z.same _ hi _).mp E.left,(Z.same _ hi _).mp E.right⟩
  have sz := extra_edge K Z.book.good old (B j) (((Z.same _ hj _).mp F.right).trans hr.symm) tw
  rw [hr,swap] at sz
  exact small (mem_filter.mpr ⟨mem_univ _,sz⟩)

omit Z in
noncomputable def bad (G : Graph V) (f g : V → Fin k) (i : Fin k) (p : V) :=
  insert i (dense G f i ∪ targets G g p)

theorem bound (hi : i ∈ A) : (bad G f g i (B i)).card ≤ 3*(n+1)+1 := by
  have := Z.book.few_dense (Z.pair _ hi).1 (Z.pair _ hi).2.le
  have := local_degree (B i) (Z.arm _ hi).full
  have := Z.book.degree (B i)
  unfold bad
  have := card_union_le (dense G f i) (targets G g (B i))
  have := card_insert_le i (dense G f i ∪ targets G g (B i))
  omega
end Stage

end Strong
end EarlyColors.Graph.Growth
