module
public import Completion.CoreReserve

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

theorem firstPair (D : Study G f x y S d a) (big : d+a+4 < k) :
    ∃ v u, Opening G f {y,x} S (f v) v u ∧
      ∀ i ∈ paired f x y, i ∉ (S (f v)).image f := by
  obtain ⟨i,hi,order⟩ := exists_min_image (paired f x y) (fun i => (S i).card)
    (card_pos.mp (by have := D.many_pairs;omega))
  have p := paired_iff.mp hi
  obtain ⟨_,v,ev,H⟩ := D.book.tr.node i p.1
  subst i
  obtain ⟨u,eu,uv,full⟩ := Rigid.second D.book.good H p.2.le
  refine ⟨v,u,⟨p,rfl,H,eu,uv,full⟩,?_⟩
  intro i a m
  have pi := (paired_iff.mp a).1
  obtain ⟨_,w,ew,K⟩ := D.book.tr.node i pi
  exact K.fresh (ew.symm ▸ image_subset_image (D.book.earlier p.1 pi (order i a)) m)

theorem takeArm (D : Study G f x y S d a) (H : Pivot G g s v g u)
    (h : i ∈ paired f x y) (fresh : i ∉ s.image g) (diff : i ≠ g v)
    (same : ∀ z, g z = i ↔ f z = i) (no : i ∉ targets G f u) :
    ∃ w z, Arm G g s v u i w z := by
  have pr := paired_iff.mp h
  obtain ⟨z,hz,zv,ez⟩ := H.full i diff
  have zf := (same z).mp ez
  obtain ⟨w,ew,zw⟩ := D.book.another pr.1 zf
  have off : w ∉ G.N u := fun m => no
    (mem_filter.mpr ⟨mem_univ _,z,hz,w,m,zw,zf,ew⟩)
  have we := (same w).mpr ew
  have E : Pair g s v g i w z :=
    ⟨fresh,diff,we,ez,fun h => diff (we.symm.trans (congrArg g h)),zv,zw.symm,
      fun r _ er => pair_cases pr.2.le ew zf zw r ((same r).mp er)⟩
  exact ⟨w,z,E,off,hz,H.secondFull E off⟩

theorem losses (D : Study G f x y S d a) (H : TopPairs G f x y S C P Q)
    (F : Family G f x y S (d+a) a T J) (hi : i ∈ C)
    (cheap : (outsideBudget G f T (Q i)).card ≤ n)
    (m : f u = i) (full : Full G g u) (pairs : A ⊆ paired f x y)
    (same : ∀ j ∈ A, ∀ z, g z = j ↔ f z = j) :
    (A ∩ targets G g u).card ≤ a+1+n := by
  rcases H.both i hi u m with rfl|rfl
  · have := D.low _ (H.low i hi).1
    have := local_degree _ full
    have h := card_le_card (inter_subset_right (s₁:=A) (s₂:=targets G g (P i)))
    omega
  have le : A ∩ targets G g (Q i) ⊆ outsideBudget G f T (Q i) := by
    intro j hj
    obtain ⟨a,b⟩ := mem_inter.mp hj
    refine mem_sdiff.mpr ⟨sameDouble (same j a) b,?_⟩
    intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    have two := (paired_iff.mp (pairs a)).2
    have three : (cls f (f w)).card = 3 := (mem_filter.mp (F.touch w hw).2.2).2
    omega
  exact (card_le_card le).trans (cheap.trans (Nat.le_add_left _ _))

end Strong
end EarlyColors.Graph.Growth
