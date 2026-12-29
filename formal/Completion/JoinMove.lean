module
public import Completion.JoinBudget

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

theorem outside_union {I : Type} [DecidableEq I] {A B C : Finset I} (h : B.card+C.card < A.card) :
    ∃ i ∈ A, i ∉ B ∧ i ∉ C := by
  obtain ⟨i,m,n⟩ := exists_mem_notMem_of_card_lt_card ((card_union_le B C).trans_lt h)
  exact ⟨i,m,fun u => n (mem_union_left _ u),fun u => n (mem_union_right _ u)⟩

namespace TopPairs
variable (H : TopPairs G f x y S C P Q)
  (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
  (M : Representatives G f x T J U R)
include H

include F D
omit D H in
theorem job (cover : Covered G f S P C T J)
    (m : j ∈ C) (g : j ∈ J w) :
    edges G f (f w) j = 3 ∧ f w ∉ G.seen f (S j) (P j) := by
  obtain ⟨z,_,h,a,c⟩ := cover _ m
  rw [F.disjoint w z j g h]
  exact ⟨a,c⟩

include M
theorem job_near (cover : Covered G f S P C T J)
    (m : j ∈ C) (g : j ∈ J w) (h : w ∈ U) : P j ∉ G.N (R w) ∧ Q j ∈ G.N (R w) ∧
        ∀ v, f v = f w → v ≠ w → Touch G f v j → v = R w := by
  obtain ⟨a,c⟩ := job F cover m g
  have O := H.visits _ m
  have n := (F.privateFor _ (M.sub h) _ g).1
  obtain ⟨v,_,_,e,b⟩ := edge_direction n.toRequest D.book.good O.first O.last O.diff c
    (n.self D.book.good) a
  obtain ⟨u,t⟩ := M.agrees w h j g a
  obtain ⟨z,r,q⟩ := u
  have eq := (b _ (M.valid _ h).2.1 (M.valid _ h).1 z r q).1
  exact ⟨fun u => O.diff (b _ (M.valid _ h).2.1 (M.valid _ h).1 (P j) u O.first).2.symm,
    eq.symm ▸ e,t⟩

theorem can_free (cover : Covered G f S P C T J)
    (m : w ∈ U) {h : ℕ} (size : d+a+1 ≤ (J w ∩ C).card+h)
    (small : h+10 ≤ d+a+1) (many : maxCross k (d+a)+(d+a)+10 < C.card)
    (bad : Defect G f R (enoughSpace G C P Q (d+a) h) Q x y w b) :
    CanFree G f w b := by
  intro A cnt nb nw
  have fc := H.noLabel F (M.sub m)
  have fb := F.neq (M.sub m) bad.1
  have r := (M.valid w m).2.1
  have get (j) (u : j ∈ J w ∩ C) :=
    H.job_near F D M cover (mem_inter.mp u).2 (mem_inter.mp u).1 m
  rcases bad.2 with off|⟨hB,off⟩
  · obtain ⟨j,u,z⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (J w ∩ C).card by omega)
    have cj := (mem_inter.mp u).2
    have nj : f w ≠ j := fun e => fc (e.symm ▸ cj)
    refine ⟨{f w,j,b},?_,?_,shift_to_pair D.book.good r nj fb (get j u).2.2 off,?_⟩
    · have := card_insert_le (f w) ({j,b} : Finset (Fin k))
      have := card_insert_le j ({b} : Finset (Fin k))
      simp only [card_singleton] at *;omega
    · exact disjoint_left.mpr fun t h p => by
        simp only [mem_insert,mem_singleton] at p
        grind
    intro i hi ne
    have := (H.visits j cj).pair.2
    have := bad.1.2
    simp only [mem_insert,mem_singleton] at hi
    grind
  obtain ⟨cB,cap⟩ := mem_filter.mp hB
  obtain ⟨bC,bd⟩ := mem_filter.mp cB
  have s := card_insert_le b A
  obtain ⟨l,lm,sb,nl⟩ := outside_union (show (insert b A).card+(doubles G C P Q b).card <
    (J w ∩ C).card by omega)
  have lC := (mem_inter.mp lm).2
  have nl0 : Q b ∉ G.N (P l) := fun hit => nl (mem_filter.mpr ⟨lC,G.symm _ _ hit⟩)
  have y := card_insert_le l (insert b A)
  obtain ⟨j,jm,nj⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert l (insert b A)).card < (J w ∩ C).card by omega)
  have jC := (mem_inter.mp jm).2
  have kj : f w ≠ j := fun e => fc (e.symm ▸ jC)
  have q := card_insert_le j (insert l (insert b A))
  have q' := card_union_le (crosses G C P Q b) (doubles G C P Q l)
  have q'' := H.short D lC
  obtain ⟨c,cC,nn,xx⟩ := outside_union (show (insert j (insert l (insert b A))).card +
    (crosses G C P Q b ∪ doubles G C P Q l).card < C.card by omega)
  have nc0 : Q l ∉ G.N (P c) := fun hit => xx (mem_union_right _ (mem_filter.mpr ⟨cC,G.symm _ _ hit⟩))
  have nb0 : Q c ∉ G.N (P b) := fun hit => xx (mem_union_left _ (mem_filter.mpr ⟨cC,hit⟩))
  simp only [mem_insert,not_or] at sb nj nn
  have e := H.shift D.book.good lC bC cC sb.1 (Ne.symm nn.2.1) (Ne.symm nn.2.2.1)
    nl0 nb0 nc0 r fc kj (by simp [nj.1,nj.2.1,Ne.symm nn.1]) (get j jm).2.2 (get l lm).1 off
  refine ⟨{f w,j,l,b,c},?_,?_,e,?_⟩
  · have := card_insert_le (f w) ({j,l,b,c} : Finset (Fin k))
    have := card_insert_le j ({l,b,c} : Finset (Fin k))
    have := card_insert_le l ({b,c} : Finset (Fin k))
    have := card_insert_le b ({c} : Finset (Fin k))
    simp only [card_singleton] at *;omega
  · exact disjoint_left.mpr fun t h p => by
      simp only [mem_insert,mem_singleton] at p
      grind
  intro i hi ne
  have := (H.visits j jC).pair.2
  have := (H.visits l lC).pair.2
  have := (H.visits c cC).pair.2
  have := bad.1.2
  simp only [mem_insert,mem_singleton] at hi
  grind
end TopPairs
end EarlyColors.Graph.Growth
