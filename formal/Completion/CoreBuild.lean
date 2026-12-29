module
public import Completion.CorePick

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

theorem build (D : Study G f x y S d a) (H : TopPairs G f x y S C P Q)
    (F : Family G f x y S (d+a) a T J) (cover : Covered G f S P C T J)
    (big : maxCross k (d+a)+16*(d+a+1) < C.card) (pos : 1 ≤ d) :
    ∃ U, G.Clique U ∧ k ≤ U.card+(d+a)+2*(a+1+shortage k (d+a) C.card)+6 := by
  have ck : C.card ≤ k := by simpa using card_le_card (subset_univ C)
  obtain ⟨v,u,O,fresh⟩ := firstPair D (by omega)
  let I := paired f x y
  let E := insert (f v) (targets G f u)
  have e : E.card ≤ d+a+3 := by
    have := D.book.few_of_full u O.full
    unfold E
    have := card_insert_le (f v) (targets G f u)
    omega
  obtain ⟨i,hi,no,small,_⟩ := late H D F cover big e pos
  obtain ⟨iv,miss⟩ := not_or.mp (fun h => no (mem_insert.mpr h))
  have pi : i ∈ I := paired_iff.mpr (H.visits i hi).pair
  obtain ⟨w,z,Z⟩ := takeArm D (O.pivot D.book.good) pi (fresh i pi) iv (fun _ => Iff.rfl) miss
  have cost := losses (A:=I) D H F hi small Z.right Z.full Subset.rfl (fun _ _ _ => Iff.rfl)
  obtain ⟨g,R,gv,keep,same⟩ := change (O.pivot D.book.good) Z
  let E' := insert (f v) (insert i (targets G f z))
  let A' := I \ E'
  have e' : E'.card ≤ d+a+3 := by
    have := D.book.few_of_full z Z.full
    unfold E'
    have := card_insert_le (f v) (insert i (targets G f z))
    have := card_insert_le i (targets G f z)
    omega
  have cnt : k ≤ A'.card+(d+a)+a+1+shortage k (d+a) C.card+6 := by
    have bound : I ∩ E' ⊆ insert (f v) (insert i (I ∩ targets G f z)) := by
      intro t ht
      simp only [E',mem_inter,mem_insert] at ht ⊢
      tauto
    have := card_le_card bound
    have := card_insert_le (f v) (insert i (I ∩ targets G f z))
    have := card_insert_le i (I ∩ targets G f z)
    have h : A'.card+(I ∩ E').card = I.card := card_sdiff_add_card_inter I E'
    have many : k ≤ I.card+(d+a+4) := D.many_pairs
    omega
  have char (t) (m : t ∈ A') : t ≠ f v ∧ t ≠ i ∧ t ∉ targets G f z := by
    have h := (mem_sdiff.mp m).2
    simpa only [E',mem_insert,not_or] using h
  have sub : A' ⊆ I := sdiff_subset
  have eq (t) (m : t ∈ A') := same t (char t m).1 (char t m).2.1
  have arms (t) (m : t ∈ A') : ∃ r p, Arm G g (S (f v)) v z t r p := by
    exact takeArm D R (sub m) (by rw [image_congr keep];exact fresh t (sub m))
      (by rw [gv];exact (char t m).1) (eq t m) (char t m).2.2
  let : Nonempty V := ⟨v⟩
  choose! L B arm using arms
  have M : Stage G f g x y S (d+a) (S (f v)) v z A' L B :=
    ⟨D.book,R,arm,fun _ m => paired_iff.mp (sub m),eq⟩
  obtain ⟨l,hl,nl,short,W,subW,many,later⟩ := late H D F cover big e' pos
  have incl : C \ E' ⊆ A' := by
    intro t m
    exact mem_sdiff.mpr ⟨paired_iff.mpr (H.visits _ (mem_sdiff.mp m).1).pair,(mem_sdiff.mp m).2⟩
  have h := incl (mem_sdiff.mpr ⟨hl,nl⟩)
  obtain ⟨U,cl,large⟩ := M.clique (subW.trans incl) many h later
  have last := losses D H F hl short ((eq l h _).mp (arm _ h).right) (arm _ h).full sub eq
  exact ⟨U,cl,by omega⟩

end Strong
end EarlyColors.Graph.Growth
