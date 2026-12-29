module
public import Completion.CoreSwitch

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

omit [Fintype V] [DecidableEq V] in
theorem tailSet (S : Fin k → Finset V) (A : Finset (Fin k)) (n : ℕ) (big : n < A.card) :
    ∃ L W : Finset (Fin k), L ⊆ A ∧ W ⊆ A ∧ A.card = L.card+n ∧ W.card = n ∧
      ∀ i ∈ L, ∀ j ∈ W, (S i).card ≤ (S j).card := by
  induction n generalizing A with
  | zero => exact ⟨A,∅,Subset.rfl,empty_subset _,rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := exists_max_image A (fun i => (S i).card) (card_pos.mp (by omega))
    have hr := card_erase_of_mem hb
    obtain ⟨L,W,l,w,eq,c,order⟩ := ih (A.erase b) (by omega)
    have off : b ∉ W := fun m => notMem_erase _ _ (w m)
    refine ⟨L,insert b W,l.trans (erase_subset _ _),insert_subset hb
      (w.trans (erase_subset _ _)),by omega,by rw [card_insert_of_notMem off,c],?_⟩
    intro i m j a
    rcases mem_insert.mp a with rfl|z
    · exact h i (mem_erase.mp (l m)).2
    exact order i m j z

def shortage (k n c : ℕ) := (n^2+32*(n+1)+2*maxCross k n-c)/n

theorem late (H : TopPairs G f x y S C P Q) (D : Study G f x y S d a)
    (F : Family G f x y S (d+a) a T J) (cover : Covered G f S P C T J)
    (big : maxCross k (d+a)+16*(d+a+1) < C.card) (cost : A.card ≤ d+a+3)
    (pos : 1 ≤ d) :
    ∃ b ∈ C, b ∉ A ∧ (outsideBudget G f T (Q b)).card ≤ shortage k (d+a) C.card ∧
      ∃ W ⊆ C \ A, 8*(d+a+1)+3 < W.card ∧ ∀ m ∈ W, (S b).card ≤ (S m).card := by
  let R := notCrowded G C P Q (d+a)
  have sub : R ⊆ C := filter_subset _ _
  have cnt : C.card ≤ R.card+maxCross k (d+a) := H.cross_count D
  have cr := le_card_sdiff A R
  obtain ⟨L,W,subL,subW,n,w,ord⟩ := tailSet S (R \ A) (8*(d+a+1)+4) (by omega)
  obtain ⟨b,hb,last⟩ := exists_max_image L (fun i => (S i).card) (card_pos.mp (by omega))
  obtain ⟨m,no⟩ := mem_sdiff.mp (subL hb)
  refine ⟨b,sub m,no,?_,W,fun i hi => mem_sdiff.mpr
    ⟨sub (mem_sdiff.mp (subW hi)).1,(mem_sdiff.mp (subW hi)).2⟩,by omega,ord b hb⟩
  have inc : L.erase b ⊆ earlierJobs C S b := by
    intro i hi
    obtain ⟨ne,h⟩ := mem_erase.mp hi
    have c := sub (mem_sdiff.mp (subL h)).1
    exact mem_filter.mpr ⟨c,H.uniquely D c (sub m) ne (last _ h)⟩
  have size := card_le_card inc
  rw [card_erase_of_mem hb] at size
  have bound := H.before_bound F D cover m
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d+a)).mpr
  rw [show (d+a+1)^2 = (d+a)^2+2*(d+a)+1 by ring,Nat.mul_add _ (d+a) 1,Nat.mul_one] at bound
  omega

end Strong
end EarlyColors.Graph.Growth
