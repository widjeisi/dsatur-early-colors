module
public import Completion.DelayGraph
@[expose] public section
namespace EarlyColors.Delay
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace V
variable {p : Par} {e : Bool}
theorem degX : (g p e).deg x = 2*p.m+p.r+13+(if e then 1 else 0) := by
  change (nbr e (x : V p)).card = _
  cases e <;> simp [nbr]
  all_goals
    repeat rw [card_insert_of_notMem (by simp [A,Y,L])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,Y,L])]
    simp
    omega
theorem degT : (g p e).deg t = 2*p.m+p.r+5+(if e then 1 else 0) := by
  change (nbr e (t : V p)).card = _
  cases e <;> simp [nbr]
  all_goals
    repeat rw [card_insert_of_notMem (by simp [A,U,J])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,U,J])]
    simp
    omega
theorem degQ : (g p e).deg q = p.m+2 := by
  change (nbr e (q : V p)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [A])]
  simp
theorem degZ : (g p e).deg z = 2*p.m+2 := by
  change (nbr e (z : V p)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [A,U])]
  rw [card_union_of_disjoint (by simp [disjoint_left,A,U]),sizeA,sizeU]
  omega
theorem degA (i : Fin p.m) : (g p e).deg (a i) = p.m+3 := by
  change (nbr e (a i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [A])]
  rw [card_erase_of_mem (by simp [A]),sizeA]
  have := p.low
  omega
theorem degU (i : Fin p.m) : (g p e).deg (u i) = p.m+p.r+4 := by
  change (nbr e (u i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [U,Y,O])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,U,Y,O])]
  rw [card_erase_of_mem (by simp [U]),sizeU,sizeY,sizeO]
  have := p.low
  omega
theorem degY (i : Fin p.r) : (g p e).deg (y i) = p.m+1+p.h := by
  change (nbr e (y i)).card = _
  simp only [nbr]
  rw [card_insert_of_notMem (by simp [U,W]),card_union_of_disjoint (by simp [disjoint_left,U,W]),sizeU,sizeW]
  omega
theorem degO (i : Fin 3) : (g p e).deg (o i) = p.m := sizeU _
theorem degL (i : Fin (p.m+12)) : (g p e).deg (l i) = 1 := card_singleton _
theorem degW (i : Fin p.h) : (g p e).deg (w i) = p.r := sizeY _
theorem degLeaf (i : Fin (p.r+4)) : (g p e).deg (leaf i) = 1 := card_singleton _

theorem first (p : Par) (e : Bool) (v : V p) (n : v ≠ x) : (g p e).deg v < (g p e).deg x := by
  have := p.low
  have := p.pos
  rw [degX]
  cases v <;> first | contradiction | simp only [degZ,degT,degQ,degA,degU,degO,degL,degLeaf,degW,degY,Par.h] 
  all_goals split_ifs <;> omega

theorem startEarly (small : p.small) (v : V p) (h : v ∈ (g p true).N x) (ne : v ≠ t) :
    (g p true).deg v < (g p true).deg t := by
  have := p.low
  change v ∈ nbr true x at h
  rw [degT]
  cases v <;> simp [nbr,A,Y,L] at h ne <;> simp [degA,degQ,degY,degL,Par.h,small] <;> omega

end V
end EarlyColors.Delay
