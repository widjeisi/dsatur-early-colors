module
public import Completion.PairGraph
public import SplitBound
@[expose] public section
namespace EarlyColors.Paired
open Finset SplitBound
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace V
variable {p : Par} {e : Bool}

/- All degree comparisons use the initial graph. -/
theorem degX : (g p e).deg x = p.m + 4*p.h + 3 := by
  have := p.high
  have := p.room
  change (nbr e (x : V p)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [A,D,T,C,L])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,D,T,C,L])]
  simp at *
  omega


theorem degLeaf : (g p e).deg leaf = 1 := card_singleton _
theorem degY : (g p e).deg y = p.m + 2*p.h + 7 + (if e then 1 else 0) := by
  have := p.high
  have := p.room
  change (nbr e (y : V p)).card = _
  cases e <;> simp [nbr]
  all_goals
    repeat rw [card_insert_of_notMem (by simp [W,R,Z])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,Z])]
    simp
    omega

theorem degA (i : Fin p.m) : (g p e).deg (a i) = p.m + 1 + (if i = a0 p then p.h-6+(if e then 1 else 0) else 0) := by
  have := p.high
  have := p.room
  change (nbr e (a i)).card = _
  by_cases h : i = a0 p <;> cases e <;> simp [nbr,h]
  all_goals
    repeat rw [card_insert_of_notMem (by simp [A,T])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,T])]
    repeat rw [card_erase_of_mem (by simp [A])]
    simp
    omega

theorem degO : (g p e).deg o = p.m + p.h := by
  have := p.high
  have := p.room
  change (nbr e (o : V p)).card = _
  simp only [nbr]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
  simp at *
  omega

theorem degW (i : p.W) : (g p e).deg (w i) = p.m + 4*p.h + 1 := by
  have := p.high
  have := p.room
  change (nbr e (w i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C,Z])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C,Z])]
  repeat rw [card_erase_of_mem (by simp [W])]
  simp at *
  omega

theorem degD (i : Fin 6) : (g p e).deg (d i) = p.m + 2*p.h - (if i.val < 2 then 1 else 0) := by
  have := p.high
  have := p.room
  change (nbr e (d i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
  repeat rw [card_erase_of_mem (by simp [R,D])]
  rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
  simp [ex_size]
  split_ifs <;> omega

theorem degT (i : p.T) : (g p e).deg (t i) = p.m + 2*p.h + 4 := by
  have := p.high
  have := p.room
  change (nbr e (t i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
  repeat rw [card_erase_of_mem (by simp [R,T,C])]
  rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
  simp at *
  omega

theorem degC (i : p.T) : (g p e).deg (c i) = p.m + 2*p.h + 2 := by
  have := p.high
  have := p.room
  change (nbr e (c i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T])]
  repeat rw [card_erase_of_mem (by simp [R,T])]
  rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
  repeat rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  simp at *
  omega

theorem degR (i : Fin 6) : (g p e).deg (r i) = p.m + 4*p.h + 1 + (if i = 0 then 1 else 0) := by
  have := p.high
  have := p.room
  change (nbr e (r i)).card = _
  simp only [nbr]
  split_ifs <;> try simp only [union_empty]
  all_goals
    repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
    repeat rw [card_erase_of_mem (by simp [R,D])]
    rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
    rw [card_image_of_injective _ (fun _ _ h => l.inj h)]
    repeat rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [boost_size,ex_size] at *
    split_ifs at * <;> simp_all only [Fin.ext_iff] <;> omega

theorem degZeq (i : p.Z) : (g p e).deg (z i) = p.m + 1 + (p.group i).card := by
  have := p.high
  have := p.room
  change (nbr e (z i)).card = _
  simp only [nbr]
  split_ifs
  all_goals
    repeat rw [card_insert_of_notMem (by simp [W,T,C])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,T,C])]
    have le := card_le_univ (skip p i)
    rw [card_image_of_injective _ (fun _ _ h => a.inj h)]
    rw [card_image_of_injective _ (fun _ _ h => d.inj h)]
    rw [card_image_of_injective _ (fun _ _ h => r.inj h)]
    repeat rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp at *
    omega

theorem degZ (i : p.Z) : (g p e).deg (z i) ≤ p.m + 4*p.h := by
  rw [degZeq]
  have := p.cap_group i
  have := p.high
  omega

theorem degL (i : p.L) : (g p e).deg (l i) ≤ 7 := by
  have := p.high
  have := p.room
  change (nbr e (l i)).card ≤ _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp)]
  have := card_le_univ (univ.filter (fun j => i ∈ boost p j))
  rw [card_image_of_injective _ (fun _ _ h => r.inj h)]
  simp at *
  omega

end V
end EarlyColors.Paired
