module
public import SplitBound.Graph

@[expose] public section
namespace EarlyColors.SplitBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V
variable {p : Par}

/- All degree comparisons use the initial graph. -/
theorem degX : (g p).deg x = p.m + 4*p.h + 2 := by
  have := p.high
  have := p.room
  change (nbr (x : V p)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [A,D,T,C,L])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,D,T,C,L])]
  simp at *
  omega

theorem degY : (g p).deg y = p.m + 2*p.h + 7 := by
  have := p.high
  have := p.room
  change (nbr (y : V p)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,Z])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,Z])]
  simp at *
  omega

theorem degA (i : Fin p.m) : (g p).deg (a i) = p.m + 1 := by
  have := p.high
  have := p.room
  change (nbr (a i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [A])]
  repeat rw [card_erase_of_mem (by simp [A])]
  simp at *
  omega

theorem degO : (g p).deg o = p.m + p.h := by
  have := p.high
  have := p.room
  change (nbr (o : V p)).card = _
  simp only [nbr]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
  simp at *
  omega

theorem degW (i : p.W) : (g p).deg (w i) = p.m + 4*p.h + 1 := by
  have := p.high
  have := p.room
  change (nbr (w i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C,Z])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C,Z])]
  repeat rw [card_erase_of_mem (by simp [W])]
  simp at *
  omega

theorem degD (i : Fin 6) : (g p).deg (d i) = p.m + 2*p.h := by
  have := p.high
  have := p.room
  change (nbr (d i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
  repeat rw [card_erase_of_mem (by simp [R,D])]
  rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
  simp at *
  omega

theorem degT (i : p.T) : (g p).deg (t i) = p.m + 2*p.h + 3 := by
  have := p.high
  have := p.room
  change (nbr (t i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
  repeat rw [card_erase_of_mem (by simp [R,T,C])]
  rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
  simp at *
  omega

theorem degC (i : p.T) : (g p).deg (c i) = p.m + 2*p.h + 2 := by
  have := p.high
  have := p.room
  change (nbr (c i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T])]
  repeat rw [card_erase_of_mem (by simp [R,T])]
  rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
  repeat rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  simp at *
  omega

theorem degR (i : Fin 6) : (g p).deg (r i) = p.m + 4*p.h + 1 := by
  have := p.high
  have := p.room
  change (nbr (r i)).card = _
  simp only [nbr]
  split_ifs <;> try simp only [union_empty]
  all_goals
    repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
    repeat rw [card_erase_of_mem (by simp [R,D])]
    rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
    rw [card_image_of_injective _ (fun _ _ h => l.inj h)]
    repeat rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [Par.sizeBoost] at *
    split_ifs at * <;> omega

theorem degZ (i : p.Z) : (g p).deg (z i) ≤ p.m + 4*p.h := by
  have := p.high
  have := p.room
  change (nbr (z i)).card ≤ _
  simp only [nbr]
  split_ifs
  all_goals
    repeat rw [card_insert_of_notMem (by simp [W,T,C])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,T,C])]
    have := p.cap_group i
    rw [card_image_of_injective _ (fun _ _ h => a.inj h)]
    rw [card_image_of_injective _ (fun _ _ h => d.inj h)]
    rw [card_image_of_injective _ (fun _ _ h => r.inj h)]
    repeat rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp at *
    omega

theorem degL (i : p.L) : (g p).deg (l i) ≤ 7 := by
  have := p.high
  have := p.room
  change (nbr (l i)).card ≤ _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp)]
  have := card_le_univ (univ.filter (fun j => i ∈ p.boost j))
  rw [card_image_of_injective _ (fun _ _ h => r.inj h)]
  simp at *
  omega

end V
end EarlyColors.SplitBound
