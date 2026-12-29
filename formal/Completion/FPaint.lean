module
public import Completion.FPairColors
public import Completion.FPairDegrees
@[expose] public section
namespace EarlyColors.Flex.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {p : Par} {e : Bool}

abbrev mark (p : Par) : V p := a (a0 p)
abbrev special (p : Par) : V p := z (z0 p)
abbrev S (p : Par) := W p ∪ R p

def paint (j : p.T) : V p → Fin (p.m+1)
  | x | z _ | o => 0
  | a i => ⟨if i.val < p.h-2 then p.m-(p.h-2)+i.val+1 else i.val-(p.h-2)+1,by
      have := p.room; split <;> omega⟩
  | w i => ⟨i.val + 1,by have := i.isLt; change _ < p.m-(p.h-2) at this; omega⟩
  | r i | d i => ⟨p.m-(p.h-2)+i.val+1,by have := p.room; have := p.high; omega⟩
  | t i | c i => ⟨p.m-(p.h-2)+6+i.val+1,by have := p.room; have := i.isLt; change _ < p.h-8 at this; omega⟩
  | y | l _ | leaf => ⟨p.m-(p.h-2)+6+j.val+1,by have := p.room; have := j.isLt; change _ < p.h-8 at this; omega⟩

theorem proper (j : p.T) : (g p e).Proper (paint j) := by
  intro u v ed eq
  have := p.room
  have := p.high
  have color := congrArg Fin.val eq
  clear eq
  change v ∈ nbr e u at ed
  cases u <;> cases v <;>
    simp [nbr,A,W,R,D,T,C,Z,L] at ed <;>
    (try split_ifs at ed) <;> (try simp at ed) <;>
    simp [paint] at color <;> (try split_ifs at color) <;>
    (try omega)
  all_goals try exact ed (Fin.ext color)
  all_goals have hz : (a0 p).val = 0 := rfl; omega

theorem mark_color (j : p.T) : paint j (mark p) = paint j (r 0) := by
  have := p.high
  apply Fin.ext
  simp [paint,a0]
  omega

theorem one (u v : V p) : v ∈ (g p true).N u ↔ v ∈ (g p false).N u ∨
    (u = mark p ∧ v = y) ∨ (u = y ∧ v = mark p) := by
  change v ∈ nbr true u ↔ v ∈ nbr false u ∨ _
  cases u <;> simp [nbr,mark] <;> (try split_ifs) <;> (try simp_all) <;> grind

theorem y_copy {f : V p → Fin (p.m+1)} (hf : (g p e).Proper f) :
    ∃ i : p.T, f (t i) = f y := by
  have all : (allB p).image f = univ :=
    eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_image_of_injOn (onB hf),all_card,card_fin])
  obtain ⟨v,hv,eq⟩ := mem_image.mp (show f y ∈ (allB p).image f by rw [all];simp)
  rcases mem_insert.mp hv with rfl|a
  · exact False.elim (hf y x (by change x ∈ nbr e (y : V p);simp [nbr]) eq)
  rcases mem_union.mp a with a|a
  · exact False.elim (hf y _ (by change _ ∈ nbr e (y : V p);simp only [nbr]; exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ a))) eq)
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  exact ⟨_,eq⟩

theorem same_palette (f : V p → Fin (p.m+1)) :
    (g p false).Proper f ↔ (g p true).Proper f := by
  constructor
  · intro hf
    obtain ⟨i,eq⟩ := y_copy hf
    have ne : f y ≠ f (mark p) := by
      rw [←eq];exact hf _ _ (by change t i ∈ nbr false (a (a0 p));simp [nbr,T])
    intro u v ed
    rcases (one u v).mp ed with ed|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hf u v ed
    · exact ne
    exact ne.symm
  exact fun hf u v ed => hf _ _ ((one u v).mpr (.inl ed))

end EarlyColors.Flex.V
