module
public import Completion.March
@[expose] public section
namespace EarlyColors.Compact.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p : Params}

def indexL (p : Params) : Fin p.h := ⟨0,by unfold Params.h;have := p.sq;omega⟩
abbrev a₀ (p : Params) : V p := a p.first
abbrev l₀ (p : Params) : V p := l (indexL p)
abbrev z₀ (p : Params) : V p := z (p.box p.first)

def extra (p : Params) (e : Bool) (v : V p) : Finset (V p) :=
  if v = a₀ p then (if e then {l₀ p,y p} else {l₀ p})
  else if v = l₀ p ∨ (e = true ∧ v = y p) then {a₀ p} else ∅
def aug (p : Params) (e : Bool) : Graph (V p) where
  N v := (g p).N v ∪ extra p e v
  loopless v := by
    have := (g p).loopless v
    cases v <;> cases e <;> simp [extra,a₀,l₀,y] at * <;> (try split_ifs) <;> simp_all
  symm v u h := by
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ ((g p).symm _ _ h)
    apply mem_union_right
    cases e <;> simp [extra] at h ⊢ <;> split_ifs at * <;> simp_all [a₀,l₀,y]

theorem more {e : Bool} (v u : V p) :
    u ∈ (aug p e).N v ↔ u ∈ (g p).N v ∨
    (v = a₀ p ∧ (u = l₀ p ∨ e = true ∧ u = y p)) ∨
    (u = a₀ p ∧ (v = l₀ p ∨ e = true ∧ v = y p)) := by
  change u ∈ (g p).N v ∪ extra p e v ↔ _
  rw [mem_union]
  apply or_congr_right
  cases e <;> simp [extra] <;> split_ifs <;> grind [y]

theorem moreDeg (e : Bool) (v : V p) : (aug p e).deg v = (g p).deg v + (extra p e v).card := by
  change ((g p).N v ∪ extra p e v).card = ((g p).N v).card + _
  apply card_union_of_disjoint
  rw [disjoint_left]
  intro u h hu
  change u ∈ nbr v at h
  by_cases hv : v = a₀ p
  · subst v
    cases e <;> simp [extra] at hu
    · subst u; simp [l₀,nbr,A] at h
    rcases hu with rfl|rfl <;> simp [l₀,y,nbr,A] at h
  by_cases m : v = l₀ p ∨ (e = true ∧ v = y p)
  · simp [extra,hv,m] at hu
    subst u
    rcases m with rfl|⟨_,rfl⟩ <;> simp [a₀,y,nbr,R,B,Z] at h
  simp [extra,hv,m] at hu

theorem degrees (p : Params) (e : Bool) :
    (aug p e).deg x = p.m+p.q+2 ∧
    (aug p e).deg (y p) = p.m+p.s+(if e then 1 else 0) ∧
    (∀ v ∈ R p, (aug p e).deg v = p.m+p.q+1) ∧
    (∀ i, (aug p e).deg (a i) = p.m+1+(if i = p.first then (if e then 2 else 1) else 0)) ∧
    (∀ i, (aug p e).deg (l i) ≤ p.m+1) ∧
    (∀ i, (aug p e).deg (t i) = 1) ∧
    (∀ i, (aug p e).deg (z i) ≤ p.m+p.q) := by
  refine ⟨by rw [moreDeg,degX];simp [extra,a₀,l₀,y],?_,?_,?_,?_,?_,?_⟩
  · rw [moreDeg,degY];cases e <;> simp [extra,a₀,l₀,y]
  · intro v h
    obtain ⟨ne,hv⟩ := mem_erase.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have n : j ≠ p.first := fun z => ne (by rw [z];rfl)
    rw [moreDeg,degR _ n];simp [extra,a₀,l₀,ne]
  · intro i
    rw [moreDeg,degA]
    cases e <;> by_cases b : i = p.first <;> simp [extra,a₀,l₀,y,b]
  · intro i
    rw [moreDeg,degL];simp [extra,a₀,l₀,y];split <;> simp
  · intro i
    rw [moreDeg,degT];simp [extra,a₀,l₀,y]
  intro i
  rw [moreDeg];simp [extra,a₀,l₀,y];exact degZ i

theorem old {e : Bool} {k : ℕ} {f : V p → Fin k} (h : (aug p e).Proper f) :
    (g p).Proper f := fun u v ed => h u v (mem_union_left _ ed)

theorem agree (f : V p → Fin (p.m+1)) :
    (aug p false).Proper f ↔ (aug p true).Proper f := by
  constructor
  · intro h
    have hf := old h
    have eq : f (l₀ p) = f (y p) := by
      have inj : Set.InjOn f (insert x (B p) : Finset (V p)) := by
        intro u hu v hv e
        rcases mem_insert.mp hu with rfl|a' <;> rcases mem_insert.mp hv with rfl|b'
        · rfl
        · exact False.elim (blocked hf (mem_image.mpr ⟨_,b',e.symm⟩))
        · exact False.elim (blocked hf (mem_image.mpr ⟨_,a',e⟩))
        exact (g p).clique_inj hf (cliqueB p) a' b' e
      have all : (insert x (B p)).image f = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by
          rw [card_image_of_injOn inj,card_insert_of_notMem (by simp [B]),sizeB,card_fin])
      obtain ⟨v,hv,eq⟩ := mem_image.mp (show f (l₀ p) ∈ (insert x (B p)).image f by rw [all];simp)
      by_cases n : v = y p
      · subst v;exact eq.symm
      exact False.elim (hf _ _ (by
        change v ∈ nbr (l₀ p)
        rw [l₀,nbr];rcases mem_insert.mp hv with rfl|a'
        · simp
        exact mem_insert_of_mem (mem_erase.mpr ⟨n,a'⟩)) eq)
    have ne : f (y p) ≠ f (a₀ p) :=
      eq ▸ h (a₀ p) (l₀ p) (by rw [more];simp)
    intro u v ed
    rw [more] at ed
    rcases ed with ed|⟨rfl,w⟩|⟨rfl,w⟩
    · exact hf u v ed
    · rcases w with rfl|⟨_,rfl⟩
      · exact h _ _ (by rw [more];simp)
      exact ne
    rcases w with rfl|⟨_,rfl⟩
    · exact h _ _ (by rw [more];simp)
    exact ne.symm
  intro h u v ed
  exact h u v (by rw [more] at ed ⊢;grind)
end EarlyColors.Compact.V
