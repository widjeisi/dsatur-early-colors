module
public import Completion.PairLimit

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}


namespace Book
variable (B : Book G f s S e)
include B

theorem withinBudget (roots : Roots G f s S) (L : ℕ) (i : Fin k) :
    ∃ U : Finset V,
      U.card + 2 ≤ (cls f i).card + (if i ∈ s.image f then 1 else 0) +
        (if i ∈ huge f L then 1 else 0) ∧
      (i ∈ large f → Covers G f s S i (cutoff e L) U) ∧
      (∀ x ∈ U, Full G f x ∧ f x = i) := by
  classical
  by_cases hi : i ∈ large f
  · let W := (pool G f s S).filter (fun w => f w = i)
    have full (x) (hx : x ∈ W) : Full G f x :=
      (mem_filter.mp (mem_filter.mp hx).1).2.2.1
    have member (j) (R : Request G f s S i j) (x) (p : Supports G f S i j x) :
        x ∈ W := by
      obtain ⟨fx,out,fl,_⟩ := p
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rwa [fx],fl,
        j,R.paid,by rw [fx]; exact R.old,out⟩,fx⟩
    have basic : Covers G f s S i (cutoff e L) W := by
      refine ⟨full,?_⟩
      intro j R _
      obtain ⟨w,p⟩ := R.some B.good
      exact ⟨w,member j R w p,p.2.2.2⟩
    have bd : W.card + 1 ≤ (cls f i).card := B.omit_one i hi
    by_cases fi : i ∈ s.image f
    · exact ⟨W,by simp only [fi,ite_true]; omega,fun _ => basic,fun x m => ⟨full x m,(mem_filter.mp m).2⟩⟩
    by_cases hugeI : i ∈ huge f L
    · exact ⟨W,by simp only [hugeI,ite_true]; omega,fun _ => basic,fun x m => ⟨full x m,(mem_filter.mp m).2⟩⟩
    obtain ⟨r,fr,lr,past⟩ := roots i fi
    have F : FirstUse G f s S i r := ⟨fi,fr,lr,past⟩
    have le : (cls f i).card ≤ L+2 := le_of_not_gt
      (fun h => hugeI (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨w,m,omitW⟩ := B.skip F hi le
    let U := ((others f i r).erase w).filter (Full G f)
    have sz : U.card + 2 ≤ (cls f i).card := by
      have a : U.card ≤ ((others f i r).erase w).card := card_filter_le _ _
      have b : (others f i r).card + 1 = (cls f i).card :=
        card_erase_add_one (mem_cls.mpr fr)
      have c := card_erase_add_one m
      omega
    have done (x) (hx : x ∈ U) : Full G f x := (mem_filter.mp hx).2
    refine ⟨U,by omega,fun _ => ⟨done,?_⟩,fun x m => ⟨done x m,(other_iff.mp (mem_erase.mp (mem_filter.mp m).1).2).2⟩⟩
    intro j R len
    by_contra miss
    refine omitW j len ⟨R,?_⟩
    intro a ha
    by_contra aw
    have h : a ≠ r := fun eq => ha.2.1 (eq.symm ▸ past _ R.paid R.old)
    exact miss ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨aw,other_iff.mpr ⟨h,ha.1⟩⟩,ha.2.2.1⟩,ha.2.2.2⟩
  refine ⟨∅,?_,fun h => False.elim (hi h),by simp⟩
  rw [card_empty]
  split
  · rename_i h
    obtain ⟨x,_,eq⟩ := mem_image.mp h
    have pos : 0 < (cls f i).card := card_pos.mpr ⟨x,mem_cls.mpr eq⟩
    omega
  rename_i n
  have := B.paid_two n
  omega

end Book
end EarlyColors.Graph.Growth

