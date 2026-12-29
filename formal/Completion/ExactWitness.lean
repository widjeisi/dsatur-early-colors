module
public import Completion.CountRule

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

/-- The complete witness set of size |Cᵢ| - 2. The computational count in
Book.budget can additionally remove any members that are not full. -/
theorem Book.witness_set (B : Book G f s S e) (roots : Roots G f s S)
    {b : ℕ} (paid : i ∉ s.image f) (lo : 3 ≤ (cls f i).card) (hi : (cls f i).card ≤ b+1) :
    ∃ U ⊆ cls f i, U.card+2 = (cls f i).card ∧
      ∀ j, Request G f s S i j →
        2*(e+2+5*b*(e+1))+e+1 < (rest f S j).card →
        ∃ z ∈ U, Supports G f S i j z := by
  classical
  obtain ⟨r,fr,lr,past⟩ := roots i paid
  have F : FirstUse G f s S i r := ⟨paid,fr,lr,past⟩
  have le : (cls f i).card ≤ b-1+2 := by omega
  obtain ⟨w,m,skip⟩ := B.skip F (mem_filter.mpr ⟨mem_univ _,lo⟩) le
  refine ⟨(others f i r).erase w,(erase_subset _ _).trans (erase_subset _ _),?_,?_⟩
  · have h : (others f i r).card + 1 = (cls f i).card :=
      card_erase_add_one (mem_cls.mpr fr)
    have := card_erase_add_one m
    omega
  intro j R early
  have c : cutoff e (b-1) = 2*(e+2+5*b*(e+1))+e+1 := by
    unfold cutoff
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
    ring
  by_contra miss
  apply skip j (by rwa [c])
  refine ⟨R,?_⟩
  intro z a
  by_contra zw
  have dif : z ≠ r := fun eq => a.2.1 (eq.symm ▸ past _ R.paid R.old)
  exact miss ⟨z,mem_erase.mpr ⟨zw,other_iff.mpr ⟨dif,a.1⟩⟩,a⟩

end EarlyColors.Graph.Growth
