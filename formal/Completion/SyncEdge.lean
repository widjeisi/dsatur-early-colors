module
public import Completion.Blocks

@[expose] public section
namespace EarlyColors.Graph.Sync
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G H : Graph V} {k : ℕ}
  {f : V → Fin k} {s : Finset V} {v u a y : V} {ρ : V → ℕ} {d : Bool}

structure Added (G H : Graph V) (a y : V) : Prop where
  ne : a ≠ y
  off : a ∉ G.N y
  edge : ∀ u v, v ∈ H.N u ↔ v ∈ G.N u ∨ (u = a ∧ v = y) ∨ (u = y ∧ v = a)

def Last (ρ : V → ℕ) (a y : V) : Prop :=
  ∀ w, w ≠ a → w ≠ y → ρ a < ρ w ∧ ρ y < ρ w

omit [DecidableEq V] in
theorem Last.flip (p : Last ρ a y) : Last ρ y a :=
  fun w wy wa => (p w wa wy).symm

namespace Added
variable (E : Added G H a y)
include E

theorem flip : Added G H y a where
  ne := E.ne.symm
  off := fun h => E.off (G.symm _ _ h)
  edge u v := by rw [E.edge]; tauto

theorem unchanged (va : v ≠ a) (vy : v ≠ y) : H.N v = G.N v := by
  ext x
  simp [E.edge,va,vy]

theorem endpoint : H.N y = insert a (G.N y) := by
  ext x
  simp [E.edge,E.ne.symm,or_comm]

theorem key_same (va : v ≠ a) (vy : v ≠ y) :
    H.key d s v = G.key d s v := by simp [key,deg,E.unchanged va vy]

theorem key_add (o : a ∉ s) : H.key d s y = G.key d s y + 1 := by
  have i : H.N y ∩ s = G.N y ∩ s := by
    rw [E.endpoint]
    ext w
    by_cases e : w = a
    · simp [e,o]
    simp [e]
  have b : (G.N y ∩ s).card ≤ (G.N y).card := card_le_card inter_subset_left
  simp only [key,i]
  simp only [deg,E.endpoint,card_insert_of_notMem E.off]
  split <;> omega

theorem key_bounds : G.key d s v ≤ H.key d s v ∧ H.key d s v ≤ G.key d s v + 1 := by
  have bound {a y : V} (A : Added G H a y) :
      G.key d s y ≤ H.key d s y ∧ H.key d s y ≤ G.key d s y + 1 := by
    cases d
    · simp [key,deg,A.endpoint,A.off]
    by_cases h : a ∈ s
    · have p : H.N y \ s = G.N y \ s := by
        rw [A.endpoint]
        ext x
        by_cases e : x = a
        · simp [e,h]
        simp [e]
      simp [residual,p]
    simp [A.key_add h]
  by_cases va : v = a
  · subst v; exact bound E.flip
  by_cases vy : v = y
  · subst v; exact bound E
  simp [E.key_same va vy]

theorem mono (v : V) : G.seen f s v ⊆ H.seen f s v := by
  apply image_subset_image
  intro w hw
  exact mem_inter.mpr ⟨(E.edge _ _).mpr (.inl (mem_inter.mp hw).1),(mem_inter.mp hw).2⟩

theorem compare_end (last : Last ρ a y) (w : H.Win d ρ f s y)
    (off : u ∉ s) (tie : H.sat f s u = H.sat f s y) : G.key d s u ≤ G.key d s y := by
  have hu := E.key_bounds (v := u) (s := s) (d := d)
  have hy := E.key_bounds (v := y) (s := s) (d := d)
  have le := w.key u off tie
  by_cases uy : u = y
  · exact le_of_eq (congrArg _ uy)
  by_cases ua : u = a
  · subst u
    rw [E.flip.key_add w.out] at le
    omega
  have ne : H.key d s u ≠ H.key d s y :=
    fun e => (last u ua uy).2.not_ge (w.rank u off tie e)
  omega

theorem replay (last : Last ρ a y) (w : H.Win d ρ f s v)
    (eq : H.seen f s v = G.seen f s v) : G.Win d (fun _ => 0) f s v := by
  have ev : H.sat f s v = G.sat f s v := congrArg card eq
  have sub (x : V) : G.sat f s x ≤ H.sat f s x := card_le_card (E.mono x)
  refine ⟨w.out,fun x off => (sub x).trans ((w.sat _ off).trans_eq ev),?_,by simp⟩
  intro u off tie
  have t := sub u
  have r := w.sat u off
  have z : H.sat f s u = H.sat f s v := by omega
  by_cases va : v = a
  · subst v; exact E.flip.compare_end last.flip w off z
  by_cases vy : v = y
  · subst v; exact E.compare_end last w off z
  exact E.key_bounds.1.trans ((w.key u off z).trans_eq (E.key_same va vy))

theorem change_at (ne : H.seen f s y ≠ G.seen f s y) :
    a ∈ s ∧ f a ∉ G.seen f s y ∧ H.seen f s y = insert (f a) (G.seen f s y) := by
  have h : a ∈ s := by
    by_contra h
    apply ne
    unfold seen
    rw [E.endpoint]
    congr 1
    ext w
    by_cases e : w = a
    · simp [e,h]
    simp [e]
  have i : H.N y ∩ s = insert a (G.N y ∩ s) := by
    rw [E.endpoint]
    ext w
    by_cases e : w = a
    · simp [e,h]
    simp [e]
  have r : H.seen f s y = insert (f a) (G.seen f s y) := by rw [seen,i,image_insert,seen]
  exact ⟨h,fun p => ne (r.trans (insert_eq_of_mem p)),r⟩
end Added
end EarlyColors.Graph.Sync
