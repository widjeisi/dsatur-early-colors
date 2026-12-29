module
public import Completion.SyncFirst

@[expose] public section
namespace EarlyColors.Graph.Sync
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G H : Graph V} {k : ℕ}
  {f : V → Fin k} {s : Finset V} {v u a y : V} {ρ : V → ℕ} {d : Bool}

namespace Added
variable (E : Added G H a y)
include E

theorem shift (hy : y ∈ s) (out : v ∉ insert a s) :
    H.seen f (insert a s) v =
      if a ∈ G.N v then insert (f a) (G.seen f s v) else G.seen f s v := by
  obtain ⟨va,off⟩ := not_or.mp (mt mem_insert.mpr out)
  unfold seen
  rw [E.unchanged va (fun e => off (e.symm ▸ hy))]
  split
  · rename_i adj
    rw [show G.N v ∩ insert a s = insert a (G.N v ∩ s) from by
      ext x; by_cases e : x = a <;> simp [e,adj],image_insert]
  rename_i na
  congr 1
  ext x
  by_cases e : x = a <;> simp [e,na]

theorem decrease (hy : y ∈ s) (ha : a ∉ s) (out : v ∉ insert a s) (adj : a ∈ G.N v) :
    H.key d (insert a s) v + (if d then 1 else 0) = G.key d s v := by
  obtain ⟨va,off⟩ := not_or.mp (mt mem_insert.mpr out)
  cases d
  · simp [key,deg,E.unchanged va (fun e => off (e.symm ▸ hy))]
  simp only [residual,ite_true,E.unchanged va (fun e => off (e.symm ▸ hy))]
  have eq : G.N v \ insert a s = (G.N v \ s).erase a := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  rw [eq,card_erase_add_one (mem_sdiff.mpr ⟨adj,ha⟩)]

theorem follow (hy : y ∈ s) (ha : a ∉ s) (w : G.Win d ρ f s v)
    (adj : a ∈ G.N v) (miss : f a ∉ G.seen f s v) :
    H.Win d ρ f (insert a s) v := by
  have o : v ∉ insert a s := by
    have ne : v ≠ a := fun e => G.loopless v (e.symm ▸ adj)
    simp [w.out,ne]
  have gain : H.sat f (insert a s) v = G.sat f s v + 1 := by
    rw [sat,E.shift hy o,ite_eq_left adj,card_insert_of_notMem miss,sat]
  have bd (x : V) (off : x ∉ insert a s) :
      H.sat f (insert a s) x ≤ G.sat f s x + 1 := by
    rw [sat,E.shift hy off,sat]
    split
    · exact card_insert_le _ _
    omega
  have contender (x : V) (off : x ∉ insert a s)
      (eq : H.sat f (insert a s) x = H.sat f (insert a s) v) :
      G.sat f s x = G.sat f s v ∧ a ∈ G.N x := by
    have up := w.sat x (fun h => off (mem_insert_of_mem h))
    have lo := bd x off
    refine ⟨by omega,?_⟩
    by_contra na
    have flat : H.sat f (insert a s) x = G.sat f s x := by rw [sat,E.shift hy off,ite_eq_right na,sat]
    omega
  have vkey := E.decrease (d := d) hy ha o adj
  constructor
  · exact o
  · intro x off
    have := w.sat x (fun h => off (mem_insert_of_mem h))
    have := bd x off
    omega
  · intro x off eq
    obtain ⟨t,m⟩ := contender x off eq
    have := E.decrease (d := d) hy ha off m
    have := w.key x (fun h => off (mem_insert_of_mem h)) t
    omega
  intro x off eq z
  obtain ⟨t,m⟩ := contender x off eq
  have := E.decrease (d := d) hy ha off m
  exact w.rank x (fun h => off (mem_insert_of_mem h)) t (by omega)

end Added

inductive Plan (G : Graph V) (d : Bool) (ρ : V → ℕ) (f : V → Fin k) (a : V) :
    Finset V → List V → Prop where
 | full {s : Finset V} : (s.image f).card = k → Plan G d ρ f a s []
 | move {s : Finset V} {v : V} {l : List V} : G.Win d ρ f s v → a ∈ G.N v → f a ∉ G.seen f s v →
    (f v ∉ s.image f → s.image f ⊆ insert (f a) (G.seen f s v)) →
    Plan G d ρ f a (insert v s) l → Plan G d ρ f a s (v :: l)

inductive Free (H : Graph V) (d : Bool) (ρ : V → ℕ) (f : V → Fin k) :
    Finset V → List V → Prop where
 | full {s : Finset V} : (s.image f).card = k → Free H d ρ f s []
 | move {s : Finset V} {v : V} {l : List V} : H.Win d ρ f s v → H.price f s v = 0 →
    Free H d ρ f (insert v s) l → Free H d ρ f s (v :: l)

theorem synchronized {l : List V} (E : Added G H a y) (p : Plan G d ρ f a s l)
    (hy : y ∈ s) (ha : a ∉ s) (old : f a ∈ s.image f) :
    Free H d ρ f (insert a s) l := by
  induction p with
  | full all => exact .full (by rwa [image_insert,insert_eq_of_mem old])
  | @move t x l w adj miss see _ ih =>
    have next := E.follow hy ha w adj miss
    refine .move next ?_ ?_
    · by_cases z : f x ∈ t.image f
      · exact price_used (by rwa [image_insert,insert_eq_of_mem old])
      apply price_all
      rw [E.shift hy next.out,ite_eq_left adj,image_insert,insert_eq_of_mem old]
      exact see z
    have ax : a ≠ x := fun e => G.loopless x (e ▸ adj)
    rw [insert_comm]
    exact ih (mem_insert_of_mem hy) (by simp [ha,ax])
      (image_subset_image (subset_insert x t) old)

variable [Fintype V]
theorem Free.finish {l : List V} (r : Free H d ρ f s l) : H.Trace d ρ f s 0 := by
  induction r with
  | @full t b =>
    obtain ⟨m,q⟩ := H.via d ρ f t
    have := q.bound
    rwa [show m = 0 by omega] at q
  | move w z _ ih =>
    have := Trace.step w ih
    rwa [z] at this

inductive Before (G : Graph V) (d : Bool) (ρ : V → ℕ) (f : V → Fin k) : Finset V → Prop where
 | start : Before G d ρ f ∅
 | step {s : Finset V} {v : V} : Before G d ρ f s → G.Win d ρ f s v → G.price f s v = 0 →
    Before G d ρ f (insert v s)

theorem Before.finish (b : Before G d ρ f s) (r : G.Trace d ρ f s 0) : G.Trace d ρ f ∅ 0 := by
  induction b with
  | start => exact r
  | step _ w z ih =>
    have t := Trace.step w r
    rw [z] at t
    exact ih t

theorem sufficient {l : List V} (E : Added G H a y) (p : Plan G d ρ f a s l)
    (hy : y ∈ s) (ha : a ∉ s) (old : f a ∈ s.image f) (b : Before H d ρ f (insert a s)) :
    H.Trace d ρ f ∅ 0 :=
  b.finish (synchronized E p hy ha old).finish
end EarlyColors.Graph.Sync
