module
public import Refined.Test

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}


def others (f : V → Fin k) (i : Fin k) (r : V) := (cls f i).erase r

theorem other_iff : w ∈ others f i r ↔ w ≠ r ∧ f w = i := by
  simp [others,mem_cls]

structure FirstUse (G : Graph V) (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V)
    (i : Fin k) (r : V) : Prop where
  opened : i ∉ s.image f
  fr : f r = i
  lock : Locked G f (S i) r
  past : ∀ j, j ∉ s.image f → i ∈ (S j).image f → r ∈ S j

/-- A common reference set, shared by the requests for one colour. -/
structure Tests (G : Graph V) (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V)
    (i : Fin k) (r : V) (J : V → Fin k) (D : Finset (Fin k)) : Prop where
  root : FirstUse G f s S i r
  ask : ∀ w ∈ others f i r, PrivateFor G f s S i w (J w)
  exception : ∀ w ∈ others f i r, J w ∈ D
  test : ∀ t, t ∉ D → (cls f t).card ≤ 2 ∧
    (∀ w ∈ others f i r, ¬ Twice G f w t) ∧
    (∀ w ∈ others f i r, t ∉ (S (J w)).image f →
      ∃ p, f p = t ∧ p ∈ G.N w ∧ ∃ a ∈ S (J w), f a = i ∧ a ∈ G.N p)

variable {J : V → Fin k} {D : Finset (Fin k)}
namespace Book
variable (B : Book G f s S e)
include B

theorem shared (F : FirstUse G f s S i r)
    (ask : ∀ w ∈ others f i r, PrivateFor G f s S i w (J w)) :
    ∃ D, D.card ≤ e+2+(others f i r).card*(5*(e+1)) ∧ Tests G f s S i r J D := by
  classical
  let W := others f i r
  choose! M bound exc test using fun w (h : w ∈ W) => B.test_set (ask w h)
  let bad (w : V) := M w ∪ targets G f w
  let D := large f ∪ W.biUnion bad
  have size (w) (hw : w ∈ W) : (bad w).card ≤ 5*(e+1) := by
    have h := B.few_of_full w ((ask w hw).self B.good).2.2.1
    have a := bound w hw
    unfold bad
    exact (card_union_le _ _).trans (by omega)
  have sz : (W.biUnion bad).card ≤ W.card*(5*(e+1)) := by
    apply card_biUnion_le.trans
    simpa using sum_le_card_nsmul W _ _ size
  have sub (w) (hw : w ∈ W) : bad w ⊆ D :=
    fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨w,hw,h⟩)
  refine ⟨D,(card_union_le _ _).trans (Nat.add_le_add B.large_count sz),
    F,ask,fun w hw => sub w hw (mem_union_left _ (exc w hw)),?_⟩
  intro t off
  have sm : (cls f t).card ≤ 2 := le_of_not_gt (fun h =>
    off (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have few (w) (hw : w ∈ W) : ¬ Twice G f w t := fun a =>
    off (sub w hw (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩)))
  refine ⟨sm,few,?_⟩
  intro w hw nt
  have R := ask w hw
  exact test w hw t (fun h => off (sub w hw (mem_union_left _ h))) nt sm
    (fun x fx ox => few x (other_iff.mpr ⟨fun eq => ox (eq.symm ▸ F.past _ R.paid R.old),fx⟩))

theorem root_hits (T : Tests G f s S i r J D) (live : (others f i r).Nonempty) :
    ∀ t, t ∉ D → t ≠ f r → Touch G f r t := by
  classical
  intro t off diff
  have ne : t ≠ i := by rwa [←T.root.fr]
  have front := T.root.opened
  by_cases hi : t ∈ (S i).image f
  · exact T.root.lock.adj B.good hi
  obtain ⟨nt,vis⟩ := B.later_paid front hi ne
  obtain ⟨w,hw,min⟩ := exists_min_image _ (fun x => (S (J x)).card) live
  have R := T.ask w hw
  have only (x) (hx : x ∈ S (J w)) (fx : f x = i) : x = r := by
    by_contra n
    have m : x ∈ others f i r := other_iff.mpr ⟨n,fx⟩
    have a := T.ask x m
    exact (a.self B.good).2.1 (B.earlier R.paid a.paid (min x m) hx)
  have good := T.test t off
  by_cases cond : t ∈ (S (J w)).image f
  · have sub : S t ⊆ S (J w) := by
      have d : t ≠ J w := fun eq => off (eq.symm ▸ T.exception _ hw)
      rcases B.tr.ordered t nt (J w) R.paid d with a|a
      · exact a.1
      obtain ⟨_,v,fv,L⟩ := B.tr.node t nt
      exact False.elim (L.fresh (fv.symm ▸ image_subset_image a.1 cond))
    obtain ⟨_,v,fv,L⟩ := B.tr.node t nt
    by_cases seen : i ∈ G.seen f (S t) v
    · obtain ⟨a,ha,fa⟩ := mem_image.mp seen
      obtain ⟨edge,ax⟩ := mem_inter.mp ha
      exact ⟨v,only a (sub ax) fa ▸ G.symm _ _ edge,fv⟩
    obtain ⟨x,fx,ox,_,tw⟩ := L.witness B.good vis seen
    have m : x ∈ others f i r := other_iff.mpr ⟨fun eq => ox (eq.symm ▸ T.root.past t nt vis),fx⟩
    exact False.elim (good.2.1 x m (fv ▸ tw))
  obtain ⟨p,ep,_,a,ha,fa,hp⟩ := good.2.2 w hw cond
  exact ⟨p,only a ha fa ▸ G.symm _ _ hp,ep⟩

/-- Each other neighbour of an endpoint leads backwards to an earlier
request. Taking the earliest one forces the root to see this endpoint. -/
theorem all_hit (T : Tests G f s S i r J D) (off : t ∉ D)
    (late : ∀ w ∈ others f i r, t ∉ (S (J w)).image f)
    (fp : f p = t) (edge : Touch G f p i) : p ∈ G.N r := by
  classical
  by_contra bad
  let A := (others f i r).filter fun x => p ∈ G.N x
  have toA (x) (fx : f x = i) (h : x ∈ G.N p) : x ∈ A := by
    have rev := G.symm _ _ h
    exact mem_filter.mpr ⟨other_iff.mpr ⟨fun n => bad (n ▸ rev),fx⟩,rev⟩
  obtain ⟨x,hx,fx⟩ := edge
  obtain ⟨w,hw,min⟩ := exists_min_image A (fun y => (S (J y)).card) ⟨x,toA x fx hx⟩
  obtain ⟨m,hp⟩ := mem_filter.mp hw
  obtain ⟨_,sparse,test⟩ := T.test t off
  obtain ⟨q,eq,hit,a,ha,fa,aq⟩ := test w m (late w m)
  have same : p = q := by
    by_contra ne
    exact sparse w m ⟨p,hp,q,hit,ne,fp,eq⟩
  have am := toA a fa (same.symm ▸ aq)
  have R := T.ask a (mem_filter.mp am).1
  exact (R.self B.good).2.1 (B.earlier (T.ask w m).paid R.paid (min a am) ha)

end Book
end EarlyColors.Graph.Growth

