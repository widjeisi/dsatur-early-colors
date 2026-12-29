module
public import Completion.ClipLimit

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

open CoreClique

theorem Locked.past_pair (L : Locked G f s v) (good : G.Proper f)
    (old : i ∈ s.image f) (free : i ∉ G.seen f s v)
    (other : ∀ z, f z = f v → z = v ∨ z = p) :
    ∃ r ∈ s, f r = i ∧ r ∈ G.N p := by
  classical
  by_contra no
  let Z := cls f i \ s
  have C : ClosedPair G f (f v) i (cls f (f v)) Z := by
    refine ⟨fun e => L.fresh (e.symm ▸ old),fun _ h => mem_cls.mp h,
      fun _ h => mem_cls.mp (mem_sdiff.mp h).1,?_⟩
    intro x y fx fy adj
    refine ⟨fun _ => mem_sdiff.mpr ⟨mem_cls.mpr fy,fun ys => ?_⟩,fun _ => mem_cls.mpr fx⟩
    rcases other x fx with rfl|h
    · exact free (mem_image.mpr ⟨y,mem_inter.mpr ⟨adj,ys⟩,fy⟩)
    exact no ⟨y,ys,fy,h ▸ adj⟩
  have keep (x) (m : x ∈ s) : flipPair f (f v) i (cls f (f v)) Z x = f x := by
    have n : x ∉ cls f (f v) := fun a => L.fresh (mem_image.mpr ⟨x,m,mem_cls.mp a⟩)
    simp [flipPair,Z,n,m]
  exact L.must _ (C.proper good) keep (by simpa [flipPair,mem_cls.mpr rfl] using old)

structure Opening (G : Graph V) (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V)
    (j : Fin k) (v u : V) : Prop where
  pair : j ∉ s.image f ∧ (cls f j).card = 2
  first : f v = j
  lock : Locked G f (S j) v
  last : f u = j
  diff : u ≠ v
  full : Full G f u

namespace Opening
variable (O : Opening G f s S j v u)
include O

theorem pivot (good : G.Proper f) : Pivot G f (S (f v)) v f u := by
  have eq := O.last.trans O.first.symm
  have L := O.lock
  rw [←O.first] at L
  refine ⟨L,fun x _ y ey _ => good x y ey,fun _ _ => rfl,
    fun h => L.fresh (mem_image.mpr ⟨u,h,eq⟩),O.diff,eq,?_⟩
  intro z nz hz
  exact (pair_cases O.pair.2.le O.first O.last O.diff z (hz.trans O.first)).resolve_left nz

theorem later (good : G.Proper f) (fr : t ∉ (S j).image f) (ne : t ≠ j)
    (cleft : f q = t) (cright : f p = t) (diff : p ≠ q) (small : (cls f t).card ≤ 2)
    (off : q ∉ G.N u) : Arm G f (S (f v)) v u t q p := by
  have neq : t ≠ f v := fun z => ne (z.trans O.first)
  have a : Pair f (S (f v)) v f t q p :=
    ⟨by rwa [O.first],neq,cleft,cright,fun h => neq (cleft.symm.trans (congrArg f h)),
      fun h => neq (cright.symm.trans (congrArg f h)),diff.symm,
      fun z _ ez => pair_cases small cleft cright diff z ez⟩
  exact ⟨a,off,((O.pivot good).hits a).resolve_left off,(O.pivot good).secondFull a off⟩

theorem twice (good : G.Proper f) (fr : t ∉ (S j).image f) (ne : t ≠ j)
    (cleft : f q = t) (cright : f p = t) (diff : p ≠ q) (small : (cls f t).card ≤ 2)
    (off : q ∉ G.N u) (miss : p ∉ G.N v)
    (R : PrivateFor G f s S (f w) w j) (free : f w ∉ G.seen f (S j) v)
    (thin : edges G f (f w) j = 3) : Twice G f p (f w) := by
  have a := R.self good
  have ti : t ≠ f w := fun h => fr (h.symm ▸ R.old)
  have pw : p ∈ G.N w := by
    by_contra no
    have only (z) (h : z ∈ G.N w) (fz : f z = t) : z = q :=
      (pair_cases small cleft cright diff z fz).resolve_right (fun e => no (e ▸ h))
    rcases redirect R.toRequest good O.first O.last O.diff O.lock free a thin ti ne cleft only with m|m
    · exact fr (mem_image.mpr ⟨q,m,cleft⟩)
    exact off m
  have pv : f v ≠ f p := by rwa [O.first,cright,ne_comm]
  obtain ⟨g,ok,gv,gp,all,keep⟩ := Rigid.exchange good O.diff diff
    (O.last.trans O.first.symm) (cleft.trans cright.symm) pv
    (by rw [O.first];exact O.pair.2.le) (by rwa [cright]) miss off
  have fix (z) (m : z ∈ S j) : g z = f z := keep z
    (fun e => O.lock.fresh (mem_image.mpr ⟨z,m,e⟩))
    (fun e => fr (mem_image.mpr ⟨z,m,e.trans cright⟩))
  have old : f w ∈ (S j).image g := by rw [image_congr fix];exact R.old
  have avail : f w ∉ G.seen g (S j) v := by rw [G.seen_same fix];exact free
  have lock : Locked G g (S j) v := by
    refine ⟨O.lock.out,by rw [gv,image_congr fix];exact O.lock.fresh,⟨f w,old,avail⟩,?_⟩
    intro c z h
    rw [image_congr fix]
    exact O.lock.must c z (fun p m => (h p m).trans (fix p m))
  obtain ⟨z,m,l,n⟩ := lock.past_pair ok old avail (fun z h => all z (h.trans gv))
  exact ⟨z,n,w,G.symm _ _ pw,fun e => a.2.1 (e ▸ m),(fix _ m).symm.trans l,rfl⟩
end Opening
end EarlyColors.Graph.Growth
