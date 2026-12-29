module
public import Completion.SpreadLimit

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 2000000

theorem Request.pastEdge (R : Request G f s S i j) (good : G.Proper f) :
    ∃ a ∈ S j, f a = i ∧ Touch G f a j := by
  classical
  by_contra no
  obtain ⟨v,ev,l,_⟩ := R.node
  let U := cls f i \ S j
  have C : ClosedPair G f j i (cls f j) U := by
    refine ⟨fun e => R.fresh (e.symm ▸ R.old),fun _ h => mem_cls.mp h,
      fun _ h => mem_cls.mp (mem_sdiff.mp h).1,?_⟩
    intro x y fx fy adj
    exact ⟨fun _ => mem_sdiff.mpr ⟨mem_cls.mpr fy,fun old =>
      no ⟨y,old,fy,x,G.symm _ _ adj,fx⟩⟩,fun _ => mem_cls.mpr fx⟩
  have keep (x) (m : x ∈ S j) : flipPair f j i (cls f j) U x = f x := by
    have n : x ∉ cls f j := fun a => R.fresh (mem_image.mpr ⟨x,m,mem_cls.mp a⟩)
    simp [flipPair,U,n,m]
  exact l.must _ (C.proper good) keep (by simpa [flipPair,mem_cls.mpr ev] using R.old)

theorem three_count {x a : V} (fw : f w = i) (fa : f a = i) (fx : f x = i)
    (wa : w ≠ a) (xw : x ≠ w) (xa : x ≠ a) :
    cnt G f w j + cnt G f a j + cnt G f x j ≤ edges G f i j := by
  have sub : ({x,w,a} : Finset V) ⊆ cls f i := insert_subset (mem_cls.mpr fx)
    (insert_subset (mem_cls.mpr fw) (singleton_subset_iff.mpr (mem_cls.mpr fa)))
  have h := sum_le_sum_of_subset_of_nonneg (f := fun z => cnt G f z j) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [xw,xa]),sum_insert (by simp [wa]),sum_singleton] at h
  exact (Nat.add_comm ..).le.trans h

theorem edge_direction (R : Request G f s S i j) (good : G.Proper f)
    (ev : f v = j) (eu : f u = j) (ne : u ≠ v)
    (miss : i ∉ G.seen f (S j) v) (m : Supports G f S i j w) (n : edges G f i j = 3) :
    ∃ a ∈ S j, f a = i ∧ u ∈ G.N a ∧
      ∀ x, f x = i → x ≠ w → ∀ b ∈ G.N x, f b = j → x = a ∧ b = u := by
  obtain ⟨a,h,fa,hit⟩ := R.pastEdge good
  have bad (b) (hb : b ∈ G.N a) (fb : f b = j) : b = u := by
    rcases pair_cases R.small ev eu ne b fb with rfl|e
    · exact False.elim (miss (mem_image.mpr ⟨a,mem_inter.mpr ⟨G.symm _ _ hb,h⟩,fa⟩))
    exact e
  have ua : u ∈ G.N a := by
    obtain ⟨b,hb,fb⟩ := hit
    exact (bad _ hb fb) ▸ hb
  have wa : w ≠ a := fun e => m.2.1 (e.symm ▸ h)
  refine ⟨a,h,fa,ua,?_⟩
  intro x fx xw b hb fb
  by_cases xa : x = a
  · subst x;exact ⟨rfl,bad _ hb fb⟩
  have := three_count (G:=G) (j:=j) m.1 fa fx wa xw xa
  have := two_cnt m.2.2.2
  have := one_cnt hit
  have := one_cnt (show Touch G f x j from ⟨b,hb,fb⟩)
  omega

theorem redirect (R : Request G f s S i j) (good : G.Proper f)
    (ev : f v = j) (eu : f u = j) (ne : u ≠ v) (l : Locked G f (S j) v)
    (miss : i ∉ G.seen f (S j) v) (m : Supports G f S i j w) (n : edges G f i j = 3)
    (ti : t ≠ i) (tj : t ≠ j) (fp : f p = t)
    (only : ∀ x ∈ G.N w, f x = t → x = p) : p ∈ S j ∨ p ∈ G.N u := by
  classical
  by_contra! bad
  obtain ⟨off,no⟩ := bad
  obtain ⟨_,_,_,_,unique⟩ := edge_direction R good ev eu ne miss m n
  have fixed (c) (fc : f c = i) (cw : c ≠ w) (e : c ∈ G.N v) : False :=
    ne (unique c fc cw v (G.symm _ _ e) ev).2.symm
  have ij : i ≠ j := fun e => R.fresh (e ▸ R.old)
  have fw := m.1
  let g (x : V) := if x = v then i else if x = w then t else if x = p then j else f x
  have casesG (x) : (g x = i ∧ (x = v ∨ f x = i ∧ x ≠ w)) ∨
      (g x = j ∧ (x = p ∨ x = u)) ∨ (g x = t ∧ (x = w ∨ f x = t ∧ x ≠ p)) ∨
      (g x = f x ∧ f x ≠ i ∧ f x ≠ j ∧ f x ≠ t) := by
    have := pair_cases R.small ev eu ne x
    unfold g
    grind
  have valid : G.Proper g := by
    intro x y h
    have rev := G.symm _ _ h
    have := good x y h
    have nx : x ≠ y := by rintro rfl;exact G.loopless _ h
    have := casesG x
    have := casesG y
    have fx := fixed x
    have fy := fixed y
    have ox := only x
    have oy := only y
    grind
  have keep (x) (h : x ∈ S j) : g x = f x := by
    have nv : x ≠ v := fun ex => l.out (ex ▸ h)
    have nw : x ≠ w := fun ex => m.2.1 (ex ▸ h)
    have np : x ≠ p := fun ex => off (ex ▸ h)
    simp [g,nv,nw,np]
  exact l.must g valid keep (by simpa [g] using R.old)
end EarlyColors.Graph.Growth
