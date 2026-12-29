module
public import Refined.Limit

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

namespace Rigid
variable {x y : V} {I : Finset (Fin k)} {z : Fin k → V} {M d a b : ℕ}

/-- Distinct in every k-colouring, not necessarily adjacent. -/
def Apart (G : Graph V) (k : ℕ) (x y : V) :=
  ∀ g : V → Fin k, G.Proper g → g x ≠ g y

omit [Fintype V] in
theorem Apart.rev (h : Apart G k x y) : Apart G k y x :=
  fun g good => (h g good).symm

omit [Fintype V] in
theorem lock (good : G.Proper f) (h : Apart G k v x) (off : v ∉ G.N x) :
    Locked G f {x} v := by
  have neq := h f good
  have miss : f x ∉ G.seen f {x} v := by
    intro a
    obtain ⟨z,hz,_⟩ := mem_image.mp a
    obtain ⟨az,r⟩ := mem_inter.mp hz
    exact off (G.symm _ _ ((mem_singleton.mp r) ▸ az))
  refine ⟨by simp; grind,by simp [neq],⟨f x,by simp,miss⟩,?_⟩
  intro g hg eq
  have a := eq x (mem_singleton_self _)
  simpa [a] using h g hg

omit [Fintype V] in
theorem touch (good : G.Proper f) (h : Apart G k v x) : Touch G f v (f x) := by
  by_cases n : v ∈ G.N x
  · exact ⟨x,G.symm _ _ n,rfl⟩
  exact (lock good h n).adj good (by simp)

theorem second (good : G.Proper f) (L : Locked G f s v)
    (sm : (cls f (f v)).card ≤ 2) :
    ∃ u, f u = f v ∧ u ≠ v ∧ Full G f u := by
  obtain ⟨c,old,_⟩ := L.avail
  obtain ⟨u,eq,uv,_⟩ := L.after good (i := c) (fun h => L.fresh (h ▸ old))
  refine ⟨u,eq,uv,?_⟩
  intro i ne
  obtain ⟨z,ez,nz,a⟩ := L.after good (i := i) (by rwa [←eq])
  rcases pair_cases sm rfl eq uv z ez with h|h
  · exact False.elim (nz h)
  exact h ▸ a

/-- Swap u and p. The other vertices of their colours are v and q. -/
theorem exchange (good : G.Proper f) (uv : u ≠ v) (pq : p ≠ q)
    (eu : f u = f v) (eq : f q = f p) (diff : f v ≠ f p)
    (sm : (cls f (f v)).card ≤ 2) (sn : (cls f (f p)).card ≤ 2)
    (vp : p ∉ G.N v) (uq : q ∉ G.N u) :
    ∃ g : V → Fin k, G.Proper g ∧ g v = f v ∧ g p = f v ∧
      (∀ z, g z = f v → z = v ∨ z = p) ∧
      (∀ z, f z ≠ f v → f z ≠ f p → g z = f z) := by
  let g (z : V) := if z = u then f p else if z = p then f v else f z
  have a (z) : g z = f v ↔ z = v ∨ z = p := by
    have := pair_cases sm rfl eu uv z
    unfold g
    grind
  have b (z) : g z = f p ↔ z = u ∨ z = q := by
    have := pair_cases sn rfl eq pq.symm z
    unfold g
    grind
  have rem (z) : g z = f v ∨ g z = f p ∨ g z = f z := by unfold g; grind
  refine ⟨g,?_,(a v).mpr (.inl rfl),(a p).mpr (.inr rfl),fun z => (a z).mp,?_⟩
  · intro z w h
    have := G.symm _ _ h
    have := good z w h
    have := a z
    have := a w
    have := b z
    have := b w
    have := rem z
    have := rem w
    grind
  intro z hz wz
  unfold g
  grind

theorem split_pair (good : G.Proper f) (h : Apart G k v x) (off : v ∉ G.N x)
    (sm : (cls f (f v)).card ≤ 2) (eu : f u = f v) (uv : u ≠ v) :
    u ∈ G.N x := by
  obtain ⟨a,edge,fa⟩ := touch good h.rev
  rcases pair_cases sm rfl eu uv a fa with eq|eq
  · exact False.elim (off (eq ▸ edge))
  exact eq ▸ edge

/-- Two opposite orientations require at least three edges. -/
theorem opposite (good : G.Proper f) (hx : Apart G k v x)
    (hy : Apart G k p y) (hp : Apart G k v p)
    (dis : ∀ w, w ∈ G.N x → w ∉ G.N y)
    (off : v ∉ G.N x) (op : p ∉ G.N y)
    (sm : (cls f (f v)).card ≤ 2) (sn : (cls f (f p)).card ≤ 2) :
    3 ≤ edges G f (f v) (f p) := by
  obtain ⟨u,eu,uv,fu⟩ := second good (lock good hx off) sm
  obtain ⟨q,eq,qp,fq⟩ := second good (lock good hy op) sn
  have qy := split_pair good hy op sn eq qp
  have qx : q ∉ G.N x := fun h => dis q h qy
  have diff := hp f good
  have h₁ : p ∈ G.N v ∨ q ∈ G.N u := by
    by_contra! bad
    obtain ⟨g,hg,vv,pp,_⟩ := exchange good uv qp.symm eu eq diff sm sn bad.1 bad.2
    exact hp g hg (vv.trans pp.symm)
  have h₂ : q ∈ G.N v ∨ p ∈ G.N u := by
    by_contra! bad
    obtain ⟨g,hg,vv,_,pair,_⟩ := exchange good uv qp eu eq.symm
      (by rwa [eq]) sm (by rwa [eq]) bad.1 bad.2
    obtain ⟨a,edge,h⟩ := touch hg hx.rev
    rcases pair a (h.trans vv) with e|e
    · exact off (e ▸ edge)
    exact qx (e ▸ edge)
  have ctV := one_cnt (touch good hp)
  have ctP := one_cnt (touch good hp.rev)
  have ctU := one_cnt (fu (f p) (by rw [eu]; exact diff.symm))
  have ctQ := one_cnt (fq (f v) (by rw [eq]; exact diff))
  have l := count_two (G := G) (j := f p) u v eu rfl uv
  have r := count_two (G := G) (j := f v) q p eq rfl qp
  rw [swap G f (f p) (f v)] at r
  rcases h₁ with a|a <;> rcases h₂ with b|b
  · have := two_cnt (show Twice G f v (f p) from ⟨p,a,q,b,qp.symm,rfl,eq⟩)
    omega
  · have := two_cnt (show Twice G f p (f v) from
      ⟨v,G.symm _ _ a,u,G.symm _ _ b,uv.symm,rfl,eu⟩)
    omega
  · have := two_cnt (show Twice G f q (f v) from
      ⟨u,G.symm _ _ a,v,G.symm _ _ b,uv,eu,rfl⟩)
    omega
  · have := two_cnt (show Twice G f u (f p) from ⟨q,a,p,b,qp,eq,rfl⟩)
    omega

end Rigid
end EarlyColors.Graph.Growth

