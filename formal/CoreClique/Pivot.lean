module
public import Refined.Pairs

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

namespace CoreClique
variable {a b c d : V} {l : Fin k}

/-- A colouring of the graph with the opening vertex v deleted. Label f v
is currently used only by u. The earlier moves remain fixed. -/
structure Pivot (G : Graph V) (f : V → Fin k) (s : Finset V)
    (v : V) (g : V → Fin k) (u : V) : Prop where
  lock : Locked G f s v
  valid : ∀ x, x ≠ v → ∀ y ∈ G.N x, y ≠ v → g y ≠ g x
  keep : ∀ x ∈ s, g x = f x
  free : u ∉ s
  uv : u ≠ v
  label : g u = f v
  only : ∀ z, z ≠ v → g z = f v → z = u

/-- Two vertices of an unused colour, away from the deleted vertex. -/
structure Pair (f : V → Fin k) (s : Finset V) (v : V)
    (g : V → Fin k) (i : Fin k) (a b : V) : Prop where
  fresh : i ∉ s.image f
  diff : i ≠ f v
  left : g a = i
  right : g b = i
  av : a ≠ v
  bv : b ≠ v
  ab : a ≠ b
  cover : ∀ z, z ≠ v → g z = i → z = a ∨ z = b

omit [Fintype V] [DecidableEq V] in
theorem Pair.flip (P : Pair f s v g i a b) : Pair f s v g i b a :=
  ⟨P.fresh,P.diff,P.right,P.left,P.bv,P.av,P.ab.symm,
   fun z nz hz => (P.cover z nz hz).symm⟩

omit [Fintype V] in
theorem Pivot.full (H : Pivot G f s v g u) (j : Fin k) (ne : j ≠ f v) :
    ∃ z ∈ G.N u, z ≠ v ∧ g z = j := by
  by_contra no
  let q z := if z = v then f v else if z = u then j else g z
  have keep (z) (hz : z ∈ s) : q z = f z := by
    have := H.keep z hz
    have := H.free
    have := H.lock.out
    unfold q
    grind
  have good : G.Proper q := by
    intro x y ed
    have rev := G.symm _ _ ed
    have dif : x ≠ y := by rintro rfl; exact G.loopless _ ed
    have h' (nx : x ≠ v) (ny : y ≠ v) := H.valid x nx y ed ny
    have := H.only x
    have := H.only y
    have n (z) (e : z ∈ G.N u) (zv : z ≠ v) : g z ≠ j := fun t => no ⟨z,e,zv,t⟩
    have := n x
    have := n y
    unfold q
    grind
  have L : Locked G q s v := by
    have same : s.image q = s.image f := image_congr keep
    refine ⟨H.lock.out,?_,?_,?_⟩
    · simpa [q,same] using H.lock.fresh
    · rw [same,seen_same G keep]
      exact H.lock.avail
    intro r hr eq
    rw [same]
    exact H.lock.must r hr (fun z hz => (eq z hz).trans (keep z hz))
  obtain ⟨l,hl,_⟩ := L.avail
  obtain ⟨z,hz,nz,_⟩ := L.after good (i := l) (fun e => L.fresh (e ▸ hl))
  have := H.only z nz
  unfold q at hz
  grind

omit [Fintype V] in
theorem Pivot.hits (H : Pivot G f s v g u) (P : Pair f s v g i a b) :
    a ∈ G.N u ∨ b ∈ G.N u := by
  obtain ⟨z,ed,nz,eq⟩ := H.full i P.diff
  rcases P.cover z nz eq with rfl|rfl
  · exact .inl ed
  exact .inr ed

omit [Fintype V] in
/-- Replace the exposed vertex u by b, moving a into a pair with u. -/
theorem Pivot.move (H : Pivot G f s v g u) (P : Pair f s v g i a b)
    (off : a ∉ G.N u) :
    ∃ r : V → Fin k, Pivot G f s v r b ∧ Pair f s v r i a u ∧
       (∀ j c d, j ≠ i → Pair f s v g j c d → Pair f s v r j c d) ∧
       ∀ z, r z = i ∨ r z = f v ∨ r z = g z := by
  let r z := if z = u then i else if z = b then f v else g z
  have := H.label
  have := P.diff
  have := P.left
  have := P.right
  have := P.ab
  have := H.uv
  have ub : u ≠ b := by grind
  have sb : b ∉ s := fun t => P.fresh (mem_image.mpr ⟨b,t,(H.keep b t).symm.trans P.right⟩)
  have only (z) (nz : z ≠ v) : r z = f v → z = b := by
    have := H.only z nz
    unfold r
    grind
  have pair (z) (nz : z ≠ v) : r z = i → z = a ∨ z = u := by
    have := P.cover z nz
    unfold r
    grind
  refine ⟨r,⟨H.lock,?_,?_,sb,P.bv,by simp [r,ub.symm],only⟩,
    ⟨P.fresh,P.diff,?_,by simp [r],P.av,H.uv,?_,pair⟩,?_,?_⟩
  · intro x nx y ed ny
    have := G.symm _ _ ed
    have := H.valid x nx y ed ny
    have ne : x ≠ y := by rintro rfl; exact G.loopless _ ed
    have := only x nx
    have := only y ny
    have := pair x nx
    have := pair y ny
    have h (z) : r z = i ∨ r z = f v ∨ r z = g z := by unfold r; grind
    have := h x
    have := h y
    grind
  · intro z hz
    have := H.free
    have := H.keep z hz
    unfold r
    grind
  · unfold r; grind
  · grind
  · intro j c d ne C
    have := C.diff
    have := C.left
    have := C.right
    refine ⟨C.fresh,C.diff,?_,?_,C.av,C.bv,C.ab,?_⟩
    · unfold r; grind
    · unfold r; grind
    intro z nz eq
    apply C.cover z nz
    unfold r at eq
    grind
  intro z; unfold r; grind

omit [Fintype V] in
theorem Pivot.secondFull (H : Pivot G f s v f u) (P : Pair f s v f i a b)
    (ua : a ∉ G.N u) : Full G f b := by
  intro j ne
  by_cases z : j = f v
  · exact ⟨u,G.symm _ _ ((H.hits P).resolve_left ua),H.label.trans z.symm⟩
  have ji : j ≠ i := by rwa [←P.right]
  by_contra h
  have off : ∀ x ∈ G.N b, f x ≠ j := fun x e z => h ⟨x,e,z⟩
  -- Apply the change with the explicit map to track even old colours.
  have he : ∃ r : V → Fin k, Pivot G f s v r b ∧
       ∀ x, r x = j → f x = j := by
    obtain ⟨r',R',_,_,eq⟩ := H.move P ua
    exact ⟨r',R',fun x m => by have := eq x; grind⟩
  obtain ⟨r',R',hj⟩ := he
  obtain ⟨x,hx,_,eq⟩ := R'.full j z
  exact off x hx (hj x eq)

end CoreClique
end EarlyColors.Graph.Growth
