module
public import Completion.JoinResult

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}
variable {A : Finset (Fin k)} {W L B : Fin k → V}
open CoreClique
open scoped Classical
variable {C : Finset (Fin k)} {P Q : Fin k → V} {l b c : Fin k}
  {U : Finset V} {R : V → V}

namespace Strong

omit [Fintype V] in
/-- Reset the label of the deleted vertex. Properness is needed only off v. -/
theorem change (H : Pivot G f s v f u) (E : Arm G f s v u i p q) :
    ∃ g, Pivot G g s v g q ∧ g v = f v ∧
      (∀ z ∈ s, g z = f z) ∧ ∀ t, t ≠ f v → t ≠ i → ∀ z, g z = t ↔ f z = t := by
  obtain ⟨r,W,X,_,rest⟩ := H.move E.toPair E.miss
  let g z := if z = v then f v else r z
  have gv : g v = f v := by simp [g]
  have off (z) (nz : z ≠ v) : g z = r z := by simp [g,nz]
  have keep (z) (hz : z ∈ s) : g z = f z :=
    (off z (fun a => H.lock.out (a ▸ hz))).trans (W.keep _ hz)
  have same := image_congr keep
  have L : Locked G g s v := by
    refine ⟨H.lock.out,?_,?_,?_⟩
    · rw [same,gv];exact H.lock.fresh
    · rw [same,seen_same G keep];exact H.lock.avail
    intro h ok fixed
    rw [same]
    exact H.lock.must h ok (fun z m => (fixed z m).trans (keep z m))
  refine ⟨g,⟨L,?_,fun _ _ => rfl,W.free,W.uv,?_,?_⟩,gv,keep,?_⟩
  · intro a av b ed bv
    rw [off _ av, off _ bv];exact W.valid a av b ed bv
  · rw [gv,off _ W.uv,W.label]
  · intro z nz;rw [gv,off z nz];exact W.only z nz
  intro t tv ti z
  by_cases zv : z = v
  · subst z;rw [gv]
  rw [off z zv]
  have h := rest z
  have := X.cover z zv
  have := W.only z zv
  have := H.label
  have := E.left
  have := E.right
  grind

theorem sameEdges (a : ∀ z, g z = i ↔ f z = i) (b : ∀ z, g z = j ↔ f z = j) :
    edges G g i j = edges G f i j := by
  simp only [edges,cls,cnt,a,b]

omit [Fintype V] in
theorem sameDouble (h : ∀ z, g z = i ↔ f z = i) (m : i ∈ targets G g u) :
    i ∈ targets G f u := by
  obtain ⟨_,z,mz,w,mw,dif,ez,ew⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_univ _,z,mz,w,mw,dif,(h z).mp ez,(h w).mp ew⟩

end Strong
end EarlyColors.Graph.Growth
