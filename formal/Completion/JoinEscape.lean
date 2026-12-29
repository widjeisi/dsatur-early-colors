module
public import Completion.HighResult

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

def Escape (G : Graph V) (f : V → Fin k) (w : V) (A : Finset (Fin k)) :=
  f w ∈ A ∧ ∃ g : V → Fin k, G.Proper g ∧
    (∀ z, f z ∉ A → g z = f z) ∧ (∀ z, f z ∈ A → g z ∈ A) ∧
    (∀ z, g z = f w → z = w)

theorem Escape.conflict {Z : Finset (Fin k)}
    (chi : ∀ c, ∀ p : V → Fin c, G.Proper p → k ≤ c)
    (left : Escape G f w A) (right : Escape G f v Z) (dis : Disjoint A Z) :
    v ∈ G.N w := by
  by_contra no
  obtain ⟨m,g,ok,stay,keep,only⟩ := left
  obtain ⟨n,h,ok',stay',keep',only'⟩ := right
  have sep := disjoint_left.mp dis
  have ne : f v ≠ f w := fun e => sep m (e ▸ n)
  let p := fun z => if f z ∈ A then g z else h z
  have l (z) (j : f z ∈ A) : p z ∈ A := by simpa [p,j] using keep z j
  have r (z) (j : f z ∉ A) : p z ∉ A := by
    simp only [p,ite_eq_right j]
    by_cases u : f z ∈ Z
    · exact fun e => sep e (keep' z u)
    rwa [stay' _ u]
  have good : G.Proper p := by
    intro a b adj eq
    by_cases x : f a ∈ A <;> by_cases y : f b ∈ A
    · exact ok a b adj (by simpa [p,x,y] using eq)
    · exact r b y (eq.symm ▸ l a x)
    · exact r a x (eq ▸ l b y)
    exact ok' a b adj (by simpa [p,x,y] using eq)
  have a (z) (c : p z = f w) : z = w := by
    by_cases i : f z ∈ A
    · exact only _ (by simpa [p,i] using c)
    exact (r z i (c.symm ▸ m)).elim
  have b (z) (c : p z = f v) : z = v := by
    by_cases i : f z ∈ A
    · exact (sep (l z i) (c.symm ▸ n)).elim
    exact only' _ (by simpa [p,i] using c)
  let t := fun z => if p z = f w then f v else p z
  have valid : G.Proper t := by
    intro u z e
    have := good u z e
    have rev : w ∉ G.N v := fun h => no (G.symm _ _ h)
    have := a u
    have := a z
    have := b u
    have := b z
    unfold t
    grind
  obtain ⟨z,c⟩ := all_used chi valid (f w)
  unfold t at c
  split at c <;> contradiction

omit [Fintype V] in
theorem shift_to_pair (good : G.Proper f) (fr : f r = f w)
    (wn : f w ≠ j) (wt : f w ≠ t)
    (only : ∀ v, f v = f w → v ≠ w → Touch G f v j → v = r)
    (none : ¬ Touch G f r t) :
    Escape G f w {f w,j,t} := by
  let g := fun v => if f v ≠ f w ∨ v = w then f v else if v = r then t else j
  refine ⟨by simp,g,?_,?_,?_,?_⟩
  · intro z b e
    have := good z b e
    have rev := G.symm _ _ e
    have vz (a : f z = f w) (h : z ≠ w) (d : f b = j) := only z a h ⟨b,e,d⟩
    have vb (a : f b = f w) (h : b ≠ w) (d : f z = j) := only b a h ⟨z,rev,d⟩
    have none' : ∀ p ∈ G.N r, f p ≠ t := fun p n a => none ⟨p,n,a⟩
    unfold g
    grind
  · intro v h; simp at h; simp [g,h.1]
  · intro v h;unfold g; simp only [mem_insert,mem_singleton] at *; grind
  intro v h; unfold g at h; grind
end EarlyColors.Graph.Growth
