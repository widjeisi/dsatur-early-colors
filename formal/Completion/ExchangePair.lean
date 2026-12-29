module
public import Completion.GreedyTrace

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {Q D : Finset V}

structure ClosedPair (G : Graph V) (f : V → Fin k) (t i : Fin k) (Q D : Finset V) : Prop where
  diff : t ≠ i
  left : ∀ x ∈ Q, f x = t
  right : ∀ x ∈ D, f x = i
  closed : ∀ x y, f x = t → f y = i → y ∈ G.N x → (x ∈ Q ↔ y ∈ D)

def flipPair (f : V → Fin k) (t i : Fin k) (Q D : Finset V) (z : V) :=
  if z ∈ Q then i else if z ∈ D then t else f z

namespace ClosedPair
variable (C : ClosedPair G f t i Q D)
include C
omit [Fintype V] in
theorem proper (hf : G.Proper f) : G.Proper (flipPair f t i Q D) := by
  intro x y edge
  have := C.diff
  have := hf x y edge
  have := C.left x
  have := C.left y
  have := C.right x
  have := C.right y
  have a := fun ex ey => C.closed x y ex ey edge
  have b := fun ey ex => C.closed y x ey ex (G.symm _ _ edge)
  unfold flipPair
  grind

theorem outside (A : Greedy G f s S) (hf : G.Proper f) (ht : t ∉ s.image f)
    (hi : i ∈ (S t).image f) (hj : j ∉ s.image f)
    (tr : Trace G f s S) (form : Q = cls f t ∨ ∀ u ∈ Q, ∀ v ∈ Q, u = v)
    (clear : ∀ x ∈ D, x ∉ S j) : ∀ x ∈ Q, x ∉ S j := by
  intro x hx xs
  rcases form with rfl|single
  · have old : t ∈ (S j).image f := mem_image.mpr ⟨x,xs,C.left _ hx⟩
    obtain ⟨_,r,er,l⟩ := tr.node t ht
    have fresh : t ∉ (S t).image f := by simpa only [er] using l.fresh
    have tj : t ≠ j := fun m => fresh (m.symm ▸ old)
    have sub : S t ⊆ S j := by
      rcases tr.ordered t ht j hj tj with h|h
      · exact h.1
      exact False.elim (fresh (image_subset_image h.1 old))
    have keep (z) (hz : z ∈ S t) : flipPair f t i (cls f t) D z = f z := by
      have u : z ∉ cls f t := fun m => fresh (mem_image.mpr ⟨z,hz,mem_cls.mp m⟩)
      have d : z ∉ D := fun m => clear z m (sub hz)
      simp [flipPair,u,d]
    exact l.must _ (C.proper hf) keep (by simpa [flipPair,mem_cls.mpr er] using hi)
  apply A _ ht _ hi x (C.left _ hx) (S j) (.inr ⟨j,hj,rfl⟩) xs
      (flipPair f t i Q D) (C.proper hf)
  · intro z hz ne
    have u : z ∉ Q := fun m => ne (single z m x hx)
    have d : z ∉ D := fun m => clear z m hz
    simp [flipPair,u,d]
  simp [flipPair,hx]

theorem transport_full (R : Request G f s S i j) (good : G.Proper f) (tj : t ≠ j)
    (od : ∀ x ∈ D, x ∉ S j) (oq : ∀ x ∈ Q, x ∉ S j) :
    (∃ w, Supports G f S i j w ∧ w ∉ D) ∨ (∃ w ∈ Q, Full G f w ∧ Twice G f w j) := by
  let g := flipPair f t i Q D
  have keep (x) (hx : x ∈ S j) : g x = f x := by
    have d : x ∉ D := fun m => od _ m hx
    have a : x ∉ Q := fun m => oq _ m hx
    simp [g,flipPair,d,a]
  have ij : i ≠ j := fun e => R.fresh (e ▸ R.old)
  have dj (x) : g x = j ↔ f x = j := by
    have := C.left x
    have := C.right x
    unfold g flipPair
    grind
  obtain ⟨v,ev,L,miss⟩ := R.node
  have same := image_congr keep
  have gv : g v = j := (dj v).mpr ev
  have ng : i ∉ G.seen g (S j) v := by rwa [G.seen_same keep]
  have old : i ∈ (S j).image g := by rw [same]; exact R.old
  have lock : Locked G g (S j) v := by
    refine ⟨L.out,by rw [gv,same]; exact R.fresh,⟨i,old,ng⟩,?_⟩
    intro h hh kk
    rw [same]
    exact L.must h hh (fun x hx => (kk x hx).trans (keep x hx))
  obtain ⟨w,ew,out,fl,tw⟩ := lock.witness (C.proper good) old ng
  rw [gv] at tw
  have two : Twice G f w j := by
    obtain ⟨a,ha,b,hb,n,ga,gb⟩ := tw
    exact ⟨a,ha,b,hb,n,(dj a).mp ga,(dj b).mp gb⟩
  by_cases q : w ∈ Q
  · refine .inr ⟨w,q,?_,two⟩
    intro c ne
    let z := if c = i then t else c
    have diff := C.diff
    have wt := C.left w q
    have nz : z ≠ g w := by rw [ew];unfold z;grind
    obtain ⟨b,hb,eb⟩ := fl z nz
    have no : f b ≠ f w := good w b hb
    have := C.left b
    have := C.right b
    refine ⟨b,hb,?_⟩
    unfold g flipPair z at eb
    grind
  have wd : w ∉ D := fun m => C.diff (by simpa [g,flipPair,q,m] using ew)
  have fw : f w = i := by simpa [g,flipPair,q,wd] using ew
  refine .inl ⟨w,⟨fw,out,?_,two⟩,wd⟩
  intro c ne
  obtain ⟨a,ha,ea⟩ := fl c (by rwa [ew,←fw])
  have d : a ∉ D := fun m => good w a ha ((C.right _ m).trans fw.symm)
  have aq : a ∉ Q := fun m => ne (by rw [fw]; simpa [g,flipPair,m] using ea.symm)
  exact ⟨a,ha,by simpa [g,flipPair,aq,d] using ea⟩

theorem transport (R : Request G f s S i j) (good : G.Proper f) (tj : t ≠ j)
    (od : ∀ x ∈ D, x ∉ S j) (oq : ∀ x ∈ Q, x ∉ S j) :
    (∃ w, Supports G f S i j w ∧ w ∉ D) ∨ (∃ w ∈ Q, Twice G f w j) := by
  rcases C.transport_full R good tj od oq with h|⟨v,hv,_,tw⟩
  · exact .inl h
  exact .inr ⟨v,hv,tw⟩
end ClosedPair
end EarlyColors.Graph.Growth
