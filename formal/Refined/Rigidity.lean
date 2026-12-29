module
public import Refined.Rainbow

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

namespace Rigid
variable {x y : V} {I : Finset (Fin k)} {z : Fin k → V} {M d a b : ℕ}

/-- Vertices of R have pairwise distinct colours under every proper
k-colouring. No adjacency is required between two members. -/
def Rainbow (G : Graph V) (k : ℕ) (R : Finset V) :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Apart G k x y

/-- A graph with a large always-rainbow set through its first edge.
M = n - 2|R| + 2. -/
theorem rigid_bound {R : Finset V} (good : G.Proper f)
    (first : G.First x) (xy : y ∈ G.N x) (best : ∀ v ∈ G.N x, G.deg v ≤ G.deg y)
    (dis : Disjoint (G.N x) (G.N y))
    (rain : Rainbow G k R) (rx : x ∈ R) (ry : y ∈ R)
    (sz : Fintype.card V + 2 = 2*R.card+M) :
    4*R.card+4 ≤ (M+4)*(M+4) := by
  classical
  let A := (R.erase x).erase y
  let J := A.image f
  have elem (v) (h : v ∈ A) : v ∈ R ∧ v ≠ x ∧ v ≠ y := by
    simp only [A,mem_erase] at h
    exact ⟨h.2.2,h.2.1,h.1⟩
  have inj : Set.InjOn f A := by
    intro u hu v hv eq
    by_contra ne
    exact rain u (elem _ hu).1 v (elem _ hv).1 ne f good eq
  have diff : y ≠ x := by rintro rfl; exact G.loopless _ xy
  have count : J.card+2 = R.card := by
    have ax := card_erase_add_one rx
    have ay : A.card+1 = (R.erase x).card := card_erase_add_one (mem_erase.mpr ⟨diff,ry⟩)
    unfold J
    rw [card_image_of_injOn inj]
    omega
  let : Nonempty V := ⟨x⟩
  choose! z hz lab using fun i (h : i ∈ J) => mem_image.mp h
  have P : Panel G f x y J z := by
    refine ⟨good,xy,fun _ h => disjoint_left.mp dis h,first,best,lab,?_,?_,?_⟩
    · intro i hi
      have e := elem _ (hz i hi)
      exact rain _ e.1 x rx e.2.1
    · intro i hi
      have e := elem _ (hz i hi)
      exact rain _ e.1 y ry e.2.2
    intro i hi j hj ne
    exact rain _ (elem _ (hz i hi)).1 _ (elem _ (hz j hj)).1
      (fun h => ne ((lab i hi).symm.trans ((congrArg f h).trans (lab j hj))))
  rw [←count]
  exact P.order_bound (by omega)

/-- On an extremal graph the neighbourhoods of a possible first edge
are disjoint. The loss a counts colours not represented in R. -/
theorem near_rainbow {R : Finset V} (H : G.Hard f)
    (first : G.First x) (xy : y ∈ G.N x) (best : ∀ v ∈ G.N x, G.deg v ≤ G.deg y)
    (rain : Rainbow G k R) (rx : x ∈ R) (ry : y ∈ R)
    (sz : Fintype.card V = 2*k+e) (defect : R.card+a = k) :
    4*(k-a)+4 ≤ (e+2*a+6)*(e+2*a+6) := by
  have dis := (disjoint_starts H.proper first xy best (H.cost f H.proper)).1
  rw [show k-a = R.card by omega, show e+2*a+6 = (e+2*a+2)+4 by omega]
  exact rigid_bound H.proper first xy best dis rain rx ry (by omega)

end Rigid
end EarlyColors.Graph.Growth

namespace EarlyColors.Compact
open Finset Graph.Growth.Rigid
set_option autoImplicit false
/-- The original upper-bound construction has defect zero. -/
theorem full_example (p : Params) :
    let R := insert V.x (V.B p)
    V.x ∈ R ∧ V.y p ∈ R ∧ R.card = p.m+1 ∧ Rainbow (V.g p) (p.m+1) R := by
  have F := V.priority p
  refine ⟨mem_insert_self _ _,mem_insert_of_mem F.inB,
    by rw [card_insert_of_notMem F.notB,V.sizeB],?_⟩
  intro u hu v hv ne f good
  have h := V.blocked good
  rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
  · exact False.elim (ne rfl)
  · exact fun eq => h (mem_image.mpr ⟨v,b,eq.symm⟩)
  · exact fun eq => h (mem_image.mpr ⟨u,a,eq⟩)
  exact (good _ _ (F.cl u a v b ne)).symm

end EarlyColors.Compact

