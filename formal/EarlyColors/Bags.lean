module
public import EarlyColors.Extension
@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {n k : ℕ}
    {bag : Fin n → Finset V} {r : Fin n}

/-- A finite rooted tree in ancestor order, with a topmost occurrence
    for each vertex and the running intersection property. -/
structure Rooting (bag : Fin n → Finset V) (r : Fin n) where
  above : Fin n → Fin n → Prop
  depth : Fin n → ℕ
  top : V → Fin n
  refl : ∀ i, above i i
  root : ∀ i, above r i
  zero : depth r = 0
  trans : ∀ {i j l}, above i j → above j l → above i l
  byDepth : ∀ {i j l}, above i l → above j l → depth i ≤ depth j → above i j
  strict : ∀ {i j}, above i j → i ≠ j → depth i < depth j
  mem : ∀ v, v ∈ bag (top v)
  first : ∀ {v i}, v ∈ bag i → above (top v) i
  interval : ∀ {v i j}, v ∈ bag j → above (top v) i → above i j → v ∈ bag i

/-- Bags of size at most k, hence width at most k-1. Each rooting
    is allowed to choose the orientation of the bag tree. -/
def Bags (G : Graph V) (k : ℕ) : Prop :=
  ∃ n, ∃ bag : Fin n → Finset V, (∀ i, (bag i).card ≤ k) ∧
    (∀ u v, v ∈ G.N u → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
    ∀ r, Nonempty (Rooting bag r)

def Linked (G : Graph V) (U : Finset V) (a : V) : Prop :=
  a ∈ U ∧ ∀ P : V → Prop, P a →
    (∀ u ∈ U, ∀ v ∈ U, v ∈ G.N u → P u → P v) → ∀ u ∈ U, P u

namespace Rooting
variable (T : Rooting bag r)
def level (v : V) := T.depth (T.top v)

omit [DecidableEq V] in
theorem zero_level {v : V} (h : v ∈ bag r) : T.level v = 0 := by
  have e := T.first h
  by_cases eq : T.top v = r
  · rw [level,eq,T.zero]
  · have lt := T.strict e eq
    rw [T.zero] at lt
    omega

variable {U : Finset V} {a v : V}
    (edge : ∀ u w, w ∈ G.N u → ∃ i, u ∈ bag i ∧ w ∈ bag i)
include edge

theorem lower_neighbor {u w : V} (adj : w ∈ G.N u) (le : T.level w ≤ T.level u) :
    w ∈ bag (T.top u) := by
  obtain ⟨i,ui,wi⟩ := edge u w adj
  exact T.interval wi (T.byDepth (T.first wi) (T.first ui) le) (T.first ui)

/-- A connected seed meeting the root also meets the top bag of each of
    its neighbors. Otherwise the top bag would separate the seed. -/
theorem touches (ha : a ∈ bag r) (conn : G.Linked U a)
    {w z : V} (zw : z ∈ G.N w) (zu : z ∈ U) :
    ∃ y ∈ U, y ∈ bag (T.top w) := by
  by_contra none
  let i := T.top w
  let below (u : V) := ∃ j, u ∈ bag j ∧ T.above i j
  have deep (u) (hu : u ∈ U) (hb : below u) : T.above i (T.top u) := by
    obtain ⟨j,uj,ij⟩ := hb
    by_cases le : T.depth i ≤ T.depth (T.top u)
    · exact T.byDepth ij (T.first uj) le
    · have ti := T.byDepth (T.first uj) ij (Nat.le_of_not_ge le)
      exact False.elim (none ⟨u,hu,T.interval uj ti ij⟩)
  have rootOutside : ¬ below a := by
    intro hb
    exact none ⟨a,conn.1,T.interval ha (T.trans (T.first ha) (T.root i)) (T.trans (deep a conn.1 hb) (T.first ha))⟩
  have outside : ∀ u ∈ U, ¬ below u := by
    apply conn.2 (fun u => ¬ below u) rootOutside
    intro u hu b bh e out hit
    obtain ⟨j,uj,bj⟩ := edge u b e
    exact out ⟨j,uj,T.trans (deep b bh hit) (T.first bj)⟩
  obtain ⟨j,wj,zj⟩ := edge w z zw
  exact outside z zu ⟨j,zj,T.first wj⟩

theorem charge (size : ∀ i, (bag i).card ≤ k) (ha : a ∈ bag r)
    (conn : G.Linked U a) (W : Finset V) {w : V} (order : ∀ i ∈ W, i ∉ U → T.level i ≤ T.level w)
    (sub : U ⊆ W) (out : w ∉ W) :
    (G.N w ∩ (W \ U)).card + (if (G.N w ∩ U).Nonempty then 1 else 0) < k := by
  let X := G.N w ∩ (W \ U)
  have cap : X ⊆ bag (T.top w) := by
    intro t ht
    obtain ⟨nt,h⟩ := mem_inter.mp ht
    exact T.lower_neighbor edge nt (order t (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
  have nx : w ∉ X := fun e => G.loopless w (mem_inter.mp e).1
  have one : insert w X ⊆ bag (T.top w) := insert_subset (T.mem w) cap
  have more : (insert w X).card = X.card+1 := card_insert_of_notMem nx
  change X.card + _ < _
  split
  · rename_i yes
    obtain ⟨z,hz⟩ := yes
    obtain ⟨y,yu,yb⟩ := T.touches edge ha conn (mem_inter.mp hz).1 (mem_inter.mp hz).2
    have ny : y ∉ insert w X := by
      intro h
      rcases mem_insert.mp h with e|e
      · exact out (e ▸ sub yu)
      · exact (mem_sdiff.mp (mem_inter.mp e).2).2 yu
    have total := (card_le_card (insert_subset yb one)).trans (size _)
    rw [card_insert_of_notMem ny] at total
    omega
  · have total := (card_le_card one).trans (size _)
    omega

end Rooting
variable [Fintype V] {U : Finset V} {a v : V}

theorem bags_to_order (width : G.Bags k) (conn : G.Linked U a) (edge : a ∈ G.N v) :
    G.RootedOrder U (insert v U) k := by
  obtain ⟨n,bag,size,edges,trees⟩ := width
  obtain ⟨r,vr,ar⟩ := edges v a edge
  obtain ⟨T⟩ := trees r
  let rank : V → ℕ := fun u => if u ∈ U then 0 else T.level u
  refine ⟨rank,?_,?_⟩
  · intro u hu w _
    rcases mem_insert.mp hu with e|e
    · subst u
      simp [rank,T.zero_level vr]
    · simp [rank,e]
  · intro W sub ord ne
    have uw : U ⊆ W := fun t h => sub (mem_insert_of_mem h)
    have live : (univ \ W).Nonempty := by
      by_contra emp
      apply ne
      ext x
      simp only [mem_univ,iff_true]
      by_contra out
      exact emp ⟨x,mem_sdiff.mpr ⟨mem_univ _,out⟩⟩
    obtain ⟨w,hw,minw⟩ := exists_min_image _ rank live
    have out := (mem_sdiff.mp hw).2
    have notU : w ∉ U := fun e => out (uw e)
    refine ⟨w,out,?_,?_⟩
    · intro i hi j hj
      have jw : j ∉ W := fun e => hj (mem_insert_of_mem e)
      rcases mem_insert.mp hi with e|e
      · subst i
        exact minw j (mem_sdiff.mpr ⟨mem_univ _,jw⟩)
      exact ord _ e _ jw
    · -- Only neighbors outside the contracted set need comparison by level.
      have cmp : ∀ i ∈ W, i ∉ U → T.level i ≤ T.level w := by
        intro i h ni
        simpa [rank,ni,notU] using ord i h w out
      exact T.charge edges size ar conn W cmp uw out

theorem width_extension {f : V → Fin k}
    (width : G.Bags k) (conn : G.Linked U a) (edge : a ∈ G.N v)
    (mono : ∀ w, G.sat f U w ≤ 1) (h : G.Partial (insert v U) f) :
    ∃ g, G.Proper g ∧ ∀ w ∈ insert v U, g w = f w :=
  extension_from_contraction (bags_to_order width conn edge) mono h

end EarlyColors.Graph
