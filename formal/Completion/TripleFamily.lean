module
public import Completion.TripleCount

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 2100000
variable {x y : V} {d a L : ℕ} {W : Finset V} {J : V → Finset (Fin k)}

def wellUsed (W : Finset V) (J : V → Finset (Fin k)) (n h : ℕ) :=
  W.filter (fun w => n+1 ≤ (J w).card+h)

def picked (G : Graph V) (f : V → Fin k) (x y : V)
    (W : Finset V) (J : V → Finset (Fin k)) (n h : ℕ) :=
  (wellUsed W J n h).filter (fun w =>
    f w ∈ triples f {y,x} (G.N x) ∧ w ∈ G.N y)

noncomputable def rivals (G : Graph V) (f : V → Fin k) (x w : V) : Finset V := by
  classical
  exact ((cls f (f w) ∩ G.N x).filter (Full G f) : Finset V)

noncomputable def clean (G : Graph V) (f : V → Fin k) (x : V) (J : V → Finset (Fin k)) (w : V) :=
  J w \ (rivals G f x w).biUnion (targets G f)

namespace Allocation
variable (D : Study G f x y S d a) (P : Allocation G f {y,x} S (d+a) L W J)
  {h : ℕ}
include D P

omit D in
theorem load (w) (m : w ∈ W) : (J w).card + k ≤ G.deg w + 1 := by
  classical
  have sub : J w ⊆ targets G f w := by
    intro j a
    exact mem_filter.mpr ⟨mem_univ _,(P.hit w _ a).2.2.2.2.2⟩
  exact le_trans (Nat.add_le_add_right (card_le_card sub) _) (local_degree w (P.full _ m))

theorem shortfall (h : ℕ) :
    k + (W \ wellUsed W J (d+a) h).card*h ≤
    d+a+4+cutoff (d+a) L + W.card*(d+a+1) := by
  have step (w) (m : w ∈ W) :
      (J w).card + (if w ∈ W \ wellUsed W J (d+a) h then h else 0) ≤ d+a+1 := by
    split
    · rename_i r
      have b := (mem_sdiff.mp r).2
      simp [wellUsed,m] at b
      omega
    have := P.load w m
    have := D.max w
    omega
  have c := sum_le_sum step
  have e : W.filter (fun w => w ∈ W \ wellUsed W J (d+a) h) = W \ wellUsed W J (d+a) h := by
    ext; simp
  rw [sum_add_distrib,←sum_filter,e,sum_const,sum_const] at c
  simp only [smul_eq_mul] at c
  have := P.mass
  omega

theorem picked_size (small : h < d) :
    W.card ≤ (picked G f x y W J (d+a) h).card + (W \ wellUsed W J (d+a) h).card +
      (outsideTriples f {y,x} (G.N x) W).card + (vacant G x y).card := by
  let T := wellUsed W J (d+a) h
  let E := picked G f x y W J (d+a) h
  let R := outsideTriples f {y,x} (G.N x) W
  have sub : W ⊆ E ∪ (W \ T) ∪ R ∪ vacant G x y := by
    intro w m
    by_cases hit : w ∈ T
    · by_cases trip : f w ∈ triples f {y,x} (G.N x)
      · by_cases wy : w ∈ G.N y
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨hit,trip,wy⟩)))
        apply mem_union_right
        have low := (mem_filter.mp hit).2
        have notX : w ∉ G.N x := by
          intro wx
          have := D.low w wx
          have := P.load w m
          omega
        exact mem_sdiff.mpr ⟨mem_univ _,by simp [wy,notX]⟩
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,trip⟩))
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨m,hit⟩)))
  have a₁ := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (E ∪ (W \ T)) R
  have := card_union_le E (W \ T)
  change W.card ≤ E.card + (W \ T).card + R.card + _
  omega

omit P in
theorem single_out (m : w ∈ G.N y) (b : f w ∈ triples f {y,x} (G.N x)) :
    (cls f (f w) ∩ G.N x).card = 2 ∧ ∀ z, f z = f w → z ≠ w → z ∈ G.N x := by
  let T := cls f (f w) ∩ G.N x
  have off : w ∉ G.N x := fun a => disjoint_left.mp D.apart a m
  have cut : 2 ≤ T.card := by
    have l := (mem_filter.mp (mem_filter.mp b).1).2.2.2
    exact l.trans (card_le_card (show (G.N x).filter (fun v => f v = f w) ⊆ T from
      fun v n => mem_inter.mpr ⟨mem_cls.mpr (mem_filter.mp n).2,(mem_filter.mp n).1⟩))
  have size := (mem_filter.mp b).2
  have sub : insert w T ⊆ cls f (f w) := insert_subset (mem_cls.mpr rfl) inter_subset_left
  have eq : (insert w T).card = T.card+1 := card_insert_of_notMem (by simp [T,off])
  have r := card_le_card sub
  have same := eq_of_subset_of_card_le sub (by omega)
  refine ⟨show T.card = 2 by omega,?_⟩
  intro z fz ne
  have hz : z ∈ insert w T := by rw [same];exact mem_cls.mpr fz
  exact (mem_inter.mp ((mem_insert.mp hz).resolve_left ne)).2

theorem private_pairs (r : w ∈ picked G f x y W J (d+a) h) :
    (J w).card ≤ (clean G f x J w).card + 2*(a+1) ∧
    ∀ j ∈ clean G f x J w, PrivateFor G f {y,x} S (f w) w j ∧
      cutoff (d+a) L < (rest f S j).card := by
  classical
  obtain ⟨_,b,m⟩ := mem_filter.mp r
  obtain ⟨two,other⟩ := single_out D m b
  let T := rivals G f x w
  -- Only full neighbours can supply a competing witness.
  have cnt : (T.biUnion (targets G f)).card ≤ 2*(a+1) := by
    refine card_biUnion_le.trans ?_
    have u := sum_le_card_nsmul T (fun x => (targets G f x).card) (a+1) (by
      intro z hz
      have low := D.low _ (mem_inter.mp (mem_filter.mp hz).1).2
      have fl : Full G f z := (mem_filter.mp hz).2
      have := local_degree z fl
      omega)
    have sz : T.card ≤ 2 := (card_filter_le _ _).trans_eq two
    exact u.trans (Nat.mul_le_mul_right _ sz)
  constructor
  · have sub : J w ⊆ clean G f x J w ∪ T.biUnion (targets G f) := by
      intro j m
      by_cases b : j ∈ T.biUnion (targets G f)
      · exact mem_union_right _ b
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,b⟩)
    have u := (card_le_card sub).trans (card_union_le _ _)
    omega
  intro j hj
  obtain ⟨old,out⟩ := mem_sdiff.mp hj
  have p := P.hit w j old
  refine ⟨⟨p.2.1,?_⟩,(mem_filter.mp p.1).2.2.2⟩
  intro z hz
  by_contra n
  exact out (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨mem_cls.mpr hz.1,other z hz.1 n⟩,hz.2.2.1⟩,
    mem_filter.mpr ⟨mem_univ _,hz.2.2.2⟩⟩)
end Allocation
end EarlyColors.Graph.Growth
