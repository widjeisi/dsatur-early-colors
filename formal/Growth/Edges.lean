module
public import Growth.Exchange
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w : V} {i j t : Fin k}

variable [Fintype V] {e : ℕ} {S : Fin k → Finset V}

structure Book (G : Graph V) (f : V → Fin k) (s : Finset V)
    (S : Fin k → Finset V) (e : ℕ) : Prop where
  good : G.Proper f
  two : (s.image f).card = 2
  tr : Trace G f s S
  initial : ∀ i ∈ s.image f, ∀ j ∈ s.image f, i ≠ j →
    ∃ a ∈ s, ∃ b ∈ s, f a = i ∧ f b = j ∧ b ∈ G.N a
  size : Fintype.card V = 2*k+e
  degree : ∀ v, G.deg v ≤ k+e

def cls (f : V → Fin k) (i : Fin k) := univ.filter (fun x => f x = i)
def cnt (G : Graph V) (f : V → Fin k) (x : V) (i : Fin k) :=
  ((G.N x).filter (fun y => f y = i)).card
def edges (G : Graph V) (f : V → Fin k) (i j : Fin k) :=
  ∑ x ∈ cls f i, cnt G f x j

omit [DecidableEq V] in
theorem mem_cls : v ∈ cls f i ↔ f v = i := by simp [cls]

omit [DecidableEq V] in
theorem sum_cls (f : V → Fin k) : ∑ i, (cls f i).card = Fintype.card V := by
  simpa [cls] using (sum_fiberwise univ f (fun _ => (1 : ℕ)))

omit [Fintype V] in
theorem sum_cnt (G : Graph V) (f : V → Fin k) (x : V) : ∑ i, cnt G f x i = G.deg x := by
  simpa [cnt,deg] using sum_fiberwise (G.N x) f (fun _ => (1 : ℕ))

theorem cnt_as_sum (G : Graph V) (f : V → Fin k) (x : V) (i : Fin k) :
    cnt G f x i = ∑ y ∈ cls f i, if y ∈ G.N x then 1 else 0 := by
  rw [← sum_filter]
  have same : (cls f i).filter (fun y => y ∈ G.N x) = (G.N x).filter (fun y => f y = i) := by
    ext y
    simp [cls,and_comm]
  simp [same,cnt]

theorem swap (G : Graph V) (f : V → Fin k) (i j : Fin k) : edges G f i j = edges G f j i := by
  simp only [edges,cnt_as_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have h : y ∈ G.N x ↔ x ∈ G.N y := ⟨G.symm _ _,G.symm _ _⟩
  simp only [h]

omit [Fintype V] in
theorem one_cnt (a : Touch G f v i) : 1 ≤ cnt G f v i := by
  obtain ⟨w,ew,hw⟩ := a
  exact card_pos.mpr ⟨w,mem_filter.mpr ⟨ew,hw⟩⟩

omit [Fintype V] in
theorem two_cnt (a : Twice G f v i) : 2 ≤ cnt G f v i := by
  obtain ⟨x,xe,y,ye,ne,hx,hy⟩ := a
  have sub : ({x,y} : Finset V) ⊆ (G.N v).filter (fun z => f z = i) :=
    insert_subset (mem_filter.mpr ⟨xe,hx⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ye,hy⟩))
  exact (card_pair ne).symm.le.trans (card_le_card sub)

theorem count_two (x y : V) (a : f x = i) (b : f y = i) (ne : x ≠ y) :
    cnt G f x j + cnt G f y j ≤ edges G f i j := by
  have sub : ({x,y} : Finset V) ⊆ cls f i :=
    insert_subset (mem_cls.mpr a) (singleton_subset_iff.mpr (mem_cls.mpr b))
  have h := sum_le_sum_of_subset_of_nonneg (f := fun z => cnt G f z j) sub
    (fun _ _ _ => Nat.zero_le _)
  simpa [edges,ne] using h

theorem min_edges (L : Locked G f s v) (hf : G.Proper f)
    (hi : i ∈ s.image f) : 2 ≤ edges G f (f v) i := by
  obtain ⟨u,eu,ne,hu⟩ := L.after hf (i := i) (fun b => L.fresh (b ▸ hi))
  exact (Nat.add_le_add (one_cnt hu) (one_cnt (L.adj hf hi))).trans
    (count_two u v eu rfl ne)

theorem extra_edge (L : Locked G f s v) (hf : G.Proper f)
    (hi : i ∈ s.image f) (z : V) (hz : f z = f v) (tw : Twice G f z i) :
    3 ≤ edges G f (f v) i := by
  obtain ⟨u,eu,ne,hu⟩ := L.after hf (i := i) (fun b => L.fresh (b ▸ hi))
  by_cases same : z = v
  · subst z
    exact (Nat.add_le_add (two_cnt tw) (one_cnt hu)).trans (count_two v u rfl eu ne.symm)
  exact (Nat.add_le_add (two_cnt tw) (one_cnt (L.adj hf hi))).trans
    (count_two z v hz rfl same)

namespace Book
variable (B : Book G f s S e)
include B

theorem total (i : Fin k) (small : (cls f i).card ≤ 2) :
    ∑ t, edges G f i t ≤ 2*(k+e) := by
  unfold edges
  rw [sum_comm]
  simp only [sum_cnt]
  have a := sum_le_card_nsmul (cls f i) G.deg (k+e) (fun x _ => B.degree x)
  exact a.trans (by simpa using Nat.mul_le_mul_right (k+e) small)

theorem paid_two (hj : j ∉ s.image f) : 2 ≤ (cls f j).card := by
  obtain ⟨_,v,eq,L⟩ := B.tr.node j hj
  subst j
  obtain ⟨c,hc,_⟩ := L.avail
  obtain ⟨w,ew,ne,_⟩ := L.after B.good (i := c) (fun b => L.fresh (b ▸ hc))
  have sub : ({w,v} : Finset V) ⊆ cls f (f v) :=
    insert_subset (mem_cls.mpr ew) (singleton_subset_iff.mpr (mem_cls.mpr rfl))
  exact (card_pair ne).symm.le.trans (card_le_card sub)

theorem separation (hj : j ∉ s.image f) (ne : j ≠ t) :
    2 ≤ edges G f j t := by
  obtain ⟨ss,v,eq,L⟩ := B.tr.node j hj
  by_cases ht : t ∈ s.image f
  · rw [← eq]
    exact min_edges L B.good ((image_subset_image ss) ht)
  rcases B.tr.ordered j hj t ht ne with ⟨_,a⟩|⟨_,a⟩
  · obtain ⟨_,u,eu,U⟩ := B.tr.node t ht
    rw [swap,← eu]
    exact min_edges U B.good a
  rw [← eq]
  exact min_edges L B.good a

/-- If the available class is one of the first two, its unprocessed
witness contributes an edge distinct from the original edge. -/
theorem witness_separation (hj : j ∉ s.image f) (fw : f w = i) (ow : w ∉ S j)
    (full : Full G f w) (ne : i ≠ t) : 2 ≤ edges G f i t := by
  by_cases hi : i ∈ s.image f
  · by_cases ht : t ∈ s.image f
    · obtain ⟨a,ha,b,_,fa,fb,ab⟩ := B.initial i hi t ht ne
      have wa : w ≠ a := fun eq => ow ((B.tr.node j hj).1 (eq.symm ▸ ha))
      have h := one_cnt (full t (by rw [fw]; exact ne.symm))
      have h' := one_cnt (show Touch G f a t from ⟨b,ab,fb⟩)
      exact (Nat.add_le_add h h').trans (count_two w a fw fa wa)
    rw [swap]
    exact B.separation ht ne.symm
  exact B.separation hi ne

end Book
end EarlyColors.Graph.Growth

