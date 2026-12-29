module
public import Refined.Pairs

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

namespace Rigid
variable {x y : V} {I : Finset (Fin k)} {z : Fin k → V} {M d a b : ℕ}


/-- The two roots and the indexed vertices all receive different colours
in every proper k-colouring. The index i is the colour in the fixed f. -/
structure Panel (G : Graph V) (f : V → Fin k) (x y : V)
    (I : Finset (Fin k)) (z : Fin k → V) : Prop where
  good : G.Proper f
  xy : y ∈ G.N x
  sep : ∀ w, w ∈ G.N x → w ∉ G.N y
  max : ∀ v, G.deg v ≤ G.deg x
  next : ∀ v ∈ G.N x, G.deg v ≤ G.deg y
  labels : ∀ i ∈ I, f (z i) = i
  left : ∀ i ∈ I, Apart G k (z i) x
  right : ∀ i ∈ I, Apart G k (z i) y
  independent : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Apart G k (z i) (z j)

def absent (G : Graph V) (I : Finset (Fin k)) (z : Fin k → V) (v : V) :=
  I.filter fun i => z i ∉ G.N v

noncomputable def helpers (G : Graph V) (f : V → Fin k) (v : V) : Finset V := by
  classical
  exact univ.filter fun w => f w = f v ∧ w ≠ v ∧ Full G f w

theorem helper_facts (mem : w ∈ helpers G f v) :
    f w = f v ∧ w ≠ v ∧ Full G f w := by
  classical
  exact (mem_filter.mp mem).2

theorem from_other (good : G.Proper f) (mem : w ∈ helpers G f v) : w ∉ G.N v :=
  fun edge => good _ _ edge (helper_facts mem).1

theorem delivery (good : G.Proper f) (h : Apart G k v x) (off : v ∉ G.N x) :
    f v ∈ (helpers G f x).biUnion (targets G f) := by
  classical
  have L := lock good h off
  obtain ⟨c,hc,miss⟩ := L.avail
  have eq : c = f x := by simpa using hc
  obtain ⟨w,fw,ow,full,tw⟩ := L.witness good hc miss
  exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,fw.trans eq,
    by simpa using ow,full⟩,mem_filter.mpr ⟨mem_univ _,tw⟩⟩

omit [Fintype V] in
theorem helper_cost (v : V) (h : I.card + 2 ≤ k) (full : Full G f v)
    (limit : G.deg v ≤ I.card+1+d) : (targets G f v).card ≤ d := by
  classical
  have hm (i) (_ : i ∈ (univ : Finset (Fin k))) :
      1 + (if i ∈ targets G f v then 1 else 0) ≤
      cnt G f v i + (if i = f v then 1 else 0) := by
    split
    · rename_i n
      unfold targets at n
      have := two_cnt (mem_filter.mp n).2
      omega
    split
    · omega
    rename_i ne
    exact one_cnt (full i ne)
  have a := sum_le_sum hm
  simp only [sum_add_distrib,weight,point,sum_cnt] at a
  simp at a
  omega

omit [Fintype V] in
theorem group_cost (A : Finset V) (h : I.card+2 ≤ k) (size : A.card ≤ a)
    (all : ∀ v ∈ A, Full G f v ∧ G.deg v ≤ I.card+1+d) :
    (A.biUnion (targets G f)).card ≤ a*d := by
  apply card_biUnion_le.trans
  have sz := sum_le_card_nsmul A (fun w => (targets G f w).card) d
    (fun w hw => helper_cost w h (all w hw).1 (all w hw).2)
  exact sz.trans (by simpa using Nat.mul_le_mul_right d size)

theorem spare (good : G.Proper f) (edge : y ∈ G.N x)
    (labs : ∀ i ∈ I, f (z i) = i)
    (left : ∀ i ∈ I, Apart G k (z i) x)
    (right : ∀ i ∈ I, Apart G k (z i) y)
    (A : Finset V) (sub : G.N x ⊆ A) :
    (helpers G f y ∩ A).card + (I.card + 1) ≤ A.card := by
  let W := helpers G f y ∩ A
  have inA : W ⊆ A := inter_subset_right
  have no : f y ∉ I := fun m => right _ m f good (labs _ m)
  have zz : insert (f y) I ⊆ (A \ W).image f := by
    intro c hc
    rcases mem_insert.mp hc with h|h
    · exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨sub edge,fun a =>
        (helper_facts (mem_inter.mp a).1).2.1 rfl⟩,h.symm⟩
    obtain ⟨w,ew,fw⟩ := touch good (left c h).rev
    have eq := fw.trans (labs c h)
    have bad : w ∉ W := fun a => no ((eq.symm.trans
      (helper_facts (mem_inter.mp a).1).1) ▸ h)
    exact mem_image.mpr ⟨w,mem_sdiff.mpr ⟨sub ew,bad⟩,eq⟩
  have q := (card_le_card zz).trans card_image_le
  rw [card_insert_of_notMem no] at q
  have := card_sdiff_add_card_eq_card inA
  change W.card + (I.card + 1) ≤ A.card
  omega

namespace Panel
variable (P : Panel G f x y I z)
include P

omit [Fintype V] in
theorem palette : I.card+2 ≤ k := by
  have h : f x ∉ I := fun m => P.left _ m f P.good (P.labels _ m)
  have n : f y ∉ insert (f x) I := by
    intro a
    rcases mem_insert.mp a with b|b
    · exact P.good _ _ P.xy b
    exact P.right _ b f P.good (P.labels _ b)
  have a := card_le_univ (insert (f y) (insert (f x) I))
  rwa [card_insert_of_notMem n,card_insert_of_notMem h,Fintype.card_fin] at a

theorem capacities (dx : G.deg x = I.card+1+d) (dy : G.deg y = I.card+1+b)
    (size : Fintype.card V = 2*I.card+2+M) :
    (absent G I z x).card ≤ d*(M-d) ∧ (absent G I z y).card ≤ d*(M-d) := by
  classical
  have both : Disjoint (G.N x) (G.N y) := disjoint_left.mpr (fun _ a => P.sep _ a)
  let U := univ \ (G.N x ∪ G.N y)
  have nU : U.card + G.deg x + G.deg y = Fintype.card V := by
    have h := card_sdiff_add_card_eq_card (subset_univ (G.N x ∪ G.N y))
    rw [card_union_of_disjoint both,card_univ,←Nat.add_assoc] at h
    exact h
  have max := P.max
  have left : absent G I z x ⊆ (helpers G f x).biUnion (targets G f) := by
    intro i hi
    obtain ⟨m,off⟩ := mem_filter.mp hi
    exact P.labels i m ▸ delivery P.good (P.left _ m) off
  let A := univ \ G.N x
  have sA : A.card + G.deg x = Fintype.card V := by
    simpa [deg,A] using card_sdiff_add_card_eq_card (subset_univ (G.N x))
  have ss : (helpers G f x).card ≤ M-d := by
    have sub : G.N y ⊆ A := fun w hw => mem_sdiff.mpr ⟨mem_univ _,fun a => P.sep w a hw⟩
    have a := spare P.good (G.symm _ _ P.xy) P.labels P.right P.left A sub
    have inside : helpers G f x ⊆ A := fun w hw => mem_sdiff.mpr ⟨mem_univ _,from_other P.good hw⟩
    rw [inter_eq_left.mpr inside] at a
    omega
  constructor
  · rw [Nat.mul_comm]
    exact (card_le_card left).trans (group_cost _ P.palette ss (fun v hv =>
      ⟨(helper_facts hv).2.2,(max v).trans dx.le⟩))
  let L := helpers G f y ∩ G.N x
  let R := helpers G f y ∩ U
  have cover : absent G I z y ⊆ L.biUnion (targets G f) ∪ R.biUnion (targets G f) := by
    intro i hi
    obtain ⟨m,off⟩ := mem_filter.mp hi
    obtain ⟨w,hw,tw⟩ := mem_biUnion.mp (delivery P.good (P.right _ m) off)
    rw [P.labels _ m] at tw
    by_cases n : w ∈ G.N x
    · exact mem_union_left _ (mem_biUnion.mpr ⟨w,mem_inter.mpr ⟨hw,n⟩,tw⟩)
    have wu : w ∈ U := mem_sdiff.mpr ⟨mem_univ _,fun a =>
      (mem_union.mp a).elim n (from_other P.good hw)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨w,mem_inter.mpr ⟨hw,wu⟩,tw⟩)
  have ls : L.card ≤ d := by
    have h := spare P.good P.xy P.labels P.left P.right (G.N x) (Subset.refl _)
    change L.card + (I.card+1) ≤ G.deg x at h
    omega
  have rs : R.card ≤ U.card := card_le_card inter_subset_right
  have l := group_cost (d := b) L P.palette ls (fun v hv =>
    ⟨(helper_facts (mem_inter.mp hv).1).2.2,(P.next v (mem_inter.mp hv).2).trans dy.le⟩)
  have r := group_cost (d := d) R P.palette rs (fun v hv =>
    ⟨(helper_facts (mem_inter.mp hv).1).2.2,(max v).trans dx.le⟩)
  have a := (card_le_card cover).trans (card_union_le _ _)
  have eq : M-d = b+U.card := by omega
  rw [eq,Nat.mul_add,Nat.mul_comm d U.card]
  omega
end Panel
end Rigid
end EarlyColors.Graph.Growth

