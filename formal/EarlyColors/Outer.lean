module
public import EarlyColors.Dense

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {k : ℕ}
  {s : Finset V} {f g : V → Fin k} {a b c : Fin k} {u v x y : V}

def outer (G : Graph V) (x : V) := univ \ insert x (G.N x)

theorem outer_mem : v ∈ G.outer x ↔ v ≠ x ∧ v ∉ G.N x := by simp [outer]

def Side (G : Graph V) (k : ℕ) (x y : V) := y ∈ G.N x ∧ k ≤ G.deg y

def Reached (G : Graph V) (k : ℕ) (x w : V) :=
  ∃ y, G.Side k x y ∧ w ∈ G.N y

structure Sparse (G : Graph V) (k : ℕ) (x : V) : Prop where
  hk : 3 ≤ k
  bound : Fintype.card V ≤ 2*k+2
  big : k < G.deg x
  first : G.First x
  side : ∃ y, G.Side k x y
  sep : ∀ y, G.Side k x y → Disjoint (G.N x) (G.N y)
  low : ∀ y, G.Side k x y → G.deg y = k
  ind : (G.outer x).card = k → ∀ v w, k < G.deg v → k < G.deg w → w ∉ G.N v
  clean : (G.outer x).card = k → ∀ v y, k < G.deg v → G.deg y = k → y ∈ G.N v → Disjoint (G.N v) (G.N y)

namespace Sparse
variable (P : G.Sparse k x)
include P

theorem size : (G.outer x).card ≤ k := by
  rw [outer,card_sdiff_of_subset (subset_univ _),card_univ,card_insert_of_notMem (G.loopless _)]
  have b := P.bound
  have h := P.big
  unfold deg at h
  omega

theorem neighborhood (side : G.Side k x y) :
    (G.N y).erase x ⊆ G.outer x := by
  intro w hw
  obtain ⟨ne,e⟩ := mem_erase.mp hw
  exact outer_mem.mpr ⟨ne,fun t => disjoint_left.mp (P.sep _ side) t e⟩

theorem many (side : G.Side k x y) : ((G.N y).erase x).card = k-1 := by
  rw [card_erase_of_mem (G.symm _ _ side.1)]
  exact congrArg (· - 1) (P.low _ side)

theorem only (ou : u ∈ G.outer x) (ov : v ∈ G.outer x)
    (nu : ¬ G.Reached k x u) (nv : ¬ G.Reached k x v) : u = v := by
  obtain ⟨y,sy⟩ := P.side
  by_contra neq
  have uo : u ∉ (G.N y).erase x := fun e => nu ⟨y,sy,(mem_erase.mp e).2⟩
  have vo : v ∉ (G.N y).erase x := fun e => nv ⟨y,sy,(mem_erase.mp e).2⟩
  have sub := insert_subset ou (insert_subset ov (P.neighborhood sy))
  have sz := (card_le_card sub).trans P.size
  rw [card_insert_of_notMem (by simp [neq,uo]),card_insert_of_notMem vo,P.many sy] at sz
  omega

theorem no_full_clique (size : (G.outer x).card = k) (all : ∀ v ∈ G.outer x, G.Reached k x v)
    (cl : G.Clique (G.outer x)) : False := by
  obtain ⟨y,sy⟩ := P.side
  have manyY := P.many sy
  have hk := P.hk
  obtain ⟨w,wo,wy⟩ := exists_mem_notMem_of_card_lt_card
    (show ((G.N y).erase x).card < (G.outer x).card by omega)
  obtain ⟨z,sz,wz⟩ := all w wo
  have diff : z ≠ y := by
    rintro rfl
    exact wy (mem_erase.mpr ⟨(outer_mem.mp wo).1,wz⟩)
  have nonempty : ((G.N y).erase x ∩ (G.N z).erase x).Nonempty := by
    by_contra no
    have dj : Disjoint ((G.N y).erase x) ((G.N z).erase x) := by
      rw [disjoint_left]; exact fun v vy vz => no ⟨v,mem_inter.mpr ⟨vy,vz⟩⟩
    have lim := card_le_card (union_subset (P.neighborhood sy) (P.neighborhood sz))
    rw [card_union_of_disjoint dj,manyY,P.many sz] at lim
    omega
  obtain ⟨v,hv⟩ := nonempty
  obtain ⟨vy,vz⟩ := mem_inter.mp hv
  have vo := P.neighborhood sy vy
  have yn : y ∉ G.outer x := fun e => (outer_mem.mp e).2 sy.1
  have zn : z ∉ G.outer x := fun e => (outer_mem.mp e).2 sz.1
  have nb : (G.outer x).erase v ⊆ G.N v :=
    fun i hi => cl v vo i (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm
  have ey := G.symm _ _ (mem_erase.mp vy).2
  have ez := G.symm _ _ (mem_erase.mp vz).2
  have high : k < G.deg v := by
    have count := card_le_card (insert_subset ez (insert_subset ey nb))
    have yo : y ∉ (G.outer x).erase v := fun e => yn (mem_erase.mp e).2
    have zo : z ∉ (G.outer x).erase v := fun e => zn (mem_erase.mp e).2
    rw [card_insert_of_notMem (by simp [diff,zo]),card_insert_of_notMem yo,
      card_erase_of_mem vo,size] at count
    unfold deg; omega
  obtain ⟨u,uy,uv⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset V).card < ((G.N y).erase x).card by rw [card_singleton]; omega)
  exact disjoint_left.mp (P.clean size v y high (P.low y sy) ey)
    (nb (mem_erase.mpr ⟨fun e => uv (mem_singleton.mpr e),P.neighborhood sy uy⟩)) (mem_erase.mp uy).2

end Sparse
end EarlyColors.Graph
