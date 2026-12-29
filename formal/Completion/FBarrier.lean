module
public import Completion.Statement
public import EarlyColors.First
@[expose] public section
namespace EarlyColors.Flex
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- The disjoint family is recorded by its union E. Its cardinality
is the sum of the cardinalities of the blocks. -/
structure Shape {V : Type} [DecidableEq V] (G : Graph V) (k q : ℕ) where
  x : V
  y : V
  root : G.First x
  edge : y ∈ G.N x
  best : ∀ u ∈ G.N x, G.deg u ≤ G.deg y
  D : Finset V
  E : Finset V
  Z : Finset V
  blocks : Finset (Finset V)
  b : ℕ
  bp : 0 < b
  qp : 0 < q
  zp : 0 < Z.card
  sizeD : D.card+b = k
  sizeE : E.card = q*b
  sizeB : blocks.card = q
  cover : ∀ v, v ∈ E ↔ ∃ B ∈ blocks, v ∈ B
  block : ∀ B ∈ blocks, B.card = b ∧ G.Clique (D ∪ B)
  de : Disjoint D E
  dz : Disjoint D Z
  ez : Disjoint E Z
  ex : E ⊆ G.N x
  zy : Z ⊆ G.N y
  outside : D.card ≤ (G.N y \ Z).card+1
  common : ∃ w ∈ D, Z ⊆ G.N w
  many : ∀ v ∈ Z, b ≤ (G.N v ∩ E).card
  mass : Z.card*(k-1)+k-1 ≤ ∑ v ∈ Z, G.deg v

variable {V : Type} [DecidableEq V] {G : Graph V} {k q : ℕ}
theorem double_count (G : Graph V) (Z E : Finset V) :
    ∑ v ∈ Z, (G.N v ∩ E).card = ∑ u ∈ E, (G.N u ∩ Z).card := by
  classical
  have cnt (v : V) (A : Finset V) :
      (G.N v ∩ A).card = ∑ u ∈ A, if u ∈ G.N v then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext u; simp [and_comm]
  simp_rw [cnt]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [show a ∈ G.N b ↔ b ∈ G.N a from ⟨G.symm _ _,G.symm _ _⟩]

theorem resources (P : Shape G k q) (hk : 1 ≤ k) :
    ∃ d e : ℕ, G.deg P.x+1 = k+d ∧ G.deg P.y+1 = k+e ∧
    k-1 ≤ d*P.Z.card ∧ P.Z.card+(q-1)*P.b ≤ d ∧
    P.Z.card ≤ e+P.b ∧ P.Z.card ≤ q*e := by
  have qb := P.qp
  have bb := P.bp
  have zz := P.zp
  have D := P.sizeD
  have E := P.sizeE
  have eq : q*P.b = (q-1)*P.b+P.b := by
    conv => lhs; lhs; rw [show q=q-1+1 by omega]
    rw [Nat.add_mul,one_mul]
  obtain ⟨w,hw,zw⟩ := P.common
  have exB : P.blocks.Nonempty := card_pos.mp (P.sizeB.symm ▸ qb)
  obtain ⟨B,hB⟩ := exB
  have big : ((P.D ∪ P.E) ∪ P.Z).erase w ⊆ G.N w := by
    intro v h
    obtain ⟨ne,hv⟩ := mem_erase.mp h
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with m|m
      · exact (P.block B hB).2 _ (mem_union_left _ hw) _ (mem_union_left _ m) ne.symm
      obtain ⟨A,hA,ha⟩ := (P.cover v).mp m
      exact (P.block A hA).2 _ (mem_union_left _ hw) _ (mem_union_right _ ha) ne.symm
    exact zw h
  have c := (card_le_card big).trans (P.root w)
  have e1 := card_erase_add_one (show w ∈ (P.D ∪ P.E) ∪ P.Z from
    mem_union_left _ (mem_union_left _ hw))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨P.dz,P.ez⟩),
    card_union_of_disjoint P.de] at e1
  have xb : k+P.Z.card+(q-1)*P.b ≤ G.deg P.x+1 := by omega
  have xz : P.Z.card*(k-1)+k-1 ≤ P.Z.card * G.deg P.x := by
    apply P.mass.trans
    simpa using sum_le_sum (s:=P.Z) (fun v _ => P.root v)
  have count : P.Z.card * P.b ≤ ∑ u ∈ P.E, (G.N u ∩ P.Z).card := by
    rw [← double_count]
    simpa using sum_le_sum P.many
  have budget (v) (hv : v ∈ P.E) : k + (G.N v ∩ P.Z).card ≤ G.deg P.y+1 := by
    obtain ⟨L,hL,hl⟩ := (P.cover v).mp hv
    obtain ⟨sz,cl⟩ := P.block L hL
    have sub : L ⊆ P.E := fun a ha => (P.cover a).mpr ⟨L,hL,ha⟩
    have dis := P.de.mono_right sub
    have s : (P.D ∪ L).erase v ⊆ G.N v := by
      intro a ha
      exact cl _ (mem_union_right _ hl) _ (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm
    have u := (card_le_card (union_subset s (inter_subset_left (s₁:=G.N v) (s₂:=P.Z)))).trans
      (P.best v (P.ex hv))
    have dj : Disjoint ((P.D ∪ L).erase v) (G.N v ∩ P.Z) :=
      (disjoint_union_left.mpr ⟨P.dz,P.ez.mono_left sub⟩).mono (erase_subset _ _) inter_subset_right
    rw [card_union_of_disjoint dj] at u
    have hn := card_erase_add_one (show v ∈ P.D ∪ L from mem_union_right _ hl)
    rw [card_union_of_disjoint dis] at hn
    omega
  have h := sum_le_sum budget
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  have yq : q*k+P.Z.card ≤ q*(G.deg P.y+1) := by
    apply Nat.le_of_mul_le_mul_right _ bb
    rw [E] at h
    nlinarith
  have yl : k ≤ G.deg P.y+1 := Nat.le_of_mul_le_mul_left (by omega : q*k ≤ q*(G.deg P.y+1)) qb
  let d := G.deg P.x+1-k
  let e := G.deg P.y+1-k
  have xd : G.deg P.x+1=k+d := by unfold d;omega
  have ye : G.deg P.y+1=k+e := by unfold e;omega
  refine ⟨d,e,xd,ye,?_,by omega,?_,?_⟩
  · have r : k-1+d = G.deg P.x := by omega
    rw [←r,Nat.mul_add] at xz
    rw [Nat.mul_comm d]
    omega
  · have out := P.outside
    rw [card_sdiff_of_subset P.zy] at out
    have := card_le_card P.zy
    unfold Graph.deg at *
    omega
  rw [ye,Nat.mul_add] at yq
  omega

end EarlyColors.Flex
