module
public import Completion.FOptimal
@[expose] public section
namespace EarlyColors.Flex.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 3600000

def core (p : Par) := insert o (W p ∪ D p)
theorem base₂ (p : Par) : (g p false).Clique (core p ∪ C p) := by
  intro u hu v hv ne
  simp only [core,mem_insert,mem_union,W,D,C,mem_image] at hu hv
  change v ∈ nbr false u
  rcases hu with (rfl|(⟨j,_,rfl⟩|⟨j,_,rfl⟩))|⟨j,_,rfl⟩ <;>
    rcases hv with (rfl|(⟨k,_,rfl⟩|⟨k,_,rfl⟩))|⟨k,_,rfl⟩ <;>
    simp_all [nbr,W,R,D,C,eq_comm]

theorem mass (p : Par) : ∑ v ∈ Z p, (g p false).deg v = 2*p.h*(p.m+1)+p.m := by
  have eq : ∑ j, (p.group j).card = p.m := by
    simpa [Par.group] using sum_fiberwise univ p.box (fun _ => (1 : ℕ))
  rw [Z,sum_image (fun _ _ _ _ h => z.inj h)]
  simp_rw [degZeq]
  rw [sum_add_distrib,eq,sum_const,card_fin,smul_eq_mul]

def layout (p : Par) : Shape (g p false) (p.m+1) 2 := by
  have hi := p.high
  have rm := p.room
  have cd : (core p).card = p.m-(p.h-2)+6+1 := by
    unfold core
    rw [card_insert_of_notMem (by simp [W,D]),card_union_of_disjoint (by simp [disjoint_left,W,D]),
        sizeW,sizeD]
  have sub : Z p ⊆ (g p false).N y := by
    intro v hv
    change v ∈ nbr false y
    simp [nbr,hv]
  refine { x := x, y := y, root := ?_, edge := ?_, best := ?_
           D := core p, E := T p ∪ C p, Z := Z p, blocks := {T p,C p}, b := p.h-8
           bp := by omega
           qp := by decide
           zp := by rw [sizeZ];omega
           sizeD := by omega
           sizeE := ?_
           sizeB := ?_
           cover := ?_
           block := ?_
           de := by rw [disjoint_left]; intro u; cases u <;> simp [core,W,D,T,C]
           dz := by rw [disjoint_left]; intro u; cases u <;> simp [core,W,D,Z]
           ez := by simp [T,C,Z,disjoint_left]
           ex := ?_, zy := sub, outside := ?_, common := ?_, many := ?_, mass := ?_ }
  · intro v
    by_cases eq : v = x
    · subst v;exact le_rfl
    exact (first _ eq).le
  · change y ∈ nbr false (x : V p);simp [nbr]
  · intro u hu
    by_cases eq : u = y
    · subst u;exact le_rfl
    exact (second _ hu eq).le
  · rw [card_union_of_disjoint (by simp [T,C,disjoint_left]),sizeT,sizeC]
    omega
  · have ne : T p ≠ C p := by
      let j : p.T := ⟨0,by omega⟩
      intro e
      have h : t j ∈ C p := e ▸ (show t j ∈ T p by simp [T])
      simp [C] at h
    simp [ne]
  · intro v; simp
  · intro B m
    rcases (show B = T p ∨ B = C p by simpa using m) with rfl|rfl
    · exact ⟨sizeT p,by simpa [core,base] using is_base (e:=false) p⟩
    exact ⟨sizeC p,base₂ p⟩
  · intro v hv
    change v ∈ nbr false x
    rcases mem_union.mp hv with a|a <;> simp [nbr,a]
  · rw [card_sdiff_of_subset sub, sizeZ, ←Graph.deg,degY]
    omega
  · let i : p.W := ⟨0,by omega⟩
    refine ⟨w i,by simp [core,W],?_⟩
    intro v hv;change v ∈ nbr false (w i);simp [nbr,hv]
  · intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    by_cases h : j ∈ p.useMain
    · rw [←sizeT p]
      apply card_le_card
      intro v hv
      refine mem_inter.mpr ⟨?_,mem_union_left _ hv⟩
      change v ∈ nbr false (z j)
      simp [nbr,h,hv]
    rw [← sizeC p]
    apply card_le_card
    intro v hv
    refine mem_inter.mpr ⟨?_,mem_union_right _ hv⟩
    change v ∈ nbr false (z j)
    simp [nbr,h,hv]
  rw [sizeZ,mass, Nat.add_sub_cancel,Nat.mul_add]
  omega
end EarlyColors.Flex.V
