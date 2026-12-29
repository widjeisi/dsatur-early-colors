module
public import Refined.Rigidity

@[expose] public section
namespace EarlyColors.SplitBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

/- m = k-1. The constraints leave at least ten vertices in W. -/
structure Par where
  m : ℕ
  h : ℕ
  high : 7 ≤ h
  room : h+10 ≤ m
  cap : m ≤ 3*h*(4*h-1)

namespace Par
variable (p : Par)
abbrev Z := Fin (3*p.h)
abbrev L := Fin (2*p.h+7)
abbrev T := Fin (p.h-6)
abbrev W := Fin (p.m-p.h)
def box (i : Fin p.m) : p.Z :=
  ⟨i.val % (3*p.h), Nat.mod_lt _ (by have := p.high; omega)⟩
def group (j : p.Z) := univ.filter (fun i => p.box i = j)

theorem cap_group (j : p.Z) : (p.group j).card ≤ 4*p.h-1 := by
  rw [← card_range (4*p.h-1)]
  apply card_le_card_of_injOn (fun i : Fin p.m => i.val / (3*p.h))
  · intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by have := p.high; omega)).mpr
      (by rw [Nat.mul_comm]; exact i.isLt.trans_le p.cap))
  · intro i hi l hl e
    have eq : i.val % (3*p.h) = l.val % (3*p.h) :=
      congrArg Fin.val (((mem_filter.mp hi).2).trans ((mem_filter.mp hl).2).symm)
    have ha := Nat.mod_add_div i.val (3*p.h)
    have hb := Nat.mod_add_div l.val (3*p.h)
    change i.val / (3*p.h) = l.val / (3*p.h) at e
    rw [eq,e] at ha
    exact Fin.ext (ha.symm.trans hb)

def cut {n : ℕ} (a : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < a

@[simp] theorem in_cut {n a : ℕ} {i : Fin n} : i ∈ cut a ↔ i.val < a := by simp [cut]

theorem cut_size {n a : ℕ} (h : a ≤ n) : (cut (n := n) a).card = a := by
  have eq : (cut (n := n) a).image Fin.val = range a := by
    ext x
    simp only [mem_image,in_cut,mem_range]
    exact ⟨fun ⟨i,hi,eq⟩ => eq ▸ hi,fun hx => ⟨⟨x,by omega⟩,hx,rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective,eq,card_range]

def useMain : Finset p.Z := cut (p.h+4)
def block (i : Fin 6) : Finset p.Z :=
  if i.val < 2 then cut p.h else if i.val < 4 then cut (2*p.h) \ cut p.h
    else univ \ cut (2*p.h)
def skip (j : p.Z) := univ.filter (fun i => j ∈ p.block i)
def boost (i : Fin 6) : Finset p.L :=
  if i.val < 2 then cut (2*p.h-5) else cut (p.h+1)

@[simp] theorem sizeMain : p.useMain.card = p.h+4 := cut_size (by have := p.high; omega)
@[simp] theorem sizeBlock (i : Fin 6) : (p.block i).card = p.h := by
  have sub : cut (n := 3*p.h) p.h ⊆ cut (2*p.h) :=
    fun z h => in_cut.mpr (by have := in_cut.mp h; omega)
  unfold block
  split
  · exact cut_size (by omega)
  split
  · rw [card_sdiff_of_subset sub,cut_size (by omega),cut_size (by omega)]
    omega
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,cut_size (by omega)]
  omega

@[simp] theorem sizeSkip (j : p.Z) : (p.skip j).card = 2 := by
  by_cases a : j.val < p.h
  · have eq : p.skip j = cut 2 := by
      ext i
      simp only [skip,mem_filter,mem_univ,true_and]
      unfold block
      split_ifs <;> simp <;> omega
    rw [eq,cut_size (by decide)]
  by_cases b : j.val < 2*p.h
  · have eq : p.skip j = cut 4 \ cut 2 := by
      ext i
      simp only [skip,mem_filter,mem_univ,true_and]
      unfold block
      split_ifs <;> simp <;> omega
    rw [eq,card_sdiff_of_subset (by intro i h; simp at *; omega),
      cut_size (by decide),cut_size (by decide)]
  have eq : p.skip j = univ \ cut 4 := by
    ext i
    simp only [skip,mem_filter,mem_univ,true_and]
    unfold block
    split_ifs <;> simp <;> omega
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,cut_size (by decide)]

theorem sizeBoost (i : Fin 6) :
    (p.boost i).card = if i.val < 2 then 2*p.h-5 else p.h+1 := by
  unfold boost
  split <;> exact cut_size (by omega)
end Par
end EarlyColors.SplitBound
