module
public import Completion.March
public import SplitBound
@[expose] public section
namespace EarlyColors.Paired
open Finset SplitBound
set_option autoImplicit false
set_option maxHeartbeats 6500000

def a0 (p : Par) : Fin p.m := ⟨0,by have := p.room;omega⟩
def z0 (p : Par) := p.box (a0 p)
theorem zval (p : Par) : (z0 p).val = 0 := by simp [z0,Par.box,a0]
theorem main0 (p : Par) : z0 p ∈ p.useMain := by simp [Par.useMain,zval]
def exc (p : Par) (i : Fin 6) := (p.block i).erase (z0 p)
def skip (p : Par) (j : p.Z) := univ.filter (fun i => j ∈ exc p i)
def boost (p : Par) (i : Fin 6) := if i=1 then Par.cut (n:=2*p.h+7) (2*p.h-6) else p.boost i
theorem skip_eq (p : Par) (j : p.Z) : skip p j = if j = z0 p then ∅ else p.skip j := by
  ext i
  simp [skip,exc,Par.skip]
  split <;> simp_all
theorem ex_size (p : Par) (i : Fin 6) : (exc p i).card = if i.val < 2 then p.h-1 else p.h := by
  have t := p.high
  by_cases lt : i.val < 2
  · have m : z0 p ∈ p.block i := by simp [Par.block,lt,zval];omega
    simp [exc,card_erase_of_mem m,lt]
  have no : z0 p ∉ p.block i := by
    unfold Par.block
    split_ifs <;> simp [zval] <;> omega
  simp [exc,erase_eq_of_notMem no,lt]
theorem boost_size (p : Par) (i : Fin 6) : (boost p i).card =
    if i = 1 then 2*p.h-6 else if i.val < 2 then 2*p.h-5 else p.h+1 := by
  unfold boost
  split
  · apply Par.cut_size;omega
  exact p.sizeBoost _
/- d = copy of r, c = copy of t, o = the common neighbour of the core. -/
inductive V (p : Par) where
  | x | y | o | leaf
  | a (i : Fin p.m)
  | w (i : p.W)
  | r (i : Fin 6)
  | d (i : Fin 6)
  | t (i : p.T)
  | c (i : p.T)
  | z (i : p.Z)
  | l (i : p.L)
deriving DecidableEq

namespace V
variable {p : Par}

def A (p : Par) : Finset (V p) := univ.image a
def W (p : Par) : Finset (V p) := univ.image w
def R (p : Par) : Finset (V p) := univ.image r
def D (p : Par) : Finset (V p) := univ.image d
def T (p : Par) : Finset (V p) := univ.image t
def C (p : Par) : Finset (V p) := univ.image c
def Z (p : Par) : Finset (V p) := univ.image z
def L (p : Par) : Finset (V p) := univ.image l

instance (p : Par) : Fintype (V p) where
  elems := insert x (insert y (insert o (insert leaf (A p ∪ W p ∪ R p ∪ D p ∪ T p ∪ C p ∪ Z p ∪ L p))))
  complete := by intro v; cases v <;> simp [A,W,R,D,T,C,Z,L]

@[simp] theorem sizeA (p : Par) : (A p).card = p.m := by
  rw [A,card_image_of_injective _ (fun _ _ h => a.inj h),card_fin]
@[simp] theorem sizeW (p : Par) : (W p).card = p.m-p.h := by
  rw [W,card_image_of_injective _ (fun _ _ h => w.inj h),card_fin]
@[simp] theorem sizeR (p : Par) : (R p).card = 6 := by
  rw [R,card_image_of_injective _ (fun _ _ h => r.inj h),card_fin]
@[simp] theorem sizeD (p : Par) : (D p).card = 6 := by
  rw [D,card_image_of_injective _ (fun _ _ h => d.inj h),card_fin]
@[simp] theorem sizeT (p : Par) : (T p).card = p.h-6 := by
  rw [T,card_image_of_injective _ (fun _ _ h => t.inj h),card_fin]
@[simp] theorem sizeC (p : Par) : (C p).card = p.h-6 := by
  rw [C,card_image_of_injective _ (fun _ _ h => c.inj h),card_fin]
@[simp] theorem sizeZ (p : Par) : (Z p).card = 3*p.h := by
  rw [Z,card_image_of_injective _ (fun _ _ h => z.inj h),card_fin]
@[simp] theorem sizeL (p : Par) : (L p).card = 2*p.h+7 := by
  rw [L,card_image_of_injective _ (fun _ _ h => l.inj h),card_fin]

theorem order (p : Par) : Fintype.card (V p) = 2*(p.m+1)+ (6*p.h+9) := by
  change (insert x (insert y (insert o (insert leaf (A p ∪ W p ∪ R p ∪ D p ∪ T p ∪ C p ∪ Z p ∪ L p))))).card = _
  repeat rw [card_insert_of_notMem (by simp [A,W,R,D,T,C,Z,L])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,W,R,D,T,C,Z,L])]
  simp only [sizeA,sizeW,sizeR,sizeD,sizeT,sizeC,sizeZ,sizeL]
  have := p.room
  have := p.high
  omega

def nbr (e : Bool) : V p → Finset (V p)
  | x => insert leaf (insert y (A p ∪ D p ∪ T p ∪ C p ∪ L p))
  | leaf => {x}
  | y => insert x (W p ∪ R p ∪ Z p ∪ (if e then {a (a0 p)} else ∅))
  | o => W p ∪ R p ∪ D p ∪ T p ∪ C p
  | a i => insert x (insert (z (p.box i)) ((A p).erase (a i))) ∪ (if i = a0 p then T p ∪ (if e then {y} else ∅) else ∅)
  | w i => insert y (insert o ((W p).erase (w i) ∪ R p ∪ D p ∪ T p ∪ C p ∪ Z p))
  | r i => insert y (insert o (W p ∪ (R p).erase (r i) ∪ (D p).erase (d i) ∪
      (if i = 0 then ∅ else T p) ∪ (if i = 1 then ∅ else C p) ∪
      (univ \ exc p i).image z ∪ (boost p i).image l))
  | d i => insert x (insert o (W p ∪ (R p).erase (r i) ∪ (D p).erase (d i) ∪
      T p ∪ C p ∪ (exc p i).image z))
  | t i => insert (a (a0 p)) (insert x (insert o (W p ∪ (R p).erase (r 0) ∪ D p ∪
      (T p).erase (t i) ∪ (C p).erase (c i) ∪ p.useMain.image z)))
  | c i => insert x (insert o (W p ∪ (R p).erase (r 1) ∪ D p ∪
      (T p).erase (t i) ∪ (univ \ p.useMain).image z))
  | z j => insert y (W p ∪ (univ \ skip p j).image r ∪ (skip p j).image d ∪
      (if j ∈ p.useMain then T p else C p) ∪ (p.group j).image a)
  | l j => insert x ((univ.filter fun i => j ∈ boost p i).image r)

variable {e : Bool}
theorem simple (v : V p) : v ∉ nbr e v := by
  cases v <;> simp [nbr,A,W,R,D,T,C,Z,L] <;> split_ifs <;> simp

theorem undirected (v u : V p) : u ∈ nbr e v → v ∈ nbr e u := by
  cases v <;> cases u <;>
    simp [nbr,A,W,R,D,T,C,Z,L,Par.group,skip,eq_comm] <;>
    split_ifs <;> simp_all

def g (p : Par) (e : Bool) : Graph (V p) := ⟨nbr e,simple,undirected⟩

end V
end EarlyColors.Paired
