module
public import EarlyColors.Frame
public import Mathlib.Data.Nat.Sqrt

@[expose] public section


/- An explicit family, no oracle for degrees or for the DSATUR trajectory.
   The k-1 clique vertices are sorted by residue modulo s. -/
namespace EarlyColors.Compact
open Finset
set_option autoImplicit false

structure Params where
  m : ℕ
  s : ℕ
  q : ℕ
  m2 : 2 ≤ m
  s2 : 2 ≤ s
  qs : q ≤ s
  sq : s ≤ q+1
  cap : m ≤ s*q

namespace Params
variable (p : Params)
def h := p.q + 2 - p.s
def first : Fin p.m := ⟨0,by have := p.m2; omega⟩
def box (i : Fin p.m) : Fin p.s :=
  ⟨i.val % p.s, Nat.mod_lt _ (by have := p.s2; omega)⟩
def group (j : Fin p.s) := univ.filter (fun i => p.box i = j)

theorem cap_group (j : Fin p.s) : (p.group j).card ≤ p.q := by
  rw [← card_range p.q]
  apply card_le_card_of_injOn (fun i : Fin p.m => i.val / p.s)
  · intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by have := p.s2; omega)).mpr
      (by rw [Nat.mul_comm]; exact i.isLt.trans_le p.cap))
  · intro i hi l hl e
    have eq : i.val % p.s = l.val % p.s :=
      congrArg Fin.val (((mem_filter.mp hi).2).trans ((mem_filter.mp hl).2).symm)
    have ha := Nat.mod_add_div i.val p.s
    have hb := Nat.mod_add_div l.val p.s
    change i.val / p.s = l.val / p.s at e
    rw [eq,e] at ha
    exact Fin.ext (ha.symm.trans hb)
end Params

inductive V (p : Params) where
  | x
  | a (i : Fin p.m)
  | b (i : Fin p.m)
  | z (i : Fin p.s)
  | l (i : Fin p.h)
  | t (i : Fin (p.s-1))
deriving DecidableEq

namespace V
open Params
variable {p : Params}

def A (p : Params) : Finset (V p) := univ.image a
def B (p : Params) : Finset (V p) := univ.image b
def Z (p : Params) : Finset (V p) := univ.image z
def L (p : Params) : Finset (V p) := univ.image l
def T (p : Params) : Finset (V p) := univ.image t
def y (p : Params) : V p := b p.first
def R (p : Params) := (B p).erase (y p)

instance (p : Params) : Fintype (V p) where
  elems := insert x ((((A p ∪ B p) ∪ Z p) ∪ L p) ∪ T p)
  complete := by rintro (_|i|i|i|i|i) <;> simp [A,B,Z,L,T]

@[simp] theorem sizeA (p : Params) : (A p).card = p.m := by
  rw [A,card_image_of_injective _ (fun _ _ e => a.inj e),card_fin]
@[simp] theorem sizeB (p : Params) : (B p).card = p.m := by
  rw [B,card_image_of_injective _ (fun _ _ e => b.inj e),card_fin]
@[simp] theorem sizeZ (p : Params) : (Z p).card = p.s := by
  rw [Z,card_image_of_injective _ (fun _ _ e => z.inj e),card_fin]
@[simp] theorem sizeL (p : Params) : (L p).card = p.h := by
  rw [L,card_image_of_injective _ (fun _ _ e => l.inj e),card_fin]
@[simp] theorem sizeT (p : Params) : (T p).card = p.s-1 := by
  rw [T,card_image_of_injective _ (fun _ _ e => t.inj e),card_fin]

theorem yB (p : Params) : y p ∈ B p := by simp [y,B]
@[simp] theorem sizeR (p : Params) : (R p).card = p.m - 1 := by
  rw [R,card_erase_of_mem (yB p),sizeB]

theorem order (p : Params) : Fintype.card (V p) = 2*(p.m+1)+p.s+p.q := by
  change (insert x ((((A p ∪ B p) ∪ Z p) ∪ L p) ∪ T p)).card = _
  rw [card_insert_of_notMem (by simp [A,B,Z,L,T])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,B,Z,L,T])]
  simp only [sizeA,sizeB,sizeZ,sizeL,sizeT,Params.h]
  have := p.s2
  have := p.sq
  omega

def nbr : V p → Finset (V p)
  | x => insert (y p) ((A p ∪ L p) ∪ T p)
  | a i => insert x (insert (z (p.box i)) ((A p).erase (a i)))
  | b i => if i = p.first then insert x (R p ∪ Z p)
           else (((B p).erase (b i)) ∪ Z p) ∪ L p
  | z j => B p ∪ (p.group j).image a
  | l _ => insert x (R p)
  | t _ => {x}

theorem simple (v : V p) : v ∉ nbr v := by
  cases v <;> simp [nbr,R,A,B,Z,L,T,y]; split <;> simp_all

theorem undirected (v w : V p) : w ∈ nbr v → v ∈ nbr w := by
  cases v <;> cases w <;>
    simp [nbr,R,A,B,Z,L,T,y,Params.group] <;>
    (try split_ifs) <;> (try simp_all) <;> grind

def g (p : Params) : Graph (V p) := ⟨nbr,simple,undirected⟩

theorem degX : (g p).deg x = p.m + p.q + 2 := by
  change (nbr (x : V p)).card = _
  rw [nbr,card_insert_of_notMem (by simp [y,A,L,T]),
      card_union_of_disjoint (by simp [disjoint_left,A,L,T]),
      card_union_of_disjoint (by simp [disjoint_left,A,L])]
  simp only [sizeA,sizeL,sizeT,Params.h]
  have := p.s2
  have := p.sq
  omega

theorem degY : (g p).deg (y p) = p.m + p.s := by
  change (nbr (y p)).card = _
  simp only [y,nbr,ite_true]
  rw [card_insert_of_notMem (by simp [R,B,Z]),
      card_union_of_disjoint (by simp [disjoint_left,R,B,Z])]
  simp only [sizeR,sizeZ]
  have := p.m2
  omega

theorem degA (i : Fin p.m) : (g p).deg (a i) = p.m + 1 := by
  change (nbr (a i)).card = _
  rw [nbr,card_insert_of_notMem (by simp [A]),card_insert_of_notMem (by simp [A]),
      card_erase_of_mem (by simp [A]),sizeA]
  have := p.m2
  omega

theorem degR (i : Fin p.m) (e : i ≠ p.first) :
    (g p).deg (b i) = p.m + p.q + 1 := by
  change (nbr (b i)).card = _
  rw [nbr,ite_eq_right e,card_union_of_disjoint (by simp [disjoint_left,B,Z,L]),
      card_union_of_disjoint (by simp [disjoint_left,B,Z]),
      card_erase_of_mem (by simp [B]),sizeB,sizeZ,sizeL,Params.h]
  have := p.m2
  have := p.sq
  omega

theorem degZ (i : Fin p.s) : (g p).deg (z i) ≤ p.m + p.q := by
  change (nbr (z i)).card ≤ _
  rw [nbr,card_union_of_disjoint (by simp [disjoint_left,B]),sizeB]
  exact Nat.add_le_add_left (card_image_le.trans (p.cap_group i)) _

theorem degL (i : Fin p.h) : (g p).deg (l i) = p.m := by
  change (nbr (l i)).card = _
  rw [nbr,card_insert_of_notMem (by simp [R,B]),sizeR]
  have := p.m2
  omega

theorem degT (i : Fin (p.s-1)) : (g p).deg (t i) = 1 := card_singleton _

def paint : V p → Fin (p.m+1)
  | x | z _ => 0
  | a i | b i => i.succ
  | l _ | t _ => p.first.succ

theorem proper (p : Params) : (g p).Proper paint := by
  change ∀ v : V p, ∀ w ∈ nbr v, paint w ≠ paint v
  intro v w
  cases v <;> cases w <;>
    simp [nbr,R,A,B,Z,L,T,y,Params.group,paint] <;>
    (try split_ifs) <;> (try simp_all) <;> (first | omega | grind)

theorem cliqueA (p : Params) : (g p).Clique (A p) := by
  intro v hv w hw ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  change a j ∈ nbr (a i)
  simp [nbr,A,Ne.symm ne]

theorem cliqueB (p : Params) : (g p).Clique (B p) := by
  intro v hv w hw ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  change b j ∈ nbr (b i)
  have ji : j ≠ i := fun e => ne (by rw [e])
  by_cases e : i = p.first
  · subst i; simp [nbr,R,B,y,ji]
  · simp [nbr,e,B,ji]

theorem xA (p : Params) : A p ⊆ (g p).N x := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  change a i ∈ nbr (x : V p)
  simp [nbr,A]

theorem chi_lower {c : ℕ} {f : V p → Fin c} (hf : (g p).Proper f) :
    p.m+1 ≤ c := by
  have cl : (g p).Clique (insert x (A p)) := by
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl|h
    · rcases mem_insert.mp hv with rfl|h'
      · exact False.elim (ne rfl)
      · exact xA p h'
    · rcases mem_insert.mp hv with rfl|h'
      · exact (g p).symm _ _ (xA p h)
      · exact cliqueA p _ h _ h' ne
  have hc := (g p).clique_bound hf cl
  rwa [card_insert_of_notMem (by simp [A]),sizeA] at hc

theorem blocked {f : V p → Fin (p.m+1)} (hf : (g p).Proper f) :
    f x ∉ (B p).image f := by
  apply Graph.exclude hf (cliqueA p) (cliqueB p) (by simp) (by simp) (xA p)
  left
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  refine ⟨z (p.box i), ?_, ?_⟩
  · change B p ⊆ nbr (z (p.box i))
    rw [nbr]
    exact subset_union_left
  · change a i ∈ nbr (z (p.box i))
    simp [nbr,Params.group]

theorem priority (p : Params) : (g p).Frame x (y p) (B p) := by
  have m2 := p.m2
  have s2 := p.s2
  have sq := p.sq
  refine ⟨by simp [B],yB p,?_,cliqueB p,?_,?_,?_,?_,?_⟩
  · change y p ∈ nbr (x : V p)
    simp [nbr]
  · intro u ne
    rw [degX]
    cases u with
    | x => exact False.elim (ne rfl)
    | a i => rw [degA]; omega
    | b i =>
      by_cases e : i = p.first
      · subst i; change (g p).deg (y p) < _; rw [degY]; omega
      · rw [degR i e]; omega
    | z i => have := degZ i; omega
    | l i => rw [degL]; omega
    | t i => rw [degT]; omega
  · intro u hu ne
    change u ∈ nbr (x : V p) at hu
    rw [degY]
    cases u <;> simp [nbr,A,L,T,y] at hu ne
    all_goals first | rw [degA]; omega | rw [degL]; omega | rw [degT]; omega | grind
  · intro u
    change x ∈ nbr u → y p ∉ nbr u
    cases u <;> simp [nbr,R,A,B,L,T,Z,y]; split_ifs <;> simp_all
  · intro r hr ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    change x ∉ nbr (b i)
    have e : i ≠ p.first := fun hi => ne (by rw [hi]; rfl)
    simp [nbr,e,B,Z,L]
  · intro r hr ne u nope nx _
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    have e : i ≠ p.first := fun hi => ne (by rw [hi]; rfl)
    rw [degR i e]
    cases u with
    | x => exact False.elim (nx rfl)
    | a j => rw [degA]; omega
    | b j => simp [B] at nope
    | z j => have := degZ j; omega
    | l j => rw [degL]; omega
    | t j => rw [degT]; omega

theorem extremal (p : Params) {f : V p → Fin (p.m+1)} (hf : (g p).Proper f)
    {cost : ℕ} (hr : (g p).Run f ∅ cost) : cost + 2 = p.m + 1 :=
  (priority p).exact_budget hf (blocked hf) (by simp) hr

end V
end EarlyColors.Compact
