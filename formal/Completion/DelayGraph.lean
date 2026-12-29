module
public import Completion.SyncSuffix
@[expose] public section
namespace EarlyColors.Delay
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 4200000

structure Par where
  m : ℕ
  r : ℕ
  small : Bool
  low : 4 ≤ m
  pos : 1 ≤ r
  early : small → r = 1

def Par.h (p : Par) := if p.small then 3 else p.m+p.r+8

inductive V (p : Par) where
  | x | z | t | q
  | a (i : Fin p.m)
  | u (i : Fin p.m)
  | y (i : Fin p.r)
  | w (i : Fin p.h)
  | l (i : Fin (p.m+12))
  | o (i : Fin 3)
  | leaf (i : Fin (p.r+4))
deriving DecidableEq

namespace V
variable {p : Par} {e : Bool}

def A (p : Par) : Finset (V p) := univ.image a
def U (p : Par) : Finset (V p) := univ.image u
def Y (p : Par) : Finset (V p) := univ.image y
def W (p : Par) : Finset (V p) := univ.image w
def L (p : Par) : Finset (V p) := univ.image l
def O (p : Par) : Finset (V p) := univ.image o
def J (p : Par) : Finset (V p) := univ.image leaf
instance (p : Par) : Fintype (V p) where
  elems := insert x (insert z (insert t (insert q (A p ∪ U p ∪ Y p ∪ W p ∪ L p ∪ O p ∪ J p))))
  complete := by intro v; cases v <;> simp [A,U,Y,W,L,O,J]

def nbr (e : Bool) : V p → Finset (V p)
  | x => insert q (A p ∪ Y p ∪ L p ∪ (if e then {t} else ∅))
  | z => insert q (insert t (A p ∪ U p))
  | t => insert z (A p ∪ U p ∪ J p ∪ (if e then {x} else ∅))
  | q => insert z (insert x (A p))
  | a i => insert q (insert x (insert z (insert t ((A p).erase (a i)))))
  | u i => insert z (insert t ((U p).erase (u i) ∪ Y p ∪ O p))
  | y _ => insert x (U p ∪ W p)
  | w _ => Y p
  | l _ => {x}
  | o _ => U p
  | leaf _ => {t}

theorem simple (v : V p) : v ∉ nbr e v := by
  cases e <;> cases v <;> simp [nbr,A,U,Y,W,L,O,J]

theorem undirected (v b : V p) : b ∈ nbr e v → v ∈ nbr e b := by
  cases v <;> cases b <;> simp [nbr,A,U,Y,W,L,O,J,eq_comm] <;> split <;> simp_all

def g (p : Par) (e : Bool) : Graph (V p) := ⟨nbr e,simple,undirected⟩

theorem add (p : Par) : Sync.Added (g p false) (g p true) x t := by
  refine ⟨by simp,by change x ∉ nbr false (t : V p); simp [nbr,A,U,J],?_⟩
  intro v b
  change b ∈ nbr true v ↔ b ∈ nbr false v ∨ _
  cases v <;> simp [nbr] <;> tauto

def n0 (p : Par) : Fin p.m := ⟨0,by have := p.low;omega⟩
def r0 (p : Par) : Fin p.r := ⟨0,p.pos⟩
theorem connected (p : Par) (s : Finset (V p)) (hs : s.Nonempty) (ne : s ≠ univ) :
    ∃ u ∈ s, ∃ v ∈ (g p false).N u, v ∉ s := by
  by_contra no
  have next {u v : V p} (h : v ∈ nbr false u) : u ∈ s ↔ v ∈ s :=
    ⟨fun a => by by_contra b; exact no ⟨u,a,v,h,b⟩,
     fun a => by by_contra b; exact no ⟨v,a,u,undirected _ _ h,b⟩⟩
  have eq (v : V p) : v ∈ s ↔ x ∈ s := by
    have qx : q ∈ s ↔ x ∈ s := next (by simp [nbr])
    have zx : z ∈ s ↔ x ∈ s := Iff.trans (next (v:=q) (by simp [nbr])) qx
    have tx : t ∈ s ↔ x ∈ s := Iff.trans (next (v:=z) (by simp [nbr])) zx
    cases v with
    | x => rfl
    | q => exact qx
    | z => exact zx
    | t => exact tx
    | a _ => exact next (by simp [nbr])
    | u _ => exact (next (v:=z) (by simp [nbr])).trans zx
    | y _ => exact next (by simp [nbr])
    | w _ => exact (next (v:=y (r0 p)) (by simp [nbr,Y])).trans (next (by simp [nbr]))
    | o _ => exact (next (v:=u (n0 p)) (by simp [nbr,U])).trans ((next (v:=z) (by simp [nbr])).trans zx)
    | leaf _ => exact (next (v:=t) (by simp [nbr])).trans tx
    | l _ => exact next (by simp [nbr])
  obtain ⟨v,hv⟩ := hs
  exact ne (eq_univ_of_forall fun w => (eq w).mpr ((eq v).mp hv))

@[simp] theorem sizeA (p : Par) : (A p).card = p.m := by
  rw [A,card_image_of_injective _ (fun _ _ h => a.inj h),card_fin]
@[simp] theorem sizeU (p : Par) : (U p).card = p.m := by
  rw [U,card_image_of_injective _ (fun _ _ h => u.inj h),card_fin]
@[simp] theorem sizeY (p : Par) : (Y p).card = p.r := by
  rw [Y,card_image_of_injective _ (fun _ _ h => y.inj h),card_fin]
@[simp] theorem sizeW (p : Par) : (W p).card = p.h := by
  rw [W,card_image_of_injective _ (fun _ _ h => w.inj h),card_fin]
@[simp] theorem sizeL (p : Par) : (L p).card = p.m+12 := by
  rw [L,card_image_of_injective _ (fun _ _ h => l.inj h),card_fin]
@[simp] theorem sizeO (p : Par) : (O p).card = 3 := by
  rw [O,card_image_of_injective _ (fun _ _ h => o.inj h),card_fin]
@[simp] theorem sizeJ (p : Par) : (J p).card = p.r+4 := by
  rw [J,card_image_of_injective _ (fun _ _ h => leaf.inj h),card_fin]
end V
end EarlyColors.Delay
