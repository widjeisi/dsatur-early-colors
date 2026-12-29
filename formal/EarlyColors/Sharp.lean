module
public import EarlyColors.Guided
public import EarlyColors.Frame
public import EarlyColors.Intervals

@[expose] public section
namespace EarlyColors.Sharp
open Finset
set_option autoImplicit false

structure P where
  m : ℕ
  two : 2 ≤ m

def P.i (p : P) : Fin p.m := ⟨0,by have := p.two; omega⟩

inductive U (p : P) where
  | x | z
  | a (i : Fin p.m)
  | b (i : Fin p.m)
  | leaf (i : Fin p.m)
  | help (i : Fin 2)
deriving DecidableEq
namespace U
variable {p : P}
def A (p : P) : Finset (U p) := univ.image a
def B (p : P) : Finset (U p) := univ.image b
def L (p : P) : Finset (U p) := univ.image leaf
def H (p : P) : Finset (U p) := univ.image help
def y (p : P) : U p := b p.i
def R (p : P) := (B p).erase (y p)

instance (p : P) : Fintype (U p) where
  elems := insert x (insert z (((A p ∪ B p) ∪ L p) ∪ H p))
  complete := by rintro (_|_|i|i|i|i) <;> simp [A,B,L,H]

@[simp] theorem cardA (p : P) : (A p).card = p.m := by
  rw [A,card_image_of_injective _ (fun _ _ h => a.inj h),card_fin]
@[simp] theorem cardB (p : P) : (B p).card = p.m := by
  rw [B,card_image_of_injective _ (fun _ _ h => b.inj h),card_fin]
@[simp] theorem cardL (p : P) : (L p).card = p.m := by
  rw [L,card_image_of_injective _ (fun _ _ h => leaf.inj h),card_fin]
@[simp] theorem cardH (p : P) : (H p).card = 2 := by
  rw [H,card_image_of_injective _ (fun _ _ h => help.inj h),card_fin]

theorem yB (p : P) : y p ∈ B p := by simp [y,B]
@[simp] theorem cardR (p : P) : (R p).card = p.m-1 := by
  rw [R,card_erase_of_mem (yB p),cardB]

theorem order (p : P) : Fintype.card (U p) = 3*p.m+4 := by
  change (insert x (insert z (((A p ∪ B p) ∪ L p) ∪ H p))).card = _
  rw [card_insert_of_notMem (by simp [A,B,L,H]),card_insert_of_notMem (by simp [A,B,L,H])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,B,L,H])]
  simp only [cardA,cardB,cardL,cardH]
  omega

def nbr : U p → Finset (U p)
  | x => insert (y p) (A p ∪ L p)
  | z => A p ∪ R p
  | a i => insert x (insert z ((A p).erase (a i)))
  | b i => insert (if i = p.i then x else z) (((B p).erase (b i)) ∪ H p)
  | leaf _ => {x}
  | help _ => B p

theorem simple (v : U p) : v ∉ nbr v := by
  cases v <;> simp [nbr,R,A,B,L,H,y]; split_ifs <;> simp_all

theorem sym (v w : U p) : w ∈ nbr v → v ∈ nbr w := by
  cases v <;> cases w <;> simp [nbr,R,A,B,L,H,y] <;>
    (try split_ifs) <;> (try simp_all) <;> grind

def g (p : P) : Graph (U p) := ⟨nbr,simple,sym⟩
def paint : U p → Fin (p.m+1)
  | x | z | help _ => 0
  | a i | b i => i.succ
  | leaf _ => p.i.succ

theorem proper (p : P) : (g p).Proper paint := by
  change ∀ v : U p, ∀ w ∈ nbr v, paint w ≠ paint v
  intro v w
  cases v <;> cases w <;> simp [nbr,R,A,B,L,H,y,paint] <;>
    (try split_ifs) <;> (try simp_all) <;> (first | omega | grind)

theorem degX (p : P) : (g p).deg x = 2*p.m+1 := by
  change (nbr (x : U p)).card = _
  rw [nbr,card_insert_of_notMem (by simp [A,L,y]),
      card_union_of_disjoint (by simp [disjoint_left,A,L]),cardA,cardL]
  omega

theorem degZ (p : P) : (g p).deg z = 2*p.m-1 := by
  change (nbr (z : U p)).card = _
  rw [nbr,card_union_of_disjoint (by simp [disjoint_left,A,R,B]),cardA,cardR]
  have := p.two; omega

theorem degA (i : Fin p.m) : (g p).deg (a i) = p.m+1 := by
  change (nbr (a i)).card = _
  rw [nbr,card_insert_of_notMem (by simp [A]),card_insert_of_notMem (by simp [A]),
      card_erase_of_mem (by simp [A]),cardA]
  have := p.two; omega

theorem degB (i : Fin p.m) : (g p).deg (b i) = p.m+2 := by
  change (nbr (b i)).card = _
  rw [nbr,card_insert_of_notMem (by split <;> simp [B,H]),
    card_union_of_disjoint (by simp [disjoint_left,B,H]),
    card_erase_of_mem (by simp [B]),cardB,cardH]
  have := p.two; omega

theorem degL (i : Fin p.m) : (g p).deg (leaf i) = 1 := card_singleton _
theorem degH (i : Fin 2) : (g p).deg (help i) = p.m := cardB _

theorem ca (p : P) : (g p).Clique (A p) := by
  intro v hv w hw ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  change a j ∈ nbr (a i)
  simp [nbr,A,Ne.symm ne]

theorem cb (p : P) : (g p).Clique (B p) := by
  intro v hv w hw ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  change b j ∈ nbr (b i)
  simp [nbr,B,Ne.symm ne]

theorem xa (p : P) : A p ⊆ (g p).N x := by
  intro w hw
  exact mem_insert_of_mem (mem_union_left _ hw)

theorem clx (p : P) : (g p).Clique (insert x (A p)) := by
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl|h
  · rcases mem_insert.mp hv with rfl|h'
    · exact False.elim (ne rfl)
    · exact xa p h'
  · rcases mem_insert.mp hv with rfl|h'
    · exact (g p).symm _ _ (xa p h)
    · exact ca p _ h _ h' ne

theorem lower {c : ℕ} {f : U p → Fin c} (hf : (g p).Proper f) :
    p.m + 1 ≤ c := by
  have e := (g p).clique_bound hf (clx p)
  rwa [card_insert_of_notMem (by simp [A]),cardA] at e

theorem blocked {f : U p → Fin (p.m+1)} (hf : (g p).Proper f) :
    f x ∉ (B p).image f := by
  apply Graph.exclude hf (ca p) (cb p) (by simp) (by simp) (xa p)
  right
  intro u hu
  by_cases e : u = y p
  · exact ⟨x,xa p,mem_insert.mpr (.inl e)⟩
  exact ⟨z,subset_union_left,mem_union_right _ (mem_erase.mpr ⟨e,hu⟩)⟩

theorem frame (p : P) : (g p).Frame x (y p) (B p) := by
  have m2 := p.two
  refine ⟨by simp [B],yB p,mem_insert_self _ _,cb p,?_,?_,?_,?_,?_⟩
  · intro u ne
    rw [degX]
    cases u with
    | x => exact False.elim (ne rfl)
    | z => rw [degZ]; omega
    | a i => rw [degA]; omega
    | b i => rw [degB]; omega
    | leaf i => rw [degL]; omega
    | help i => rw [degH]; omega
  · intro u hu ne
    change u ∈ nbr (x : U p) at hu
    rw [y,degB]
    cases u <;> simp [nbr,A,L,y] at hu ne
    all_goals first | rw [degA]; omega | rw [degL]; omega | grind
  · intro u
    change x ∈ nbr u → y p ∉ nbr u
    cases u <;> simp [nbr,R,A,B,L,H,y]; split_ifs <;> simp_all
  · intro r hr ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    change x ∉ nbr (b i)
    have e : i ≠ p.i := fun hi => ne (by rw [hi]; rfl)
    simp [nbr,e,B,H]
  · intro r hr ne u nope nx hit
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    rw [degB]
    cases u with
    | x => exact False.elim (nx rfl)
    | z =>
      change x ∈ nbr (z : U p) ∨ y p ∈ nbr (z : U p) at hit
      simp [nbr,R,A,B,y] at hit
    | a j => rw [degA]; omega
    | b j => simp [B] at nope
    | leaf j => rw [degL]; omega
    | help j => rw [degH]; omega

end U
end EarlyColors.Sharp
