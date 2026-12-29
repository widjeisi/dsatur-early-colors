module
public import Refined.Shared

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}


def cutoff (e L : ℕ) := 2*(e+2+(L+1)*(5*(e+1)))+e+1
def huge (f : V → Fin k) (L : ℕ) := univ.filter fun i => L+2 < (cls f i).card

def Covers (G : Graph V) (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V)
    (i : Fin k) (n : ℕ) (U : Finset V) :=
  (∀ x ∈ U, Full G f x) ∧ ∀ j, Request G f s S i j → n < (rest f S j).card →
    ∃ w ∈ U, Twice G f w j

variable {L : ℕ}
namespace Book
variable (B : Book G f s S e)
include B

theorem skip (F : FirstUse G f s S i r) (hi : i ∈ large f)
    (le : (cls f i).card ≤ L+2) :
    ∃ w ∈ others f i r, ∀ j, cutoff e L < (rest f S j).card →
      ¬PrivateFor G f s S i w j := by
  classical
  let W := others f i r
  have wc : W.card + 1 = (cls f i).card :=
    card_erase_add_one (mem_cls.mpr F.fr)
  have big := (mem_filter.mp hi).2
  have live : W.Nonempty := card_pos.mp (by omega)
  by_contra! no
  let : Nonempty (Fin k) := ⟨i⟩
  choose! J len ask using no
  obtain ⟨D,bd,T⟩ := B.shared F ask
  have limit : D.card ≤ e+2+(L+1)*(5*(e+1)) :=
    bd.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show W.card ≤ L+1 by omega)) _)
  have c := B.few_doubles r D (B.root_hits T live)
  obtain ⟨last,hl,mx⟩ := exists_max_image W (fun x => (S (J x)).card) live
  have size := len last hl
  have cut : (D ∪ targets G f r).card < (rest f S (J last)).card := by
    have := card_union_le D (targets G f r)
    unfold cutoff at size
    omega
  obtain ⟨t,tm,off⟩ := exists_mem_notMem_of_card_lt_card cut
  have nt := (mem_sdiff.mp tm).2
  have out : t ∉ D := fun a => off (mem_union_left _ a)
  have sparse : ¬ Twice G f r t := fun a =>
    off (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩))
  have late (w) (hw : w ∈ W) : t ∉ (S (J w)).image f := fun h =>
    nt (image_subset_image (B.earlier (ask w hw).paid (ask last hl).paid (mx w hw)) h)
  have ix := (ask last hl).old
  have ti : t ≠ i := fun h => nt (h.symm ▸ ix)
  have ns : t ∉ s.image f := fun h => nt
    (image_subset_image (B.tr.node _ (ask last hl).paid).1 h)
  obtain ⟨_,p,fp,_⟩ := B.tr.node t ns
  obtain ⟨q,fq,ne⟩ := B.another ns fp
  have both (x) (fx : f x = t) : x ∈ G.N r :=
    B.all_hit T out late fx (B.later_touch F.opened
      (fun ht => nt (image_subset_image
        (show S i ⊆ S (J last) from by
          have ne : i ≠ J last := fun h => (ask last hl).fresh (h ▸ ix)
          rcases B.tr.ordered i F.opened _ (ask last hl).paid ne with a|a
          · exact a.1
          exact False.elim (F.lock.fresh (F.fr.symm ▸ image_subset_image a.1 ix))) ht))
        ti (T.test t out).1 fx)
  exact sparse ⟨p,both p fp,q,both q fq,ne,fp,fq⟩

theorem budget (roots : Roots G f s S) (L : ℕ) (i : Fin k) :
    ∃ U : Finset V,
      U.card + 2 ≤ (cls f i).card + (if i ∈ s.image f then 1 else 0) +
        (if i ∈ huge f L then 1 else 0) ∧
      (i ∈ large f → Covers G f s S i (cutoff e L) U) ∧
      (∀ x ∈ U, Full G f x) := by
  classical
  by_cases hi : i ∈ large f
  · let W := (pool G f s S).filter (fun w => f w = i)
    have full (x) (hx : x ∈ W) : Full G f x :=
      (mem_filter.mp (mem_filter.mp hx).1).2.2.1
    have member (j) (R : Request G f s S i j) (x) (p : Supports G f S i j x) :
        x ∈ W := by
      obtain ⟨fx,out,fl,_⟩ := p
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rwa [fx],fl,
        j,R.paid,by rw [fx]; exact R.old,out⟩,fx⟩
    have basic : Covers G f s S i (cutoff e L) W := by
      refine ⟨full,?_⟩
      intro j R _
      obtain ⟨w,p⟩ := R.some B.good
      exact ⟨w,member j R w p,p.2.2.2⟩
    have bd : W.card + 1 ≤ (cls f i).card := B.omit_one i hi
    by_cases fi : i ∈ s.image f
    · exact ⟨W,by simp only [fi,ite_true]; omega,fun _ => basic,full⟩
    by_cases hugeI : i ∈ huge f L
    · exact ⟨W,by simp only [hugeI,ite_true]; omega,fun _ => basic,full⟩
    obtain ⟨r,fr,lr,past⟩ := roots i fi
    have F : FirstUse G f s S i r := ⟨fi,fr,lr,past⟩
    have le : (cls f i).card ≤ L+2 := le_of_not_gt
      (fun h => hugeI (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨w,m,omitW⟩ := B.skip F hi le
    let U := ((others f i r).erase w).filter (Full G f)
    have sz : U.card + 2 ≤ (cls f i).card := by
      have a : U.card ≤ ((others f i r).erase w).card := card_filter_le _ _
      have b : (others f i r).card + 1 = (cls f i).card :=
        card_erase_add_one (mem_cls.mpr fr)
      have c := card_erase_add_one m
      omega
    have done (x) (hx : x ∈ U) : Full G f x := (mem_filter.mp hx).2
    refine ⟨U,by omega,fun _ => ⟨done,?_⟩,done⟩
    intro j R len
    by_contra miss
    refine omitW j len ⟨R,?_⟩
    intro a ha
    by_contra aw
    have h : a ≠ r := fun eq => ha.2.1 (eq.symm ▸ past _ R.paid R.old)
    exact miss ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨aw,other_iff.mpr ⟨h,ha.1⟩⟩,ha.2.2.1⟩,ha.2.2.2⟩
  refine ⟨∅,?_,fun h => False.elim (hi h),by simp⟩
  rw [card_empty]
  split
  · rename_i h
    obtain ⟨x,_,eq⟩ := mem_image.mp h
    have pos : 0 < (cls f i).card := card_pos.mpr ⟨x,mem_cls.mpr eq⟩
    omega
  rename_i n
  have := B.paid_two n
  omega

end Book
end EarlyColors.Graph.Growth

