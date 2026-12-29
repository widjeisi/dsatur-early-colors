module
public import Completion.JoinFinite

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}
variable {A : Finset (Fin k)} {W L B : Fin k → V}
open CoreClique
open scoped Classical
variable {C : Finset (Fin k)} {P Q : Fin k → V} {l b c : Fin k}
  {U : Finset V} {R : V → V}

def FourEdges (G : Graph V) (f : V → Fin k) (R : V → V) (w v : V) :=
  edges G f (f w) (f v) = 4 ∧ R v ∈ G.N (R w) ∧
  ∃ p q, f p = f w ∧ p ≠ w ∧ p ≠ R w ∧ f q = f v ∧ q ≠ v ∧ q ≠ R v ∧
    q ∈ G.N p ∧ q ∈ G.N w ∧ p ∈ G.N v

noncomputable def patternErrors (G : Graph V) (f : V → Fin k) (R : V → V) (I : Finset V) :=
  ∑ w ∈ I, (I.filter fun v => ¬ FourEdges G f R w v).card

variable {I : Finset V} {Z : Finset (Fin k)}
namespace Joined
variable (H : Joined G f x y I U R Z C Q e)
  (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
  (M : Representatives G f x T J U R)
include H M
theorem rr (m : w ∈ I) (n : v ∈ I) (ne : w ≠ v) : R v ∈ G.N (R w) :=
  M.clique _ (mem_image_of_mem _ (H.left m)) _ (mem_image_of_mem _ (H.left n))
    (fun b => ne (M.injective (H.left m) (H.left n) b))

include F D
theorem row (m : w ∈ I) :
    (I.filter (fun v => Twice G f (R w) (f v))).card + I.card ≤ d+a+a+e+5 := by
  let L := (paired f x y).filter (Touch G f (R w))
  let E := I.filter (fun v => Twice G f (R w) (f v))
  have cover : I ⊆ T := H.left.trans M.sub
  have inj : Set.InjOn f I := F.injective.mono (show (↑I : Set V) ⊆ T from fun _ r => cover r)
  have dis : Disjoint L (I.image f) := by
    apply disjoint_left.mpr
    intro j n h
    obtain ⟨z,b,rfl⟩ := mem_image.mp h
    exact F.neq (cover b) (paired_iff.mp (mem_filter.mp n).1) rfl
  have part : L.card ≤ ∑ j ∈ L, cnt G f (R w) j := by
    simpa using sum_le_sum (fun j (h : j ∈ L) => one_cnt (mem_filter.mp h).2)
  have h (v) (n : v ∈ I) : 1+(if Twice G f (R w) (f v) then 1 else 0) ≤
      cnt G f (R w) (f v) + (if v = w then 1 else 0) := by
    split
    · rename_i a
      have := two_cnt a
      omega
    split
    · omega
    rename_i ne
    exact one_cnt (show Touch G f (R w) (f v) from
      ⟨R v,H.rr M m n (Ne.symm ne),(M.valid v (H.left n)).2.1⟩)
  have c := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,countFlag,countFlag,filter_eq' _ w,ite_eq_left m,
    card_singleton,mul_one,mul_one,sum_const,smul_eq_mul,mul_one] at c
  have s := sum_le_sum_of_subset_of_nonneg (f:=cnt G f (R w)) (subset_univ (L ∪ I.image f))
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_union dis,sum_image inj,sum_cnt] at s
  have := D.low _ (M.location _ (H.left m))
  have := D.many_pairs
  have lm : (paired f x y).card ≤ L.card+e := H.reaches w m
  omega

theorem pattern (rich : Rich T J (d+a) a) (m : w ∈ I) (n : v ∈ I)
    (good : Regular G f w v) (off : ¬ Twice G f (R w) (f v))
    (back : ¬ Twice G f (R v) (f w)) (old : f w ∈ (S (f v)).image f) :
    FourEdges G f R w v := by
  obtain ⟨ne,sw,sv,count⟩ := good
  have l := H.left m
  have r := H.left n
  have b := M.sub l
  have c := M.sub r
  have hit := H.rr M m n ne
  have rw := M.valid w l
  have rv := M.valid v r
  obtain ⟨absent,⟨q,adj,fq,_,tw⟩,_⟩ := F.links D rich b c ne sw sv old
  have nq : q ≠ R v := fun h =>
    back ⟨w,G.symm _ _ (h ▸ adj),R w,G.symm _ _ hit,rw.1.symm,rfl,rw.2.1⟩
  have only : ∀ z ∈ G.N q, f z = f w → z ≠ R w :=
    fun z e a d => off ⟨q,G.symm _ _ (d ▸ e),R v,hit,nq,fq,rv.2.1⟩
  obtain ⟨z,hz,t,ht,zt,fz,ft⟩ := tw
  have find : ∃ p ∈ G.N q, f p = f w ∧ p ≠ w := by
    by_cases e : z = w
    · exact ⟨t,ht,ft,fun u => zt (e.trans u.symm)⟩
    exact ⟨z,hz,fz,e⟩
  obtain ⟨p,ap,fp,pw⟩ := find
  have pr := only _ ap fp
  obtain ⟨a,ha,fa⟩ := (F.touch _ c).2.1 (f w) (fun h => ne (F.injective b c h))
  have aw : a ≠ w := fun d => absent (G.symm _ _ (d ▸ ha))
  have ar : a ≠ R w := fun d =>
    off ⟨v,G.symm _ _ (d ▸ ha),R v,hit,rv.1.symm,rfl,rv.2.1⟩
  have eq : p = a := by
    by_contra bad
    have sub : ({p,a,w,R w} : Finset V) ⊆ cls f (f w) :=
      insert_subset (mem_cls.mpr fp) (insert_subset (mem_cls.mpr fa)
        (insert_subset (mem_cls.mpr rfl) (singleton_subset_iff.mpr (mem_cls.mpr rw.2.1))))
    have s := card_le_card sub
    rw [F.size b] at s
    simp [pw,pr,aw,ar,bad,rw.1.symm] at s
  exact ⟨count,hit,p,q,fp,pw,pr,fq,fun e => absent (e ▸ adj),nq,G.symm _ _ ap,adj,eq.symm ▸ ha⟩
end Joined
end EarlyColors.Graph.Growth
