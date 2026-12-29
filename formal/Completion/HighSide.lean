module
public import Completion.HighTable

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

structure Sides (G : Graph V) (f : V → Fin k) (x y : V)
    (A : Finset (Fin k)) (P Q : Fin k → V) : Prop where
  low : ∀ t ∈ A, P t ∈ G.N x ∧ f (P t) = t
  high : ∀ t ∈ A, Q t ∈ G.N y ∧ f (Q t) = t
  diff : ∀ t ∈ A, P t ≠ Q t
  both : ∀ t ∈ A, ∀ z, f z = t → z = P t ∨ z = Q t

noncomputable def charged (G : Graph V) (f : V → Fin k) (A : Finset (Fin k))
    (W P : Fin k → V) (t : Fin k) :=
  A.filter (fun j => Full G f (P t) ∧ Twice G f (P t) (f (W j)))

noncomputable def against (G : Graph V) (f : V → Fin k) (A : Finset (Fin k))
    (W P : Fin k → V) (j : Fin k) :=
  A.filter (fun t => j ∈ charged G f A W P t)

noncomputable def irregular (G : Graph V) (f : V → Fin k) (A : Finset (Fin k))
    (W B P : Fin k → V) (j : Fin k) :=
  (dense G f j ∪ targets G f (B j)) ∪ against G f A W P j
variable {P Q : Fin k → V}
namespace Sheet
variable (H : Sheet G f x y S T J A W L B)
  (U : Sides G f x y A P Q) (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)

include H D

theorem sides : ∃ P Q, Sides G f x y A P Q := by
  let : Nonempty V := ⟨x⟩
  choose! P hp Q hq h using H.half
  refine ⟨P,Q,fun t m => ⟨hp _ m,(h _ m).1⟩,fun t m => ⟨hq _ m,(h _ m).2⟩,?_,?_⟩
  · exact fun t m e => disjoint_left.mp D.apart (hp _ m) (e.symm ▸ hq t m)
  intro t m
  have ne : Q t ≠ P t := fun e => disjoint_left.mp D.apart (hp _ m) (e ▸ hq t m)
  exact pair_cases (H.node t m).pair.2.le (h _ m).1 (h _ m).2 ne

theorem fresh (m : j ∈ A) (n : t ∈ A) (ne : t ≠ j) (ord : (S j).card ≤ (S t).card) :
    t ∉ (S j).image f ∧ j ∈ (S t).image f := by
  have pj := (H.node _ m).pair.1
  have pt := (H.node _ n).pair.1
  have fr : t ∉ (S j).image f := fun hit =>
    (H.node _ n).lock.fresh ((H.node _ n).first.symm ▸ image_subset_image (D.book.earlier pj pt ord) hit)
  exact ⟨fr,((D.book.tr.ordered j pj t pt ne.symm).resolve_right fun o => fr o.2).2⟩

include F
theorem trial (m : j ∈ A) (n : t ∈ A) (ne : t ≠ j) (ord : (S j).card ≤ (S t).card)
    (et : t ∉ dense G f j) (no : t ∉ targets G f (B j))
    (fp : f p = t) (fq : f q = t) (pq : p ≠ q) (hit : p ∈ G.N (B j)) :
    Arm G f (S (f (L j))) (L j) (B j) t q p ∧ Twice G f p (f (W j)) := by
  have o := H.node _ m
  have a := H.node _ n
  obtain ⟨fr,past⟩ := H.fresh D m n ne ord
  have off : q ∉ G.N (B j) := fun e =>
    no (mem_filter.mpr ⟨mem_univ _,p,hit,q,e,pq,fp,fq⟩)
  have miss : p ∉ G.N (L j) := by
    intro b
    apply et
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h := one_cnt (D.greedy.touch D.book.good a.pair.1 past fq)
    have z := two_cnt (show Twice G f p j from
      ⟨B j,G.symm _ _ hit,L j,G.symm _ _ b,o.diff,o.last,o.first⟩)
    have u := count_two (G:=G) p q (j:=j) fp fq pq
    rw [swap];omega
  have job := H.job _ m
  exact ⟨o.later D.book.good fr ne fq fp pq a.pair.2.le off,
    o.twice D.book.good fr ne fq fp pq a.pair.2.le off miss
      (F.privateFor _ job.1 _ job.2.1).1 (H.clear _ m) job.2.2⟩

include U
theorem orient (m : j ∈ A) (n : t ∈ A) (ne : t ≠ j) (ord : (S j).card ≤ (S t).card)
    (ok : t ∉ irregular G f A W B P j) :
    Arm G f (S (f (L j))) (L j) (B j) t (P t) (Q t) ∧ Twice G f (Q t) (f (W j)) := by
  have et : t ∉ dense G f j := fun e => ok (mem_union_left _ (mem_union_left _ e))
  have no : t ∉ targets G f (B j) := fun e => ok (mem_union_left _ (mem_union_right _ e))
  have o := H.node _ m
  obtain ⟨p,h,fp⟩ := o.full t (by rwa [o.last])
  rcases U.both _ n _ fp with e|e
  · obtain ⟨c,d⟩ := H.trial F D m n ne ord et no (U.low _ n).2 (U.high _ n).2 (U.diff _ n) (e ▸ h)
    exact False.elim (ok (mem_union_right _ (mem_filter.mpr
      ⟨n,mem_filter.mpr ⟨m,c.full,d⟩⟩)))
  exact H.trial F D m n ne ord et no (U.high _ n).2 (U.low _ n).2 (U.diff _ n).symm (e ▸ h)
end Sheet
end EarlyColors.Graph.Growth
