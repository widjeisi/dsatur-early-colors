module
public import Completion.ClipThin

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

open scoped Classical
structure Representatives (G : Graph V) (f : V → Fin k) (x : V)
    (T : Finset V) (J : V → Finset (Fin k)) (U : Finset V) (r : V → V) : Prop where
  sub : U ⊆ T
  valid : ∀ w ∈ U, ReprFor G f J w (r w)
  location : ∀ w ∈ U, r w ∈ G.N x
  injective : Set.InjOn r U
  clique : G.Clique (U.image r)
  agrees : ∀ w ∈ U, ∀ j ∈ J w, edges G f (f w) j = 3 →
    Touch G f (r w) j ∧ (∀ v, f v = f w → v ≠ w → Touch G f v j → v = r w)

noncomputable def radius (G : Graph V) (f : V → Fin k) (x y : V) (T : Finset V) :=
  Nat.sqrt (pairErrors G f x y T + tripleErrors G f T) + 1

namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F
include D

theorem forced (R : Rich T J (d+a) a)
    (chi : ∀ c, ∀ p : V → Fin c, G.Proper p → k ≤ c)
    (small : radius G f x y T ≤ 3*(d+a)/4) :
    ∃ U r, Representatives G f x T J U r ∧ T.card ≤ U.card+4*radius G f x y T := by
  let b := radius G f x y T
  have lt : pairErrors G f x y T + tripleErrors G f T < b^2 := by
    rw [pow_two];exact Nat.lt_succ_sqrt _
  let B := T.filter (fun w => ∃ r, ReprFor G f J w r)
  have sub : B ⊆ T := filter_subset _ _
  have bound : T.card ≤ B.card + b := by
    have s := F.lost D R b small (by omega)
    have diff : T \ B ⊆ T.filter (fun w => ¬ ∃ r, ReprFor G f J w r) := by
      intro w h
      obtain ⟨p,q⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨p,fun u => q (mem_filter.mpr ⟨p,u⟩)⟩
    have := (card_le_card diff).trans s
    rw [card_sdiff_of_subset sub] at this
    omega
  obtain ⟨P,p,ac,card⟩ := F.retain D R chi sub (fun w m => (mem_filter.mp m).2) b (by omega)
  let M := P.filter (Several (ReprFor G f J))
  let U := P \ M
  have toP : U ⊆ P := sdiff_subset
  have toB : U ⊆ B := toP.trans p
  have toT := toB.trans sub
  have loss : M.card ≤ b := by
    have e : M.card^2 ≤ tripleErrors G f T := F.multi_bound (p.trans sub) ac
    by_contra! bad
    have := Nat.pow_le_pow_left bad.le 2
    omega
  let r := fun w => if h : w ∈ B then (show ∃ z, ReprFor G f J w z from
    (mem_filter.mp h).2).choose else w
  have keep (w) (m : w ∈ U) : ReprFor G f J w (r w) := by
    have h : w ∈ B := toB m
    simp only [r,dite_eq_left h]
    exact (show ∃ z, ReprFor G f J w z from (mem_filter.mp h).2).choose_spec
  refine ⟨U,r,⟨toT,keep,?_,?_,?_,?_⟩,?_⟩
  · intro w m
    exact (Allocation.single_out D (F.touch _ (toT m)).1 (F.touch _ (toT m)).2.2).2 _
      (keep _ m).2.1 (keep _ m).1
  · intro w m v n eq
    exact F.injective (toT m) (toT n) ((keep _ m).2.1.symm.trans
      ((congrArg f eq).trans (keep _ n).2.1))
  · intro v m z n ne
    obtain ⟨w,mw,rfl⟩ := mem_image.mp m
    obtain ⟨u,nu,rfl⟩ := mem_image.mp n
    exact ac w (toP mw) u (toP nu) (fun h => ne (congrArg r h)) _ (keep w mw) _ (keep u nu)
  · intro w m j hj eq
    obtain ⟨v,g,s⟩ := F.can_keep D (toT m) hj eq
    have same : v = r w := by
      by_contra h
      exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨toP m,v,r w,g,keep w m,h⟩)
    rw [←same]
    refine ⟨s,?_⟩
    intro t ft n tt
    have a := (F.privateFor _ (toT m) _ hj).1
    obtain ⟨a₁,c₁,_,o⟩ := a.node
    obtain ⟨a₂,c₂,ne⟩ := D.book.another a.paid c₁
    obtain ⟨z,_,_,_,e⟩ := edge_direction a.toRequest D.book.good c₁ c₂ ne.symm o
      (a.self D.book.good) eq
    obtain ⟨l,hl,fl⟩ := tt
    obtain ⟨q,hq,fq⟩ := s
    exact (e t ft n l hl fl).1.trans (e v g.2.1 g.1 q hq fq).1.symm
  change T.card ≤ U.card+4*b
  unfold U
  rw [card_sdiff_of_subset (show M ⊆ P from filter_subset _ _)]
  omega
end Family
end EarlyColors.Graph.Growth
