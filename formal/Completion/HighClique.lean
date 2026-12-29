module
public import Completion.HighCount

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

structure TopPairs (G : Graph V) (f : V → Fin k) (x y : V)
    (S : Fin k → Finset V) (C : Finset (Fin k)) (P Q : Fin k → V) : Prop extends
    Sides G f x y C P Q where
  visits : ∀ j ∈ C, Opening G f {y,x} S j (P j) (Q j)
  joined : ∀ j ∈ C, ∀ t ∈ C, j ≠ t → Q t ∈ G.N (Q j)

variable {P Q : Fin k → V}
namespace Sheet
variable (H : Sheet G f x y S T J A W L B)
  (U : Sides G f x y A P Q) (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)

include H U F D

theorem bulk_clique (big : 8*(d+a+1)+5+2*margin k (d+a) a < A.card) :
    ∃ C ⊆ trimmed G f A W B P (d+a) a,
      (∀ j ∈ C, ∀ t ∈ C, j ≠ t → Q t ∈ G.N (Q j)) ∧
      A.card ≤ C.card+2*margin k (d+a) a+(d+a)+2 := by
  let R := trimmed G f A W B P (d+a) a
  let b := margin k (d+a) a
  have sz : A.card ≤ R.card+b := H.trim_size U F D
  have sub : R ⊆ A := filter_subset _ _
  obtain ⟨j,hj,first⟩ := exists_min_image R (fun i => (S i).card)
    (card_pos.mp (by unfold b at sz;omega))
  let E := insert j (irregular G f A W B P j)
  let Z := R \ E
  have cost : E.card ≤ b+1 := (card_insert_le _ _).trans (Nat.add_le_add_right (mem_filter.mp hj).2 _)
  have low : R.card ≤ Z.card+b+1 := by
    have q : R.card-E.card ≤ Z.card := le_card_sdiff _ _
    omega
  have adj (t) (m : t ∈ Z) :
      Arm G f (S (f (L j))) (L j) (B j) t (P t) (Q t) := by
    obtain ⟨n,off⟩ := mem_sdiff.mp m
    exact (H.orient U F D (sub hj) (sub n) (fun h => off (mem_insert.mpr (.inl h)))
      (first t n) (fun h => off (mem_insert_of_mem h))).1
  have z : Z ⊆ R := sdiff_subset
  have large : 8*(d+a+1)+3 < Z.card := by unfold b at *;omega
  have pool : Pool G f {y,x} S (d+a) (L j) (B j) Z P Q :=
    ⟨D.book,(H.node _ (sub hj)).pivot D.book.good,adj,fun t m => (H.node _ (sub (z m))).pair.1,
      fun t m => (H.node _ (sub (z m))).pair.2.le,large⟩
  obtain ⟨l,hl,order⟩ := exists_min_image Z (fun i => (S i).card) (card_pos.mp (by omega))
  let C := Z \ targets G f (Q l)
  have cz : C ⊆ Z := sdiff_subset
  refine ⟨C,cz.trans z,fun _ m _ n ne => pool.edge hl order (cz m) (cz n) ne (mem_sdiff.mp n).2,?_⟩
  have lim := D.book.few_of_full _ (adj l hl).full
  have : Z.card-(targets G f (Q l)).card ≤ C.card := le_card_sdiff _ _
  unfold b at *
  omega

theorem high (big : 8*(d+a+1)+5+2*margin k (d+a) a < A.card) :
    ∃ C ⊆ A, TopPairs G f x y S C P Q ∧
      (∀ j ∈ C, L j = P j ∧ B j = Q j) ∧
      A.card ≤ C.card+3*margin k (d+a) a+(d+a)+3 := by
  obtain ⟨Z,z,cl,sz⟩ := H.bulk_clique U F D big
  have sub : Z ⊆ A := z.trans (filter_subset _ _)
  let C := Z.filter (fun i => B i = Q i)
  have cz : C ⊆ Z := filter_subset _ _
  have ca := cz.trans sub
  have eq (i) (m : i ∈ C) : L i = P i ∧ B i = Q i := by
    have e := (mem_filter.mp m).2
    have o := H.node _ (ca m)
    exact ⟨(U.both i (ca m) _ o.first).resolve_right (fun h => o.diff (e.trans h.symm)),e⟩
  refine ⟨C,ca,⟨⟨fun _ m => U.low _ (ca m),fun _ m => U.high _ (ca m),
    fun _ m => U.diff _ (ca m),fun _ m => U.both _ (ca m)⟩,?_,
    fun _ m _ n => cl _ (cz m) _ (cz n)⟩,eq,?_⟩
  · intro j m
    rw [←(eq _ m).1,←(eq _ m).2]
    exact H.node _ (ca m)
  by_cases pop : (Z \ C).Nonempty
  swap
  · have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pop)
    rw [card_sdiff_of_subset cz] at this
    omega
  obtain ⟨j,hj,order⟩ := exists_min_image _ (fun i => (S i).card) pop
  have m := (mem_sdiff.mp hj).1
  have off : B j ≠ Q j := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨m,h⟩)
  have bj := (U.both j (sub m) _ (H.node _ (sub m)).last).resolve_right off
  have lj : L j = Q j := (U.both j (sub m) _ (H.node _ (sub m)).first).resolve_left
    (fun h => (H.node _ (sub m)).diff (bj.trans h.symm))
  have bound : Z \ C ⊆ insert j (irregular G f A W B P j) := by
    intro t ht
    by_cases ne : t = j
    · exact mem_insert.mpr (.inl ne)
    apply mem_insert_of_mem
    by_contra no
    have n := (mem_sdiff.mp ht).1
    have ar := (H.orient U F D (sub m) (sub n) ne (order _ ht) no).1
    have q := cl _ m _ n (Ne.symm ne)
    rw [←lj] at q
    have r := (H.node _ (sub m))
    have u := two_cnt (show Twice G f (Q t) j from
      ⟨L j,G.symm _ _ q,B j,G.symm _ _ ar.edge,r.diff.symm,r.first,r.last⟩)
    have a := one_cnt (D.greedy.touch D.book.good (H.node _ (sub n)).pair.1
      (H.fresh D (sub m) (sub n) ne (order _ ht)).2 (U.low _ (sub n)).2)
    have b := count_two (G:=G) (j:=j) (P t) (Q t) (U.low _ (sub n)).2 (U.high _ (sub n)).2
      (U.diff _ (sub n))
    exact no (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by rw [swap];omega⟩)))
  have h := (card_le_card bound).trans (card_insert_le _ _)
  rw [card_sdiff_of_subset cz] at h
  have r := (mem_filter.mp (z m)).2
  omega
end Sheet
end EarlyColors.Graph.Growth
