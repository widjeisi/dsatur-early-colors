module
public import Completion.JoinPattern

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


theorem FourEdges.flip (p : FourEdges G f R w v) : FourEdges G f R v w := by
  obtain ⟨sz,b,a,c,fa,hz,u,fc,n,q,r,h,l⟩ := p
  exact ⟨(swap _ _ _ _).trans sz,G.symm _ _ b,c,a,fc,n,q,fa,hz,u,G.symm _ _ r,l,h⟩

variable {I : Finset V} {Z : Finset (Fin k)}
theorem Joined.totals (H : Joined G f x y I U R Z C Q e)
    (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
    (M : Representatives G f x T J U R) (rich : Rich T J (d+a) a) :
    patternErrors G f R I + 2*I.card^2 ≤
      tripleErrors G f T + 2*I.card*(d+a+a+e+5) := by
  have sub : I ⊆ T := H.left.trans M.sub
  let bad := fun w => T.filter (fun v => ¬ Regular G f w v)
  let out := fun w => I.filter (fun v => Twice G f (R w) (f v))
  let inc := fun w => I.filter (fun v => Twice G f (R v) (f w))
  have row (w) (m : w ∈ I) :
      (I.filter (fun v => ¬ FourEdges G f R w v)).card ≤
        (bad w).card + (out w).card + (inc w).card := by
    have aux : I.filter (fun v => ¬ FourEdges G f R w v) ⊆ bad w ∪ out w ∪ inc w := by
      intro v h
      obtain ⟨n,no⟩ := mem_filter.mp h
      by_contra off
      have good : Regular G f w v := by
        by_contra e
        exact off (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨sub n,e⟩)))
      have a : ¬ Twice G f (R w) (f v) := fun e =>
        off (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨n,e⟩)))
      have b : ¬ Twice G f (R v) (f w) := fun e => off (mem_union_right _ (mem_filter.mpr ⟨n,e⟩))
      rcases D.book.tr.ordered _ (F.nonroot (sub m)) _ (F.nonroot (sub n))
          (fun e => good.1 (F.injective (sub m) (sub n) e)) with z|z
      · exact no (H.pattern F D M rich m n good a b z.2)
      have rev : Regular G f v w :=
        ⟨good.1.symm,good.2.2.1,good.2.1,(swap _ _ _ _).trans good.2.2.2⟩
      exact no (H.pattern F D M rich n m rev b a z.2).flip
    exact (card_le_card aux).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have left : (∑ w ∈ I, (bad w).card) ≤ tripleErrors G f T :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have rev : (∑ w ∈ I, (inc w).card) = ∑ w ∈ I, (out w).card :=
    flipFilter I I (fun w v => Twice G f (R v) (f w))
  have z := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,rev] at z
  have q := sum_le_sum fun w (m : w ∈ I) => H.row F D M m
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at q
  unfold patternErrors
  unfold out at *
  linarith

theorem Joined.merge (H : Joined G f x y I U R Z C Q e)
    (M : Representatives G f x T J U R) (p : TopPairs G f x y S C P Q) :
    G.Clique (I.image R ∪ Z.image Q) ∧ (I.image R).card = I.card ∧
    (Z.image Q).card = Z.card ∧ I.image R ⊆ G.N x ∧ Z.image Q ⊆ G.N y ∧
    (∀ w ∈ I, (C.filter fun i => Q i ∉ G.N (R w)).card ≤ C.card-Z.card) := by
  have h : Set.InjOn Q Z := fun i m j n eq =>
    (p.high _ (H.right m)).2.symm.trans ((congrArg f eq).trans (p.high _ (H.right n)).2)
  refine ⟨?_,card_image_of_injOn (M.injective.mono (show (I:Set V) ⊆ U from fun _ m => H.left m)),
    card_image_of_injOn h,?_,?_,?_⟩
  · intro a b c d ne
    rcases mem_union.mp b with b|b <;> rcases mem_union.mp d with d|d
    · exact M.clique _ (image_subset_image H.left b) _ (image_subset_image H.left d) ne
    · obtain ⟨w,m,rfl⟩ := mem_image.mp b
      obtain ⟨j,n,rfl⟩ := mem_image.mp d
      exact H.through w m j n
    · obtain ⟨j,n,rfl⟩ := mem_image.mp b
      obtain ⟨w,m,rfl⟩ := mem_image.mp d
      exact G.symm _ _ (H.through w m j n)
    obtain ⟨i,n,rfl⟩ := mem_image.mp b
    obtain ⟨j,m,rfl⟩ := mem_image.mp d
    exact p.joined _ (H.right n) _ (H.right m) (fun e => ne (congrArg Q e))
  · intro v m
    obtain ⟨w,n,rfl⟩ := mem_image.mp m
    exact M.location _ (H.left n)
  · intro v m
    obtain ⟨i,n,rfl⟩ := mem_image.mp m
    exact (p.high _ (H.right n)).1
  intro w m
  rw [←card_sdiff_of_subset H.right]
  exact card_le_card fun i t => mem_sdiff.mpr ⟨(mem_filter.mp t).1,
    fun n => (mem_filter.mp t).2 (H.through w m i n)⟩
end EarlyColors.Graph.Growth
