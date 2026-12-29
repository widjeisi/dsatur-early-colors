module
public import Completion.PairPrivate

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1250000
namespace Book
variable (B : Book G f s S e)
include B

theorem pairCover (A : Greedy G f s S) (ht : t ∉ s.image f)
    (sm : (cls f t).card ≤ 2) (hi : i ∈ (S t).image f) :
    ∃ U : Finset V, U.card + 2 ≤ edges G f t i ∧ Selects G f s S e i t U := by
  classical
  obtain ⟨_,p,fp,l⟩ := B.tr.node t ht
  obtain ⟨q,fq,pq⟩ := B.another ht fp
  have both := pair_cases sm fp fq pq.symm
  have ti : t ≠ i := fun h => l.fresh (by rw [fp]; exact h.symm ▸ hi)
  let D (x : V) := (G.N x).filter (fun w => f w = i)
  let U := D p ∪ D q
  have member (x z : V) : z ∈ D x ↔ z ∈ G.N x ∧ f z = i := mem_filter
  have whole : ClosedPair G f t i (cls f t) U := by
    refine ⟨ti,fun _ h => mem_cls.mp h,?_,?_⟩
    · intro z h
      rcases mem_union.mp h with m|m <;> exact (mem_filter.mp m).2
    intro x z hx hz adj
    refine ⟨fun _ => ?_,fun _ => mem_cls.mpr hx⟩
    rcases both x hx with rfl|rfl
    · exact mem_union_left _ ((member _ _).mpr ⟨adj,hz⟩)
    exact mem_union_right _ ((member _ _).mpr ⟨adj,hz⟩)
  have all (j) (_ : Wanted G f s S e i t j) (w) (m : Supports G f S i j w) : w ∈ U := by
    obtain ⟨x,hx,fx⟩ := m.2.2.1 t (by rwa [m.1])
    exact (whole.closed _ _ fx m.1 (G.symm _ _ hx)).mp (mem_cls.mpr fx)
  have pop (x) (fx : f x = t) : (D x).Nonempty := by
    obtain ⟨w,h,e⟩ := A.touch B.good ht hi fx
    exact ⟨w,(member _ _).mpr ⟨h,e⟩⟩
  have nn : U.Nonempty := (pop p fp).mono (subset_union_left)
  obtain ⟨a,ma,unused⟩ := B.unused_edge A ht sm hi whole (.inl rfl) nn all
  have incl (j) (u : Wanted G f s S e i t j) (x) (m : Supports G f S i j x) :
      x ∈ U.erase a := mem_erase.mpr ⟨fun z => unused ⟨j,u,z ▸ m⟩,all _ u _ m⟩
  have bound : (D p).card + (D q).card ≤ edges G f t i := count_two p q fp fq pq
  have card : U.card + (D p ∩ D q).card = (D p).card + (D q).card :=
    card_union_add_card_inter _ _
  have ua := card_erase_add_one ma
  by_cases hit : (D p ∩ D q).Nonempty
  · have := card_pos.mpr hit
    refine ⟨U.erase a,by omega,?_⟩
    intro j u
    obtain ⟨x,m⟩ := u.1.some B.good
    exact ⟨x,incl _ u _ m,m⟩
  obtain ⟨r,fr,nr⟩ : ∃ r, f r = t ∧ a ∉ D r := by
    by_cases m : a ∈ D p
    · exact ⟨q,fq,fun h => hit ⟨a,mem_inter.mpr ⟨m,h⟩⟩⟩
    exact ⟨p,fp,m⟩
  have one : ClosedPair G f t i {r} (D r) := by
    refine ⟨ti,fun x h => (congrArg f (mem_singleton.mp h)).trans fr,
      fun _ h => (mem_filter.mp h).2,?_⟩
    intro x z hx hz adj
    rw [mem_singleton]
    refine ⟨fun e => (member _ _).mpr ⟨e ▸ adj,hz⟩,?_⟩
    intro m
    have h := (member x z).mpr ⟨adj,hz⟩
    rcases both x hx with e|e <;> rcases both r fr with g|g
    · exact e.trans g.symm
    · exact False.elim (hit ⟨z,mem_inter.mpr ⟨e ▸ h,g ▸ m⟩⟩)
    · exact False.elim (hit ⟨z,mem_inter.mpr ⟨g ▸ m,e ▸ h⟩⟩)
    exact e.trans g.symm
  obtain ⟨b,mb,free⟩ := B.absent_edge A ht sm hi one
    (.inr (fun _ h _ g => (mem_singleton.mp h).trans (mem_singleton.mp g).symm)) (pop r fr)
  have bu : b ∈ U := by
    rcases both r fr with h|h
    · exact mem_union_left _ (h ▸ mb)
    exact mem_union_right _ (h ▸ mb)
  have bn : b ≠ a := fun h => nr (h ▸ mb)
  have := card_erase_add_one (mem_erase.mpr ⟨bn,bu⟩)
  exact ⟨(U.erase a).erase b,by omega,reduced incl free⟩
end Book
end EarlyColors.Graph.Growth
