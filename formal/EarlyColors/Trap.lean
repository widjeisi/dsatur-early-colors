module
public import EarlyColors.High

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {k : ℕ}
  {s : Finset V} {f g : V → Fin k} {a b c : Fin k} {u v x y : V}

def Can (G : Graph V) (s : Finset V) (f : V → Fin k) :=
  ∃ g, G.Proper g ∧ ∀ w ∈ s, g w = f w

/-- Prefix using at most a,b from which every optimal continuation still
    needs more than k−3 early moves. The predicate allows no continuation. -/
structure Trap (G : Graph V) (a b : Fin k) (s : Finset V) (f : V → Fin k) : Prop where
  hk : 3 ≤ k
  conn : G.Connected
  no2 : ¬ ∃ p : V → Fin 2, G.Proper p
  ne : a ≠ b
  live : s.Nonempty
  ok : G.Partial s f
  used : ∀ u ∈ s, Within f a b u
  block : ∀ p, G.Proper p → (∀ z ∈ s, p z = f z) → ∀ m, G.Run p s m → ¬ m+3 ≤ k

namespace Trap
variable (T : G.Trap a b s f)
include T

theorem quiet (can : G.Can s f) (v : V) (vo : v ∉ s) : G.sat f s v ≤ 1 := by
  by_contra bad
  obtain ⟨p,hp,eq⟩ := can
  have col (u) (hu : u ∈ s) : Within p a b u := by
    unfold Within; rw [eq u hu]; exact T.used _ hu
  have hi : 2 ≤ G.sat p s v := by rw [sat,seen_same G eq]; unfold sat at bad; omega
  obtain ⟨m,r,bd⟩ := at_two hp col ⟨v,vo,hi⟩
  exact T.block p hp eq m r bd

theorem pick : ∃ v, G.Pick s v := by
  classical
  let m := univ.filter (G.Border s)
  obtain ⟨v,bv⟩ := T.conn s T.live (not_done T.ok T.used T.no2)
  obtain ⟨w,hw,mx⟩ := exists_max_image m G.deg ⟨v,mem_filter.mpr ⟨mem_univ _,bv⟩⟩
  exact ⟨w,(mem_filter.mp hw).2,fun t ht => mx t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem move (can : G.Can s f) (pick : G.Pick s v) :
    ∃ g, G.Trap a b (insert v s) g ∧ ∀ u ∈ s, g u = f u := by
  obtain ⟨out,u,us,e⟩ := pick.1
  obtain ⟨g,ok,col,eq⟩ := step_two T.ne T.ok T.used out (T.quiet can v out)
  refine ⟨g,⟨T.hk,T.conn,T.no2,T.ne,insert_nonempty _ _,ok,col,?_⟩,eq⟩
  intro p hp fix m run lim
  have agree (z) (hz : z ∈ s) := (fix z (mem_insert_of_mem hz)).trans (eq z hz)
  have pos : 1 ≤ G.sat p s v :=
    card_pos.mpr ⟨p u,mem_image.mpr ⟨u,mem_inter.mpr ⟨e,us⟩,rfl⟩⟩
  have choose : G.Choice p s v := by
    refine ⟨out,fun z zo => ?_⟩
    have low : G.sat p s z ≤ 1 := by rw [sat,seen_same G agree]; exact T.quiet can z zo
    refine ⟨low.trans pos,fun same => pick.2 z ⟨zo,?_⟩⟩
    obtain ⟨_,seen⟩ := card_pos.mp (show 0 < (G.seen p s z).card by rw [← sat,same]; exact pos)
    obtain ⟨t,ht,_⟩ := mem_image.mp seen
    exact ⟨t,(mem_inter.mp ht).2,(mem_inter.mp ht).1⟩
  have free : G.price p s v = 0 := by
    by_cases old : p v ∈ s.image p
    · simp [price,old]
    have two := two_card (f := p) (a := a) (b := b) (s := insert v s)
      (fun z hz => by unfold Within; rw [fix z hz]; exact col _ hz)
    rw [image_insert,card_insert_of_notMem old] at two
    have same : G.seen p s v = s.image p :=
      eq_of_subset_of_card_le (image_subset_image inter_subset_right) (by unfold sat at pos; omega)
    simp [price,same]
  exact T.block p hp agree _ (.step choose run) (by omega)

theorem same_seen (can : G.Can s f) (vs : v ∉ s) (us : u ∈ s) (uv : u ∈ G.N v)
    (xs : x ∈ s) (xv : x ∈ G.N v) : f u = f x :=
  card_le_one.mp (T.quiet can v vs) _ (mem_image.mpr ⟨u,mem_inter.mpr ⟨uv,us⟩,rfl⟩)
    _ (mem_image.mpr ⟨x,mem_inter.mpr ⟨xv,xs⟩,rfl⟩)

omit T in
theorem enough {s : Finset V} {f : V → Fin k} (h : G.Trap a b s f)
    (few : (G.leftHigh k s).card + 2 ≤ k) : False := by
  have can : G.Can s f := room h.ok (by have := two_card h.used; omega)
  obtain ⟨v,p⟩ := h.pick
  obtain ⟨g,t,_⟩ := h.move can p
  have sub : G.leftHigh k (insert v s) ⊆ G.leftHigh k s := by
    intro z hz
    obtain ⟨o,hi⟩ := high_mem.mp hz
    exact high_mem.mpr ⟨fun a => o (mem_insert_of_mem a),hi⟩
  have inc := card_insert_of_notMem p.1.1
  have cap := card_le_univ (insert v s)
  exact enough t (by have := card_le_card sub; omega)
termination_by Fintype.card V - s.card
decreasing_by omega

end Trap
end EarlyColors.Graph
