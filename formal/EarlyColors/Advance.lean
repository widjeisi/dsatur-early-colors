module
public import EarlyColors.Settled

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {k : ℕ}
  {s : Finset V} {f g : V → Fin k} {a b c : Fin k} {u v x y : V}

namespace Position

variable (P : G.Sparse k x) (L : G.Position x a b s f)
include P L

theorem can : G.Can s f := by
  classical
  let t := s ∪ univ.filter (G.Side k x)
  let p (w : V) := if w ∈ s then f w else b
  have inc : s ⊆ t := subset_union_left
  have eq (z) (zs : z ∈ s) : p z = f z := by simp [p,zs]
  have side (z) (zt : z ∈ t) (out : z ∉ s) : G.Side k x z :=
    (mem_filter.mp ((mem_union.mp zt).resolve_left out)).2
  have color (z) (sz : G.Side k x z) : p z = b := by
    by_cases zs : z ∈ s
    · rw [eq _ zs,L.side _ zs sz]
    simp [p,zs]
  have away (z) (zt : z ∈ t) (zo : z ∈ G.outer x) : z ∈ s := by
    by_contra out
    exact (outer_mem.mp zo).2 (side z zt out).1
  have touch (w) (sw : G.Side k x w) (z) (zt : z ∈ t) (e : z ∈ G.N w) : p z ≠ p w := by
    rw [color _ sw]
    by_cases zx : z = x
    · rw [zx,eq x L.start,L.root]; exact L.ne
    have zo := P.neighborhood sw (mem_erase.mpr ⟨zx,e⟩)
    have zs := away _ zt zo
    have reach : G.Reached k x z := ⟨w,sw,e⟩
    have a' := (L.out z zs zo).resolve_right (fun h => h.1 reach)
    rw [eq z zs,a'.2]; exact L.ne
  have full : G.Settled x a b t p := by
    refine ⟨⟨L.ne,?_,inc L.start,(eq _ L.start).trans L.root,?_,fun z _ => color z,?_⟩,
      fun z sz => mem_union_right _ (mem_filter.mpr ⟨mem_univ _,sz⟩)⟩
    · intro w wt z zt e
      by_cases ws : w ∈ s
      · by_cases zs : z ∈ s
        · rw [eq _ zs,eq _ ws]; exact L.ok _ ws _ zs e
        exact (touch z (side z zt zs) w wt (G.symm _ _ e)).symm
      exact touch w (side w wt ws) z zt e
    · intro z zt
      by_cases zs : z ∈ s
      · exact L.high _ zs
      exact (side _ zt zs).2
    intro z zt zo
    have zs := away _ zt zo
    rw [eq _ zs]; exact L.out _ zs zo
  obtain ⟨q,hq,fix⟩ := full.finish P
  exact ⟨q,hq,fun z zs => (fix _ (inc zs)).trans (eq _ zs)⟩

/-- Prefer remaining high neighbors of x to vertices of equal degree outside.
    Prior to their exhaustion, any outside vertex chosen has degree > k. -/
def Priority (G : Graph V) (k : ℕ) (x : V) (s : Finset V) :=
  ∀ z, G.Side k x z → z ∉ s → ∀ w ∈ s, w ∈ G.outer x → k < G.deg w

theorem forced (start : ∃ y ∈ s, G.Side k x y) (priority : Priority G k x s)
    (pick : G.Pick s v) (vo : v ∈ G.outer x)
    (pref : ∀ z, G.Side k x z → z ∉ s → k < G.deg v)
    (r : G.Reached k x v) : ∃ w ∈ s, G.Side k x w ∧ w ∈ G.N v := by
  by_contra nowhere
  obtain ⟨z,sz,zv⟩ := r
  have zo : z ∉ s := fun e => nowhere ⟨z,e,sz,G.symm _ _ zv⟩
  have top := pref z sz zo
  obtain ⟨y,ys,sy⟩ := start
  have miss : v ∉ (G.N y).erase x :=
    fun e => nowhere ⟨y,ys,sy,G.symm _ _ (mem_erase.mp e).2⟩
  have lim := card_le_card (insert_subset vo (P.neighborhood sy))
  rw [card_insert_of_notMem miss,P.many sy] at lim
  have all : (G.outer x).card = k := by have := P.size; omega
  obtain ⟨_,u,us,uv⟩ := pick.1
  have ux : u ≠ x := fun e => (outer_mem.mp vo).2 (G.symm _ _ (e ▸ uv))
  by_cases un : u ∈ G.N x
  · exact nowhere ⟨u,us,⟨un,L.high _ us⟩,uv⟩
  exact P.ind all v u top (priority z sz zo u us (outer_mem.mpr ⟨ux,un⟩)) uv

omit L in
theorem grow {s : Finset V} {f : V → Fin k}
    (h : G.Trap a b s f) (D : G.Position x a b s f)
    (start : ∃ y ∈ s, G.Side k x y) (priority : Priority G k x s) : False := by
  have can := D.can P
  by_cases off : ∀ w ∈ G.leftHigh k s, ¬ G.Border s w
  · obtain ⟨y,ys,sy⟩ := start
    have sub : G.leftHigh k s ⊆ G.outer x := by
      intro v vh
      obtain ⟨o,hi⟩ := high_mem.mp vh
      refine outer_mem.mpr ⟨fun e => o (e.symm ▸ D.start),fun e => ?_⟩
      exact off v vh ⟨o,x,D.start,G.symm _ _ e⟩
    have dj : Disjoint (G.leftHigh k s) ((G.N y).erase x) := by
      rw [disjoint_left]
      intro v vh vy
      exact off v vh ⟨(high_mem.mp vh).1,y,ys,G.symm _ _ (mem_erase.mp vy).2⟩
    have lim := (card_le_card (union_subset sub (P.neighborhood sy))).trans P.size
    rw [card_union_of_disjoint dj,P.many sy] at lim
    exact h.enough (by have := P.hk; omega)
  obtain ⟨w,ww⟩ := not_forall.mp off
  have ⟨wh,wb⟩ : w ∈ G.leftHigh k s ∧ G.Border s w := by grind
  obtain ⟨u,p⟩ := h.pick
  have high := (high_mem.mp wh).2.trans (p.2 w wb)
  have best : ∃ v, G.Pick s v ∧ k ≤ G.deg v ∧
      (v ∈ G.outer x → ∀ z, G.Side k x z → z ∉ s → k < G.deg v) := by
    by_cases tall : k < G.deg u
    · exact ⟨u,p,high,fun _ _ _ _ => tall⟩
    by_cases any : ∃ z, G.Side k x z ∧ z ∉ s
    · obtain ⟨z,sz,zo⟩ := any
      exact ⟨z,⟨⟨zo,x,D.start,G.symm _ _ sz.1⟩,fun t tb =>
        (p.2 t tb).trans ((Nat.le_of_not_gt tall).trans sz.2)⟩,sz.2,
        fun e => False.elim ((outer_mem.mp e).2 sz.1)⟩
    exact ⟨u,p,high,fun _ z sz zo => False.elim (any ⟨z,sz,zo⟩)⟩
  obtain ⟨v,pick,vh,pref⟩ := best
  obtain ⟨q,t,fix⟩ := h.move can pick
  have cv := t.used v (mem_insert_self _ _)
  have diff (z) (zs : z ∈ s) (e : z ∈ G.N v) : f z ≠ q v := by
    rw [← fix z zs]; exact t.ok _ (mem_insert_self _ _) _ (mem_insert_of_mem zs) e
  have next : G.Position x a b (insert v s) q := by
    refine ⟨D.ne,t.ok,mem_insert_of_mem D.start,(fix _ D.start).trans D.root,?_,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|old
      · exact vh
      exact D.high _ old
    · intro z hz sz
      rcases mem_insert.mp hz with e|old
      · subst z
        exact cv.resolve_left (fun eq => diff x D.start (G.symm _ _ sz.1) (D.root.trans eq.symm))
      rw [fix _ old]; exact D.side _ old sz
    intro z hz zo
    rcases mem_insert.mp hz with e|old
    · subst z
      by_cases r : G.Reached k x v
      · obtain ⟨j,js,sj,jv⟩ := D.forced P start priority pick zo (pref zo) r
        exact .inl ⟨r,cv.resolve_right (fun eq => diff j js jv ((D.side _ js sj).trans eq.symm))⟩
      obtain ⟨_,j,js,jv⟩ := pick.1
      have jx : j ≠ x := fun e => (outer_mem.mp zo).2 (G.symm _ _ (e ▸ jv))
      have jn : j ∉ G.N x := fun e => r ⟨j,⟨e,D.high _ js⟩,G.symm _ _ jv⟩
      have jo := outer_mem.mpr ⟨jx,jn⟩
      have jr : G.Reached k x j := by
        by_contra miss
        exact G.loopless _ ((P.only jo zo miss r) ▸ jv)
      have ja := ((D.out j js jo).resolve_right (fun c => c.1 jr)).2
      exact .inr ⟨r,cv.resolve_left (fun eq => diff j js jv (ja.trans eq.symm))⟩
    rw [fix _ old]; exact D.out _ old zo
  have inc := card_insert_of_notMem pick.1.1
  have lim := card_le_univ (insert v s)
  refine grow t next ?_ ?_
  · obtain ⟨y,ys,sy⟩ := start
    exact ⟨y,mem_insert_of_mem ys,sy⟩
  intro z sz zo j js jo
  have out : z ∉ s := fun e => zo (mem_insert_of_mem e)
  rcases mem_insert.mp js with e|old
  · subst j; exact pref jo z sz out
  exact priority z sz out j old jo
termination_by Fintype.card V - s.card
decreasing_by omega

end Position
end EarlyColors.Graph
