module
public import EarlyColors.Thin

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {k : ℕ}
  {s : Finset V} {f g : V → Fin k} {a b c : Fin k} {u v x y : V}

theorem change_one (proper : G.Proper g) (ok : G.Partial (insert v s) f)
    (old : ∀ z ∈ s, g z = f z)
    (legal : ∀ w ∈ G.leftHigh k (insert v s), w ∈ G.N v → g w ≠ f v) :
    G.Can (insert v s) f := by
  let t := insert v s ∪ G.leftHigh k (insert v s)
  let p (u : V) := if u = v then f v else g u
  have same (w) (hw : w ∈ insert v s) : p w = f w := by
    by_cases e : w = v
    · simp [e,p]
    simp [p,e,old _ ((mem_insert.mp hw).resolve_left e)]
  have near (w) (hw : w ∈ t) (e : w ∈ G.N v) : p w ≠ p v := by
    rw [same v (mem_insert_self _ _)]
    rcases mem_union.mp hw with h|h
    · rw [same _ h]; exact ok _ (mem_insert_self _ _) _ h e
    have ne : w ≠ v := fun x => G.loopless _ (x ▸ e)
    simpa [p,ne] using legal w h e
  have part : G.Partial t p := by
    intro u hu w hw e
    by_cases x : u = v
    · subst u; exact near w hw e
    by_cases y : w = v
    · subst w; exact (near u hu (G.symm _ _ e)).symm
    simpa [p,x,y] using proper u w e
  have cover (w) (wh : k ≤ G.deg w) : w ∈ t := by
    by_cases h : w ∈ insert v s
    · exact mem_union_left _ h
    exact mem_union_right _ (high_mem.mpr ⟨h,wh⟩)
  obtain ⟨q,hq,eq⟩ := fill_high part cover
  exact ⟨q,hq,fun u hu => (eq u (mem_union_left _ hu)).trans (same u hu)⟩

namespace Trap
theorem dense {s : Finset V} {f : V → Fin k} (h : G.Trap a b s f) (can : G.Can s f)
    (touch : ∀ w ∈ G.leftHigh k s, G.Border s w)
    (twin : ∀ w ∈ G.leftHigh k s, k < G.deg w → ∃ z ∈ s, G.N w = G.N z) : False := by
  by_cases empty : G.leftHigh k s = ∅
  · exact h.enough (by rw [empty,card_empty]; have := h.hk; omega)
  obtain ⟨w,hw⟩ := ne_empty_iff_nonempty.mp empty
  obtain ⟨v,best⟩ := h.pick
  have hi := (high_mem.mp hw).2.trans (best.2 w (touch w hw))
  have vh := high_mem.mpr ⟨best.1.1,hi⟩
  obtain ⟨p,hp,eq⟩ := can
  have next : ∃ u, G.Pick s u ∧ ∃ d, (d=a ∨ d=b) ∧
      (∀ z ∈ s, z ∈ G.N u → p z ≠ d) ∧
      (∀ z ∈ G.leftHigh k s, z ∈ G.N u → p z ≠ d) := by
    by_cases big : k < G.deg v
    · obtain ⟨t,ts,twin'⟩ := twin v vh big
      have legal (z) (e : z ∈ G.N v) : p z ≠ p t := hp t z (twin' ▸ e)
      exact ⟨v,best,p t,by rw [eq _ ts]; exact h.used _ ts,
        fun z _ => legal z,fun z _ => legal z⟩
    by_cases active : ∃ u ∈ G.leftHigh k s, Within p a b u
    · obtain ⟨u,hu,col⟩ := active
      have pick : G.Pick s u :=
        ⟨touch _ hu,fun z zf => (best.2 z zf).trans ((Nat.le_of_not_gt big).trans (high_mem.mp hu).2)⟩
      exact ⟨u,pick,p u,col,fun z _ => hp u z,fun z _ => hp u z⟩
    obtain ⟨q,t,fix⟩ := h.move ⟨p,hp,eq⟩ best
    have cv := t.used v (mem_insert_self _ _)
    refine ⟨v,best,q v,cv,?_,?_⟩
    · intro z zs e
      rw [eq z zs,← fix _ zs]
      exact t.ok _ (mem_insert_self _ _) _ (mem_insert_of_mem zs) e
    intro z zh _ e
    exact active ⟨z,zh,by unfold Within; rw [e]; exact cv⟩
  obtain ⟨u,pick,d,cd,old,new⟩ := next
  obtain ⟨q,t,fix⟩ := h.move ⟨p,hp,eq⟩ pick
  have same (z) (hz : z ∈ s) := (eq z hz).trans (fix z hz).symm
  have qu : q u = d := by
    obtain ⟨_,z,zs,e⟩ := pick.1
    have diff := t.ok u (mem_insert_self _ _) z (mem_insert_of_mem zs) e
    have other := old z zs e
    rw [same z zs] at other
    have cu := t.used u (mem_insert_self _ _)
    have cz := t.used z (mem_insert_of_mem zs)
    unfold Within at cu cz
    grind
  have sub : G.leftHigh k (insert u s) ⊆ G.leftHigh k s := by rw [erase_high]; exact erase_subset _ _
  have after : G.Can (insert u s) q :=
    change_one hp t.ok same (fun w hw e => by rw [qu]; exact new w (sub hw) e)
  have inc := card_insert_of_notMem pick.1.1
  have lim := card_le_univ (insert u s)
  apply dense t after
  · intro z zh
    obtain ⟨_,y,ys,e⟩ := touch z (sub zh)
    exact ⟨(high_mem.mp zh).1,y,mem_insert_of_mem ys,e⟩
  intro z zh high
  obtain ⟨w,ws,e⟩ := twin z (sub zh) high
  exact ⟨w,mem_insert_of_mem ws,e⟩
termination_by Fintype.card V - s.card
decreasing_by omega
end Trap

theorem complementary (dj : Disjoint (G.N x) (G.N y))
    (big : Fintype.card V ≤ G.deg x + G.deg y) : G.N x = univ \ G.N y := by
  have sub : G.N x ⊆ univ \ G.N y := fun u h =>
    mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dj h⟩
  apply eq_of_subset_of_card_le sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  unfold deg at big
  omega

theorem adjacent_max (bound : Fintype.card V ≤ 2*k+2) (dx : k < G.deg x)
    (mx : G.First x) (my : G.First y) (edge : y ∈ G.N x)
    (disj : ∀ v w, G.First v → G.First w → w ∈ G.N v → Disjoint (G.N v) (G.N w))
    (T : G.Trap a b {y,x} f) (can : G.Can {y,x} f) : False := by
  have same := (mx y).antisymm (my x)
  have part := complementary (disj _ _ mx my edge) (by omega)
  have bd : G.deg x ≤ k+1 := by
    have sz := congrArg Finset.card part
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at sz
    have le := card_le_univ (G.N y)
    unfold deg at *
    omega
  have cover (w : V) : w ∈ G.N x ∨ w ∈ G.N y := by
    rw [part]; simp; tauto
  apply T.dense can
  · intro w hw
    refine ⟨(high_mem.mp hw).1,?_⟩
    rcases cover w with e|e
    · exact ⟨x,by simp,G.symm _ _ e⟩
    exact ⟨y,by simp,G.symm _ _ e⟩
  intro w _ wh
  have maxw : G.First w := fun u => (mx u).trans (by omega)
  rcases cover w with e|e
  · exact ⟨y,by simp,(complementary (disj _ _ maxw mx (G.symm _ _ e)) (by omega)).trans
      (complementary (disj _ _ my mx (G.symm _ _ edge)) (by omega)).symm⟩
  exact ⟨x,by simp,(complementary (disj _ _ maxw my (G.symm _ _ e)) (by omega)).trans part.symm⟩

end EarlyColors.Graph
