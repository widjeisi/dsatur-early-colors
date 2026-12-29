module
public import EarlyColors.Trap

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {k : ℕ}
  {s : Finset V} {f g : V → Fin k} {a b c : Fin k} {u v x y : V}

theorem erase_high (v : V) : G.leftHigh k (insert v s) = (G.leftHigh k s).erase v := by
  ext z; simp only [high_mem,mem_insert,mem_erase]; tauto

omit [Fintype V] in
theorem add_fixed (ok : G.Partial s f) (out : v ∉ s) (c : Fin k)
    (legal : ∀ w ∈ s, w ∈ G.N v → f w ≠ c) :
    ∃ p, G.Partial (insert v s) p ∧ p v = c ∧ ∀ w ∈ s, p w = f w := by
  let p (w : V) := if w=v then c else f w
  have same (w) (hw : w ∈ s) : p w = f w := by
    simp [p,show w ≠ v from fun e => out (e ▸ hw)]
  have eq : p v = c := by simp [p]
  refine ⟨p,?_,eq,same⟩
  intro z hz w hw e
  rcases mem_insert.mp hz with rfl|zs <;> rcases mem_insert.mp hw with rfl|ws
  · exact False.elim (G.loopless _ e)
  · rw [eq,same _ ws]; exact legal _ ws e
  · rw [eq,same _ zs]; exact (legal _ zs (G.symm _ _ e)).symm
  · rw [same _ zs,same _ ws]; exact ok _ zs _ ws e

theorem one_contact (ok : G.Partial s f) (entire : G.Proper g)
    (p : V) (contact : ∀ w ∈ G.leftHigh k s, ∀ z ∈ s, z ∈ G.N w → z = p) :
    G.Can s f := by
  let swap (a : Fin k) := if a = g p then f p else if a = f p then g p else a
  have inj : Function.Injective swap := by
    intro a b h
    unfold swap at h
    split_ifs at h <;> grind
  let h (z : V) := if z ∈ s then f z else swap (g z)
  have same (z) (hz : z ∈ s) : h z = f z := by simp [h,hz]
  let t := s ∪ G.leftHigh k s
  have cover (z) (hi : k ≤ G.deg z) : z ∈ t := by
    by_cases mem : z ∈ s
    · exact mem_union_left _ mem
    exact mem_union_right _ (high_mem.mpr ⟨mem,hi⟩)
  have cut (w) (hw : w ∈ t) (out : w ∉ s) (z) (hz : z ∈ s) (e : z ∈ G.N w) :
      h z ≠ h w := by
    have zp := contact w ((mem_union.mp hw).resolve_left out) z hz e
    subst z
    rw [same _ hz,show h w = swap (g w) by simp [h,out],← show swap (g p) = f p by simp [swap]]
    exact fun eq => entire w _ e (inj eq)
  have part : G.Partial t h := by
    intro z hz w hw e
    by_cases zs : z ∈ s
    · by_cases ws : w ∈ s
      · rw [same _ zs,same _ ws]; exact ok z zs w ws e
      exact (cut w hw ws z zs (G.symm _ _ e)).symm
    by_cases ws : w ∈ s
    · exact cut z hz zs w ws e
    simp only [h,ite_eq_right ws,ite_eq_right zs]
    exact fun eq => entire z w e (inj eq)
  obtain ⟨q,hq,eq⟩ := fill_high part cover
  exact ⟨q,hq,fun z hz => (eq z (mem_union_left _ hz)).trans (same _ hz)⟩

namespace Trap

theorem isolated {s : Finset V} {f : V → Fin k} (h : G.Trap a b s f)
    (entire : G.Proper g) (cap : (G.leftHigh k s).card ≤ k)
    (off : ∀ w ∈ G.leftHigh k s, ¬ G.Border s w) : False := by
  obtain ⟨p,hp⟩ := h.pick
  have inactive (w) (hw : w ∈ G.leftHigh k s) (z) (hz : z ∈ s) (e : z ∈ G.N w) : False :=
    off w hw ⟨(high_mem.mp hw).1,z,hz,e⟩
  have low : G.deg p < k := Nat.lt_of_not_ge
    (fun hi => off p (high_mem.mpr ⟨hp.1.1,hi⟩) hp.1)
  have can := one_contact h.ok entire p
    (fun w hw z hz e => False.elim (inactive w hw z hz e))
  obtain ⟨q,t,_⟩ := h.move can hp
  have rem : G.leftHigh k (insert p s) = G.leftHigh k s := by
    rw [erase_high,erase_eq_of_notMem (fun e => low.not_ge (high_mem.mp e).2)]
  have only (w) (hw : w ∈ G.leftHigh k (insert p s))
      (z) (hz : z ∈ insert p s) (e : z ∈ G.N w) : z = p :=
    (mem_insert.mp hz).resolve_right (fun mem => inactive w (rem ▸ hw) z mem e)
  have inc := card_insert_of_notMem hp.1.1
  have top := card_le_univ (insert p s)
  by_cases dead : ∀ w ∈ G.leftHigh k (insert p s), ¬ G.Border (insert p s) w
  · exact isolated t entire (by rw [rem]; exact cap) dead
  obtain ⟨z,hz⟩ := not_forall.mp dead
  have ⟨zh,zb⟩ : z ∈ G.leftHigh k (insert p s) ∧ G.Border (insert p s) z := by grind
  obtain ⟨v,pick⟩ := t.pick
  have high := (high_mem.mp zh).2.trans (pick.2 z zb)
  have vh := high_mem.mpr ⟨pick.1.1,high⟩
  obtain ⟨r,t',eq⟩ := t.move (one_contact t.ok entire p only) pick
  have size : (G.leftHigh k (insert v (insert p s))).card = (G.leftHigh k s).card - 1 := by
    rw [erase_high,card_erase_of_mem vh,rem]
  have inc' := card_insert_of_notMem pick.1.1
  have top' := card_le_univ (insert v (insert p s))
  by_cases dead' : ∀ w ∈ G.leftHigh k (insert v (insert p s)), ¬ G.Border (insert v (insert p s)) w
  · exact isolated t' entire (by omega) dead'
  obtain ⟨d,hd⟩ := not_forall.mp dead'
  have ⟨dh,db⟩ : d ∈ G.leftHigh k (insert v (insert p s)) ∧ G.Border (insert v (insert p s)) d := by grind
  by_cases small : (G.leftHigh k s).card < k
  · exact t'.enough (by have := h.hk; omega)
  have diff : (G.N p).card < (G.leftHigh k (insert p s)).card := by
    rw [rem]; unfold deg at low; omega
  obtain ⟨w,wh,wn⟩ := exists_mem_notMem_of_card_lt_card diff
  obtain ⟨_,j,js,jv⟩ := pick.1
  have pv : p ∈ G.N v := only v vh j js jv ▸ jv
  have wv : w ≠ v := fun e => wn (e.symm ▸ G.symm _ _ pv)
  have wo : w ∉ insert v (insert p s) := by simp [wv,(high_mem.mp wh).1]
  have rp : r p ≠ r v :=
    t'.ok v (mem_insert_self _ _) p (mem_insert_of_mem (mem_insert_self _ _)) pv
  have legal (u) (hu : u ∈ insert v (insert p s)) (e : u ∈ G.N w) : r u ≠ r p := by
    rcases mem_insert.mp hu with e'|old
    · subst u; exact rp.symm
    exact False.elim (wn (G.symm _ _ ((only w wh u old e) ▸ e)))
  obtain ⟨f',ok,wc,fix⟩ := add_fixed t'.ok wo (r p) legal
  have allowed : G.Can (insert v (insert p s)) r := by
    have cols : ∀ i ∈ insert w (insert v (insert p s)), Within f' a b i := by
      intro i hi
      unfold Within
      rcases mem_insert.mp hi with e|old
      · rw [e,wc]; exact t'.used _ (mem_insert_of_mem (mem_insert_self _ _))
      rw [fix _ old]; exact t'.used _ old
    have wi := high_mem.mpr ⟨wo,(high_mem.mp wh).2⟩
    obtain ⟨p',good,keep⟩ := room ok (by
      rw [erase_high,card_erase_of_mem wi]
      have := two_card cols
      have := h.hk
      omega)
    exact ⟨p',good,fun i hi => (keep i (mem_insert_of_mem hi)).trans (fix i hi)⟩
  obtain ⟨u,pu⟩ := t'.pick
  have uh := high_mem.mpr ⟨pu.1.1,(high_mem.mp dh).2.trans (pu.2 d db)⟩
  obtain ⟨_,last,_⟩ := t'.move allowed pu
  exact last.enough (by rw [erase_high,card_erase_of_mem uh]; have := h.hk; omega)
termination_by Fintype.card V - s.card
decreasing_by all_goals omega

end Trap
end EarlyColors.Graph
