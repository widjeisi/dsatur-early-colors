module
public import EarlyColors.Outer

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {k : ℕ}
  {s : Finset V} {f g : V → Fin k} {a b c : Fin k} {u v x y : V}

structure Position (G : Graph V) (x : V) (a b : Fin k) (s : Finset V) (f : V → Fin k) : Prop where
  ne : a ≠ b
  ok : G.Partial s f
  start : x ∈ s
  root : f x = a
  high : ∀ z ∈ s, k ≤ G.deg z
  side : ∀ z ∈ s, G.Side k x z → f z = b
  out : ∀ z ∈ s, z ∈ G.outer x → (G.Reached k x z ∧ f z = a) ∨ (¬ G.Reached k x z ∧ f z = b)

structure Settled (G : Graph V) (x : V) (a b : Fin k) (s : Finset V) (f : V → Fin k)
    : Prop extends G.Position x a b s f where
  cover : ∀ z, G.Side k x z → z ∈ s

namespace Settled
variable (P : G.Sparse k x) (T : G.Settled x a b s f)
include T

theorem sub : G.leftHigh k s ⊆ G.outer x := by
  intro z hz
  obtain ⟨out,hi⟩ := high_mem.mp hz
  exact outer_mem.mpr ⟨fun e => out (e.symm ▸ T.start),fun zx => out (T.cover z ⟨zx,hi⟩)⟩

theorem colors (z) (hz : z ∈ s) : Within f a b z := by
  by_cases zx : z = x
  · exact .inl (zx.symm ▸ T.root)
  by_cases e : z ∈ G.N x
  · exact .inr (T.side z hz ⟨e,T.high z hz⟩)
  rcases T.out _ hz (outer_mem.mpr ⟨zx,e⟩) with h|h
  · exact .inl h.2
  exact .inr h.2

theorem extra (v) (vh : v ∈ G.leftHigh k s) (c : Fin k) (hc : c=a ∨ c=b)
    (legal : ∀ w ∈ s, w ∈ G.N v → f w ≠ c)
    (cap : (G.leftHigh k s).card < k) : G.Can s f := by
  obtain ⟨g,hg,gv,eq⟩ := add_fixed T.ok (high_mem.mp vh).1 c legal
  have col (z) (hz : z ∈ insert v s) : Within g a b z := by
    unfold Within
    rcases mem_insert.mp hz with e|old
    · rw [e,gv]; exact hc
    rw [eq z old]; exact T.colors z old
  obtain ⟨p,hp,keep⟩ := room hg (by
    rw [erase_high,card_erase_of_mem vh]
    have := two_card col
    have pos := card_pos.mpr (show (G.leftHigh k s).Nonempty from ⟨v,vh⟩)
    omega)
  exact ⟨p,hp,fun z hz => (keep z (mem_insert_of_mem hz)).trans (eq z hz)⟩

include P
theorem pair (uh : u ∈ G.leftHigh k s) (vh : v ∈ G.leftHigh k s)
    (ne : u ≠ v) (miss : v ∉ G.N u) (cap : (G.leftHigh k s).card < k) : G.Can s f := by
  have less : (s.image f).card < (univ : Finset (Fin k)).card := by
    rw [card_fin]; have := two_card T.colors; have := P.hk; omega
  obtain ⟨c,_,fresh⟩ := exists_mem_notMem_of_card_lt_card less
  have diff (w) (hw : w ∈ s) : f w ≠ c := fun e => fresh (mem_image.mpr ⟨w,hw,e⟩)
  obtain ⟨g,hg,gu,eq⟩ := add_fixed T.ok (high_mem.mp uh).1 c (fun z hz _ => diff z hz)
  have out : v ∉ insert u s := by simp [ne.symm,(high_mem.mp vh).1]
  have legal (z) (hz : z ∈ insert u s) (e : z ∈ G.N v) : g z ≠ c := by
    rcases mem_insert.mp hz with d|old
    · subst z; exact False.elim (miss (G.symm _ _ e))
    rw [eq _ old]; exact diff _ old
  obtain ⟨h,hh,hv,fix⟩ := add_fixed hg out c legal
  have pos : 2 ≤ (G.leftHigh k s).card := by
    have m := card_le_card (insert_subset uh (singleton_subset_iff.mpr vh))
    simpa [ne] using m
  have hv' := high_mem.mpr ⟨out,(high_mem.mp vh).2⟩
  have limit : ((insert v (insert u s)).image h).card ≤ 3 := by
    rw [image_insert,image_congr fix,image_insert,image_congr eq,hv,gu,insert_idem]
    have k' := card_insert_le c (s.image f)
    have := two_card T.colors
    omega
  obtain ⟨p,hp,keep⟩ := room hh (by
    rw [erase_high,card_erase_of_mem hv',erase_high,card_erase_of_mem uh]; omega)
  exact ⟨p,hp,fun z hz => (keep z (mem_insert_of_mem (mem_insert_of_mem hz))).trans
    ((fix z (mem_insert_of_mem hz)).trans (eq z hz))⟩

theorem almost (cap : (G.leftHigh k s).card < k) : G.Can s f := by
  by_cases few : (G.leftHigh k s).card + 2 ≤ k
  · exact room T.ok (by have := two_card T.colors; omega)
  by_contra no
  have blocked (v) (vh : v ∈ G.leftHigh k s) (c) (hc : c=a ∨ c=b) :
      ∃ w ∈ s, w ∈ G.N v ∧ f w = c := by
    by_contra bad
    exact no (T.extra v vh c hc (fun z hz e eq => bad ⟨z,hz,e,eq⟩) cap)
  have left (v) (vh : v ∈ G.leftHigh k s) :
      ∃ w ∈ s, w ∈ G.outer x ∧ w ∈ G.N v ∧ f w = a := by
    obtain ⟨w,hw,e,eq⟩ := blocked v vh a (.inl rfl)
    have wx : w ≠ x := by
      rintro rfl
      exact (outer_mem.mp (T.sub vh)).2 (G.symm _ _ e)
    have miss : w ∉ G.N x := fun edge =>
      T.ne (eq.symm.trans (T.side w hw ⟨edge,T.high w hw⟩))
    exact ⟨w,hw,outer_mem.mpr ⟨wx,miss⟩,e,eq⟩
  have hk := P.hk
  obtain ⟨v,vh⟩ := card_pos.mp (show 0 < (G.leftHigh k s).card by omega)
  obtain ⟨w,ws,wo,_,wa⟩ := left v vh
  have out : w ∉ G.leftHigh k s := fun e => (high_mem.mp e).1 ws
  have full := eq_of_subset_of_card_le (insert_subset wo T.sub)
    (by rw [card_insert_of_notMem out]; have := P.size; omega)
  have size : (G.outer x).card = k := by
    rw [← full,card_insert_of_notMem out]; omega
  have sole (z) (zs : z ∈ s) (zo : z ∈ G.outer x) : z = w :=
    (mem_insert.mp (full.symm ▸ zo : z ∈ insert w (G.leftHigh k s))).resolve_right
      (fun e => (high_mem.mp e).1 zs)
  have center (z) (zh : z ∈ G.leftHigh k s) : w ∈ G.N z := by
    obtain ⟨u,us,uo,e,_⟩ := left z zh
    exact sole _ us uo ▸ e
  apply P.no_full_clique size
  · intro z zo
    rcases mem_insert.mp (full.symm ▸ zo : z ∈ insert w (G.leftHigh k s)) with e|zh
    · subst z
      rcases T.out w ws wo with yes|no'
      · exact yes.1
      exact False.elim (T.ne (wa.symm.trans no'.2))
    obtain ⟨u,us,uz,ub⟩ := blocked z zh b (.inr rfl)
    have ux : u ≠ x := fun e => T.ne (T.root.symm.trans (e ▸ ub))
    by_cases edge : u ∈ G.N x
    · exact ⟨u,⟨edge,T.high u us⟩,G.symm _ _ uz⟩
    have eq := sole u us (outer_mem.mpr ⟨ux,edge⟩)
    exact False.elim (T.ne (wa.symm.trans (eq ▸ ub)))
  intro i io j jo diff
  rw [← full] at io jo
  rcases mem_insert.mp io with ei|hi <;> rcases mem_insert.mp jo with ej|hj
  · exact False.elim (diff (ei.trans ej.symm))
  · subst i; exact G.symm _ _ (center _ hj)
  · subst j; exact center _ hi
  by_contra miss
  exact no (T.pair P hi hj diff miss cap)

theorem finish : G.Can s f := by
  by_cases cap : (G.leftHigh k s).card < k
  · exact T.almost P cap
  have eq := eq_of_subset_of_card_le T.sub (P.size.trans (Nat.le_of_not_gt cap))
  obtain ⟨y,sy⟩ := P.side
  obtain ⟨v,vy⟩ := card_pos.mp (show 0 < ((G.N y).erase x).card by rw [P.many sy]; have := P.hk; omega)
  have vo := P.neighborhood sy vy
  have vh : v ∈ G.leftHigh k s := by rw [eq]; exact vo
  have reach : G.Reached k x v := ⟨y,sy,(mem_erase.mp vy).2⟩
  have legal (z) (zs : z ∈ s) (e : z ∈ G.N v) : f z ≠ a := by
    by_cases zx : z = x
    · subst z; exact False.elim ((outer_mem.mp vo).2 (G.symm _ _ e))
    by_cases edge : z ∈ G.N x
    · rw [T.side _ zs ⟨edge,T.high _ zs⟩]; exact T.ne.symm
    have zo := outer_mem.mpr ⟨zx,edge⟩
    rw [← eq] at zo
    exact False.elim ((high_mem.mp zo).1 zs)
  obtain ⟨g,hg,gv,fix⟩ := add_fixed T.ok (high_mem.mp vh).1 a legal
  have new : G.Settled x a b (insert v s) g := by
    refine ⟨⟨T.ne,hg,mem_insert_of_mem T.start,(fix _ T.start).trans T.root,?_,?_,?_⟩,
      fun z sz => mem_insert_of_mem (T.cover z sz)⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|old
      · exact (high_mem.mp vh).2
      exact T.high _ old
    · intro z hz sz
      have old := (mem_insert.mp hz).resolve_left
        (fun e => (outer_mem.mp vo).2 (e ▸ sz.1))
      rw [fix _ old]; exact T.side _ old sz
    intro z hz zo
    rcases mem_insert.mp hz with rfl|old
    · exact .inl ⟨reach,gv⟩
    rw [fix _ old]; exact T.out _ old zo
  obtain ⟨p,hp,keep⟩ := new.almost P (by
    rw [erase_high,card_erase_of_mem vh,eq]; have := P.size; have := P.hk; omega)
  exact ⟨p,hp,fun z hz => (keep z (mem_insert_of_mem hz)).trans (fix z hz)⟩

end Settled
end EarlyColors.Graph
