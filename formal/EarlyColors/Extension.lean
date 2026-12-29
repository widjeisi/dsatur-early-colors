module
public import EarlyColors.Model

@[expose] public section

namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {k : ℕ} (G : Graph V)

/-- A total function is read only on the specified subset of vertices. -/
def Partial (s : Finset V) (f : V → Fin k) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, w ∈ G.N v → f w ≠ f v

def Extends (f : V → Fin k) (s t : Finset V) : Prop :=
  ∃ g : V → Fin k, G.Partial t g ∧ ∀ v ∈ s, g v = f v

variable {G} {s t U : Finset V} {f : V → Fin k} {v : V}

theorem add_color (h : G.Partial s f) (hv : v ∉ s) (few : G.sat f s v < k) :
    G.Extends f s (insert v s) := by
  have hc : (G.seen f s v).card < (univ : Finset (Fin k)).card := by
    rw [card_fin]; exact few
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hc
  let g := fun w => if w = v then c else f w
  have same (w) (hw : w ∈ s) : g w = f w := by simp [g, show w ≠ v from fun he => hv (he ▸ hw)]
  have ok (w) (hw : w ∈ s) (hn : w ∈ G.N v) : g w ≠ g v := by
    rw [same w hw,show g v = c by simp [g]]
    exact fun eq => hc (mem_image.mpr ⟨w,mem_inter.mpr ⟨hn,hw⟩,eq⟩)
  refine ⟨g,?_,same⟩
  intro a ha b hb edge
  rcases mem_insert.mp ha with rfl|ha0 <;> rcases mem_insert.mp hb with rfl|hb0
  · exact False.elim (G.loopless _ edge)
  · exact ok b hb0 edge
  · exact (ok a ha0 (G.symm _ _ edge)).symm
  · rw [same a ha0,same b hb0]
    exact h a ha0 b hb0 edge

theorem minimal_obstruction (bad : ¬ G.Extends f s (s ∪ t))
    (v : V) (hv : v ∈ t) (out : v ∉ s)
    (smaller : G.Extends f s (s ∪ (t.erase v))) :
    k ≤ (G.N v ∩ t).card + G.sat f s v := by
  obtain ⟨g,ok,fix⟩ := smaller
  have seen : G.seen g (s ∪ t.erase v) v ⊆
      (G.N v ∩ t).image g ∪ G.seen f s v := by
    intro c hc
    obtain ⟨u,hu,e⟩ := mem_image.mp hc
    obtain ⟨un,uset⟩ := mem_inter.mp hu
    rcases mem_union.mp uset with us|ut
    · exact mem_union_right _ (mem_image.mpr
        ⟨u,mem_inter.mpr ⟨un,us⟩,(fix u us).symm.trans e⟩)
    · exact mem_union_left _ (mem_image.mpr
        ⟨u,mem_inter.mpr ⟨un,(mem_erase.mp ut).2⟩,e⟩)
  have le : G.sat g (s ∪ t.erase v) v ≤ (G.N v ∩ t).card + G.sat f s v :=
    (card_le_card seen).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  by_contra small
  have low : G.sat g (s ∪ t.erase v) v < k := le.trans_lt (Nat.lt_of_not_ge small)
  obtain ⟨g',ok',same⟩ := add_color ok (by simp [out]) low
  have eq : insert v (s ∪ t.erase v) = s ∪ t := by
    ext u
    by_cases h : u = v
    · subst u; simp [hv]
    · simp [h]
  rw [eq] at ok'
  exact bad ⟨g',ok',fun u hu => (same u (mem_union_left _ hu)).trans (fix u hu)⟩

variable [Fintype V]

/-- Each step uses a vertex of minimum level among the remaining vertices.
    Only prefixes consistent with this order are constrained. -/
def OrderedCut (level : V → ℕ) (W : Finset V) : Prop :=
  ∀ u ∈ W, ∀ v, v ∉ W → level u ≤ level v

def RootedOrder (G : Graph V) (U s : Finset V) (k : ℕ) : Prop :=
  ∃ level : V → ℕ, OrderedCut level s ∧
    ∀ W : Finset V, s ⊆ W → OrderedCut level W → W ≠ univ →
    ∃ v, v ∉ W ∧ OrderedCut level (insert v W) ∧
      (G.N v ∩ (W \ U)).card +
        (if (G.N v ∩ U).Nonempty then 1 else 0) < k

theorem extend_order {t : Finset V} {level : V → ℕ}
    (rooted : ∀ W : Finset V, s ⊆ W → OrderedCut level W → W ≠ univ →
      ∃ v, v ∉ W ∧ OrderedCut level (insert v W) ∧
        (G.N v ∩ (W \ U)).card +
          (if (G.N v ∩ U).Nonempty then 1 else 0) < k)
    (order : OrderedCut level t)
    (mono : ∀ v, G.sat f U v ≤ 1)
    (incl : U ⊆ s) (sub : s ⊆ t) (h : G.Extends f s t) :
    G.Extends f s univ := by
  by_cases full : t = univ
  · exact full ▸ h
  obtain ⟨v,vt,next,limit⟩ := rooted t sub order full
  obtain ⟨g,hg,fix⟩ := h
  have split : G.seen g t v ⊆ (G.N v ∩ (t \ U)).image g ∪ G.seen f U v := by
    intro c hc
    obtain ⟨w,hw,eq⟩ := mem_image.mp hc
    obtain ⟨wn,wt⟩ := mem_inter.mp hw
    by_cases mem : w ∈ U
    · exact mem_union_right _ (mem_image.mpr
        ⟨w,mem_inter.mpr ⟨wn,mem⟩,(fix w (incl mem)).symm.trans eq⟩)
    exact mem_union_left _ (mem_image.mpr
      ⟨w,mem_inter.mpr ⟨wn,mem_sdiff.mpr ⟨wt,mem⟩⟩,eq⟩)
  have head : (G.seen f U v).card ≤ if (G.N v ∩ U).Nonempty then 1 else 0 := by
    split
    · exact mono v
    · rename_i emp
      simp [seen,not_nonempty_iff_eq_empty.mp emp]
  have few : G.sat g t v < k :=
    lt_of_le_of_lt ((card_le_card split).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le head))) limit
  obtain ⟨g',h',same⟩ := add_color hg vt few
  have sub' : s ⊆ insert v t := fun _ a => mem_insert_of_mem (sub a)
  have more := card_insert_of_notMem vt
  have lim := card_le_univ (insert v t)
  exact extend_order rooted next mono incl sub'
    ⟨g',h',fun w hw => (same w (sub hw)).trans (fix w hw)⟩
termination_by Fintype.card V - t.card
decreasing_by omega

theorem extension_from_contraction (rooted : G.RootedOrder U (insert v U) k)
    (mono : ∀ w, G.sat f U w ≤ 1) (h : G.Partial (insert v U) f) :
    ∃ g, G.Proper g ∧ ∀ w ∈ insert v U, g w = f w := by
  obtain ⟨_,ord,steps⟩ := rooted
  obtain ⟨g,hg,fix⟩ := extend_order steps ord mono (subset_insert _ _) (t := insert v U)
    (fun _ a => a) ⟨f,h,fun _ _ => rfl⟩
  exact ⟨g,fun u w e => hg u (mem_univ _) w (mem_univ _) e,fix⟩

end EarlyColors.Graph

