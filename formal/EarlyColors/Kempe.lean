module
public import EarlyColors.Model

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {k : ℕ}
    {G : Graph V} {a b : Fin k} {f : V → Fin k}

def Within (f : V → Fin k) (a b : Fin k) (v : V) : Prop :=
  f v = a ∨ f v = b

instance instWithin (f : V → Fin k) (a b : Fin k) (v : V) :
    Decidable (Within f a b v) := by unfold Within; infer_instance

inductive Chain (G : Graph V) (f : V → Fin k) (a b : Fin k) (x : V) : V → Prop where
  | start : Within f a b x → Chain G f a b x x
  | step {u v} : Chain G f a b x u → v ∈ G.N u →
      Within f a b v → Chain G f a b x v

theorem chain_color {u v : V} (h : G.Chain f a b u v) : Within f a b v := by
  cases h with
  | start hx => exact hx
  | step _ _ hv => exact hv

def Hit (G : Graph V) (f : V → Fin k) (a b : Fin k) (w v : V) :=
  ∃ x ∈ G.N w, f x = a ∧ G.Chain f a b x v

theorem propagate {w u v : V} (hit : G.Hit f a b w u)
    (edge : v ∈ G.N u) (col : Within f a b v) : G.Hit f a b w v := by
  obtain ⟨x,hx,c,path⟩ := hit
  exact ⟨x,hx,c,.step path edge col⟩

theorem hit_color {w v : V} (h : G.Hit f a b w v) : Within f a b v := by
  obtain ⟨_,_,_,path⟩ := h
  exact chain_color path

/-- Exchange the two colors in every component reached from an a-neighbor of w. -/
noncomputable def recolor (G : Graph V) (f : V → Fin k) (a b : Fin k) (w v : V) :
    Fin k := by
  classical
  exact if v = w then a else if G.Hit f a b w v then
    (if f v = a then b else a) else f v

theorem exchange (hf : G.Proper f) (ne : a ≠ b) {w : V}
    (blocked : ∀ v ∈ G.N w, f v = b → ¬ G.Hit f a b w v) :
    G.Proper (G.recolor f a b w) := by
  classical
  have nw (v : V) (hv : v ∈ G.N w) : G.recolor f a b w v ≠ a := by
    have d : v ≠ w := fun e => G.loopless _ (e ▸ hv)
    by_cases h : G.Hit f a b w v
    · have c := hit_color h
      rcases c with ca|cb
      · simp [recolor,d,h,ca,ne.symm]
      · exact False.elim (blocked v hv cb h)
    · have ca : f v ≠ a := fun e => h ⟨v,hv,e,.start (.inl e)⟩
      simp [recolor,d,h,ca]
  intro u v edge
  by_cases uw : u = w
  · subst u
    rw [show G.recolor f a b w w = a by simp [recolor]]
    exact nw _ edge
  by_cases vw : v = w
  · subst v
    rw [show G.recolor f a b w w = a by simp [recolor]]
    exact (nw _ (G.symm _ _ edge)).symm
  have old := hf u v edge
  by_cases hu : G.Hit f a b w u
  · by_cases hv : G.Hit f a b w v
    · have cu := hit_color hu
      have cv := hit_color hv
      unfold Within at cu cv
      simp only [recolor,ite_eq_right uw,ite_eq_right vw,ite_eq_left hu,ite_eq_left hv]
      grind
    · have miss : ¬ Within f a b v := fun c => hv (propagate hu edge c)
      unfold Within at miss
      simp only [recolor,ite_eq_right uw,ite_eq_right vw,ite_eq_left hu,ite_eq_right hv]
      grind
  · by_cases hv : G.Hit f a b w v
    · have miss : ¬ Within f a b u := fun c => hu (propagate hv (G.symm _ _ edge) c)
      unfold Within at miss
      simp only [recolor,ite_eq_right uw,ite_eq_right vw,ite_eq_right hu,ite_eq_left hv]
      grind
    · simpa [recolor,uw,vw,hu,hv] using old

variable [Fintype V]

def twoSet (f : V → Fin k) (a b : Fin k) := univ.filter (Within f a b)

theorem max_two (G : Graph V) (a b : Fin k) (h : ∃ f : V → Fin k, G.Proper f) :
    ∃ f, G.Proper f ∧ ∀ g, G.Proper g → (twoSet g a b).card ≤ (twoSet f a b).card := by
  classical
  let sizes := (range (Fintype.card V + 1)).filter
    (fun n => ∃ f, G.Proper f ∧ (twoSet f a b).card = n)
  have mem (g) (hg : G.Proper g) : (twoSet g a b).card ∈ sizes :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),g,hg,rfl⟩
  obtain ⟨g,hg⟩ := h
  obtain ⟨n,hn,mx⟩ := exists_max_image sizes (fun z => z) ⟨_,mem g hg⟩
  obtain ⟨f,hf,eq⟩ := (mem_filter.mp hn).2
  exact ⟨f,hf,fun g gg => (mx _ (mem g gg)).trans_eq eq.symm⟩

theorem kempe (a b : Fin k) (ne : a ≠ b) (h : ∃ f : V → Fin k, G.Proper f)
    (no2 : ¬ ∃ c : V → Fin 2, G.Proper c) :
    ∃ f, G.Proper f ∧ ∃ w x y, x ∈ G.N w ∧ y ∈ G.N w ∧
       f x = a ∧ f y = b ∧ G.Chain f a b x y := by
  classical
  obtain ⟨f,hf,mx⟩ := max_two G a b h
  have outside : ∃ w, ¬ Within f a b w := by
    by_contra bad
    have in2 : ∀ u, Within f a b u := fun u => by
      by_contra ho
      exact bad ⟨u,ho⟩
    apply no2
    refine ⟨fun u => if f u = a then 0 else 1,?_⟩
    intro u v edge
    have cu := in2 u
    have cv := in2 v
    have prop := hf u v edge
    unfold Within at cu cv
    dsimp only; split_ifs <;> grind
  obtain ⟨w,miss⟩ := outside
  by_cases yes : ∃ v ∈ G.N w, f v = b ∧ G.Hit f a b w v
  · obtain ⟨v,hv,cv,x,hx,cx,ch⟩ := yes
    exact ⟨f,hf,w,x,v,hx,hv,cx,cv,ch⟩
  · have ok := exchange hf ne (w := w) (fun v hv e hit => yes ⟨v,hv,e,hit⟩)
    have lt : twoSet f a b ⊂ twoSet (G.recolor f a b w) a b := by
      constructor
      · intro u hu
        have col := (mem_filter.mp hu).2
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        unfold Within at col ⊢
        unfold recolor
        split_ifs <;> simp_all
      · intro sub
        have win : w ∈ twoSet (G.recolor f a b w) a b :=
          mem_filter.mpr ⟨mem_univ _,.inl (by simp [recolor])⟩
        exact miss (mem_filter.mp (sub win)).2
    exact False.elim ((card_lt_card lt).not_ge (mx _ ok))

end EarlyColors.Graph
