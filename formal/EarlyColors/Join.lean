module
public import EarlyColors.Guided
@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V W X : Type} [DecidableEq V] [DecidableEq W] [DecidableEq X]
  {G : Graph V} {H : Graph W} {J : Graph X}
  {k : ℕ} {f : V → Fin k} {ρ : V → ℕ} {s : Finset V} {m : ℕ}

theorem top_unique {a b : V}
    (p : G.Top f s ρ a) (q : G.Top f s ρ b) : a=b := by
  by_contra ne
  obtain ⟨l,dl⟩ := p.1.2 b q.1.1
  obtain ⟨r,dr⟩ := q.1.2 a p.1.1
  have e := l.antisymm r
  have d := (dl e).antisymm (dr e.symm)
  have ha := p.2 b q.1.1 (Ne.symm ne) e d
  have hb := q.2 a p.1.1 ne e.symm d.symm
  omega

variable [Fintype W] [Fintype X]
variable [Fintype V] in
theorem ranked_unique (r : G.Ranked f ρ s m) {n : ℕ} (q : G.Ranked f ρ s n) :
    m=n := by
  induction r generalizing n with
  | done =>
    cases q with
    | done => rfl
    | step h _ _ => exact False.elim (h.1 (mem_univ _))
  | @step s v m hv hi tail ih =>
    cases q with
    | done => exact False.elim (hv.1 (mem_univ _))
    | @step _ u n hu high rest =>
      have e : v=u := by
        by_contra ne
        obtain ⟨l,dl⟩ := hv.2 u hu.1
        obtain ⟨r,dr⟩ := hu.2 v hv.1
        have a := l.antisymm r
        have d := (dl a).antisymm (dr a.symm)
        have lt := hi u hu.1 (Ne.symm ne) a d
        have gt := high v hv.1 ne a.symm d.symm
        omega
      subst u
      rw [ih rest]

/-- A labeled disjoint union with all edges across the two parts. -/
structure Join (G : Graph V) (H : Graph W) (J : Graph X) where
  l : W → V
  r : X → V
  linj : Function.Injective l
  rinj : Function.Injective r
  apart : ∀ w x, l w ≠ r x
  cover : ∀ v, (∃ w, v = l w) ∨ (∃ x, v = r x)
  leftN : ∀ w, G.N (l w) = (H.N w).image l ∪ univ.image r
  rightN : ∀ x, G.N (r x) = (J.N x).image r ∪ univ.image l

namespace Join
variable (j : Join G H J)

def flip : Join G J H :=
  ⟨j.r,j.l,j.rinj,j.linj,fun x w => (j.apart w x).symm,
    fun v => (j.cover v).symm,j.rightN,j.leftN⟩

def part (e : W → V) (s : Finset V) := univ.filter (fun w => e w ∈ s)
omit [DecidableEq W] in
@[simp] theorem part_mem {e : W → V} {w : W} :
    w ∈ part e s ↔ e w ∈ s := by simp [part]

theorem part_in (e : W → V) (i : Function.Injective e) (w : W) :
    part e (insert (e w) s) = insert w (part e s) := by
  ext t
  simp [i.eq_iff]

theorem part_out (x : X) : part j.l (insert (j.r x) s) = part j.l s := by
  ext t
  simp [j.apart t x]

theorem across (hf : G.Proper f) (w : W) (x : X) : f (j.l w) ≠ f (j.r x) := by
  apply hf
  rw [j.rightN]
  exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))

theorem local_proper (hf : G.Proper f) : H.Proper (f ∘ j.l) := by
  intro u v adj
  apply hf
  rw [j.leftN]
  exact mem_union_left _ (mem_image_of_mem _ adj)

theorem shift_degree (w : W) :
    G.deg (j.l w) = H.deg w + Fintype.card X := by
  have sep : Disjoint ((H.N w).image j.l) (univ.image j.r) := by
    rw [disjoint_left]
    intro u a b
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨x,_,e⟩ := mem_image.mp b
    exact j.apart i x e.symm
  rw [deg,j.leftN,card_union_of_disjoint sep,card_image_of_injective _ j.linj,
      card_image_of_injective _ j.rinj,card_univ,deg]

theorem split_used (f : V → Fin k) (s : Finset V) :
    s.image f = (part j.l s).image (f ∘ j.l) ∪ (part j.r s).image (f ∘ j.r) := by
  ext c
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rcases j.cover v with ⟨w,rfl⟩|⟨x,rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (part_mem.mpr hv))
    · exact mem_union_right _ (mem_image_of_mem _ (part_mem.mpr hv))
  · intro h
    rcases mem_union.mp h with a|a
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp a
      exact mem_image_of_mem f (part_mem.mp hw)
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp a
      exact mem_image_of_mem f (part_mem.mp hw)

theorem split_seen (f : V → Fin k) (s : Finset V) (w : W) :
    G.seen f s (j.l w) = H.seen (f ∘ j.l) (part j.l s) w ∪
      (part j.r s).image (f ∘ j.r) := by
  ext c
  unfold seen
  rw [j.leftN]
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨adj,sel⟩ := mem_inter.mp hv
    rcases mem_union.mp adj with a|a
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp a
      exact mem_union_left _ (mem_image_of_mem _ (mem_inter.mpr ⟨ht,part_mem.mpr sel⟩))
    · obtain ⟨x,_,rfl⟩ := mem_image.mp a
      exact mem_union_right _ (mem_image_of_mem _ (part_mem.mpr sel))
  · intro h
    rcases mem_union.mp h with a|a
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp a
      obtain ⟨adj,sel⟩ := mem_inter.mp ht
      exact mem_image_of_mem f (mem_inter.mpr
        ⟨mem_union_left _ (mem_image_of_mem _ adj),part_mem.mp sel⟩)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      exact mem_image_of_mem f (mem_inter.mpr
        ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ x)),part_mem.mp hx⟩)

theorem separated (hf : G.Proper f) (a : Finset W) (b : Finset X) :
    Disjoint (a.image (f ∘ j.l)) (b.image (f ∘ j.r)) := by
  rw [disjoint_left]
  intro _ hl hr
  obtain ⟨w,_,rfl⟩ := mem_image.mp hl
  obtain ⟨x,_,e⟩ := mem_image.mp hr
  exact j.across hf w x e.symm

theorem shift_sat (hf : G.Proper f) (s : Finset V) (w : W) :
    G.sat f s (j.l w) = H.sat (f ∘ j.l) (part j.l s) w +
      ((part j.r s).image (f ∘ j.r)).card := by
  rw [sat,j.split_seen]
  exact card_union_of_disjoint (j.separated hf (H.N w ∩ part j.l s) (part j.r s))

theorem local_price (hf : G.Proper f) (s : Finset V) (w : W) :
    G.price f s (j.l w) = H.price (f ∘ j.l) (part j.l s) w := by
  have away : f (j.l w) ∉ (part j.r s).image (f ∘ j.r) := by
    intro h
    obtain ⟨x,_,e⟩ := mem_image.mp h
    exact j.across hf w x e.symm
  have eq : (s.image f \ G.seen f s (j.l w)) =
      ((part j.l s).image (f ∘ j.l) \ H.seen (f ∘ j.l) (part j.l s) w) := by
    rw [j.split_used, j.split_seen]
    ext c
    have dj : c ∈ (part j.l s).image (f ∘ j.l) → c ∉ (part j.r s).image (f ∘ j.r) :=
      fun h => disjoint_left.mp (j.separated hf (part j.l s) (part j.r s)) h
    simp only [mem_sdiff,mem_union]
    tauto
  unfold price
  rw [eq,j.split_used]
  simp only [mem_union,away,or_false,Function.comp_apply]

theorem local_top (hf : G.Proper f) {w : W} (top : G.Top f s ρ (j.l w)) :
    H.Top (f ∘ j.l) (part j.l s) (ρ ∘ j.l) w := by
  have out := top.1.1
  constructor
  · refine ⟨by simpa using out,?_⟩
    intro t ht
    obtain ⟨a,b⟩ := top.1.2 (j.l t) (fun h => ht (part_mem.mpr h))
    simp only [j.shift_sat hf,j.shift_degree,Nat.add_le_add_iff_right,
      Nat.add_right_cancel_iff] at a b
    exact ⟨a,b⟩
  · intro t ht ne e d
    apply top.2 (j.l t) (fun h => ht (part_mem.mpr h)) (fun h => ne (j.linj h))
    · rw [j.shift_sat hf,j.shift_sat hf,e]
    · rw [j.shift_degree,j.shift_degree,d]


variable [Fintype V]
theorem project (hf : G.Proper f) (play : G.Ranked f ρ s m) :
    ∃ i h, H.Ranked (f ∘ j.l) (ρ ∘ j.l) (part j.l s) i ∧
      J.Ranked (f ∘ j.r) (ρ ∘ j.r) (part j.r s) h ∧ m = i+h := by
  induction play with
  | done =>
    have allL : part j.l univ = univ := by ext; simp
    have allR : part j.r univ = univ := by ext; simp
    rw [allL,allR]
    exact ⟨0,0,.done,.done,rfl⟩
  | @step s v m choice priority _ ih =>
    obtain ⟨i,h,left,right,eq⟩ := ih
    rcases j.cover v with ⟨w,rfl⟩|⟨x,rfl⟩
    · have t := j.local_top hf (w := w) (s := s) (ρ := ρ) ⟨choice,priority⟩
      rw [part_in _ j.linj] at left
      have e : part j.r (insert (j.l w) s) = part j.r s := j.flip.part_out w
      rw [e] at right
      exact ⟨_,_,.step t.1 t.2 left,right,by rw [j.local_price hf]; omega⟩
    · have t := j.flip.local_top hf (w := x) (s := s) (ρ := ρ) ⟨choice,priority⟩
      rw [part_in _ j.rinj] at right
      rw [j.part_out] at left
      have e : G.price f s (j.r x) = J.price (f ∘ j.r) (part j.r s) x :=
        j.flip.local_price hf s x
      exact ⟨_,_,left,.step t.1 t.2 right,by rw [e]; omega⟩

theorem ranked_iff (hf : G.Proper f) (inj : Function.Injective ρ) :
    G.Ranked f ρ s m ↔
    ∃ i h, H.Ranked (f ∘ j.l) (ρ ∘ j.l) (part j.l s) i ∧
      J.Ranked (f ∘ j.r) (ρ ∘ j.r) (part j.r s) h ∧ m = i+h := by
  refine ⟨j.project hf,?_⟩
  rintro ⟨i,h,left,right,e⟩
  obtain ⟨c,run⟩ := G.ranked_replay f s inj
  obtain ⟨a,b,ha,hb,t⟩ := j.project hf run
  have ca := ranked_unique left ha
  have cb := ranked_unique right hb
  rwa [show m = c by omega]

/- Changing numerical rank labels by a strictly increasing map preserves play. -/
omit [Fintype W] [Fintype X] in
theorem relabel {σ : V → ℕ} (h : G.Ranked f ρ s m)
    (le : ∀ u v, ρ u < ρ v → σ u < σ v) : G.Ranked f σ s m := by
  induction h with
  | done => exact .done
  | step hv hi _ ih => exact .step hv (fun u a b e d => le _ _ (hi u a b e d)) ih

omit [Fintype V] in
theorem merge_ranks {l : W → ℕ} {r : X → ℕ} (li : Function.Injective l)
    (ri : Function.Injective r) :
    ∃ σ : V → ℕ, Function.Injective σ ∧
      (∀ w, σ (j.l w) = 2*l w) ∧ (∀ x, σ (j.r x) = 2*r x + 1) := by
  classical
  let σ (v : V) :=
    if h : ∃ w, v = j.l w then 2*l h.choose
    else if g : ∃ x, v = j.r x then 2*r g.choose + 1 else 0
  have es (w) : σ (j.l w) = 2*l w := by
    have h : ∃ z, j.l w = j.l z := ⟨w,rfl⟩
    unfold σ
    rw [dite_eq_left h,← j.linj h.choose_spec]
  have os (x) : σ (j.r x) = 2*r x + 1 := by
    have h : ¬ ∃ z, j.r x = j.l z := by
      rintro ⟨z,eq⟩; exact j.apart z x eq.symm
    have g : ∃ z, j.r x = j.r z := ⟨x,rfl⟩
    unfold σ
    rw [dite_eq_right h,dite_eq_left g,← j.rinj g.choose_spec]
  refine ⟨σ,?_,es,os⟩
  intro u v eq
  rcases j.cover u with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases j.cover v with ⟨b,rfl⟩|⟨b,rfl⟩
  · rw [es,es] at eq; exact congrArg j.l (li (by omega))
  · rw [es,os] at eq; omega
  · rw [os,es] at eq; omega
  · rw [os,os] at eq; exact congrArg j.r (ri (by omega))

theorem free_iff (hf : G.Proper f) :
    G.Run f ∅ m ↔ ∃ i h, H.Run (f ∘ j.l) ∅ i ∧ J.Run (f ∘ j.r) ∅ h ∧ m = i+h := by
  have le : part j.l ∅ = ∅ := by ext; simp
  have re : part j.r ∅ = ∅ := by ext; simp
  constructor
  · intro run
    obtain ⟨_,pr,_,_⟩ := static_iff.mp run
    obtain ⟨i,h,pl,ph,eq⟩ := j.project hf pr
    rw [le] at pl; rw [re] at ph
    exact ⟨i,h,erase_ranks pl,erase_ranks ph,eq⟩
  · rintro ⟨i,h,pl,ph,eq⟩
    obtain ⟨l,hl,_,li⟩ := static_iff.mp pl
    obtain ⟨r,hr,_,ri⟩ := static_iff.mp ph
    obtain ⟨σ,inj,ev,od⟩ := j.merge_ranks li ri
    apply erase_ranks (ρ := σ)
    apply (j.ranked_iff hf inj).mpr
    rw [le,re]
    refine ⟨i,h,relabel hl ?_,relabel hr ?_,eq⟩
    · intro u v e; simp only [Function.comp_apply,ev]; omega
    · intro u v e; simp only [Function.comp_apply,od]; omega

end Join
end EarlyColors.Graph
