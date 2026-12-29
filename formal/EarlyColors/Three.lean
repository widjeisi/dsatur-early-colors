module
public import EarlyColors.Phases

@[expose] public section

namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {f : V → Fin 3}
  {s t : Finset V} {u v : V}

theorem observed (G : Graph V) (f : V → Fin 3) (s : Finset V) (v : V) :
    G.seen f s v ⊆ s.image f := image_subset_image inter_subset_right

theorem forbid (hf : G.Proper f) (s : Finset V) (v : V) :
    f v ∉ G.seen f s v := by
  intro h
  obtain ⟨a,ha,e⟩ := mem_image.mp h
  exact hf v a (mem_inter.mp ha).1 e

theorem sat_bound (G : Graph V) (f : V → Fin 3) (s : Finset V) (v : V) :
    G.sat f s v ≤ (s.image f).card := card_le_card (G.observed f s v)

theorem sat_border (hn : v ∉ s) : G.Border s v ↔ 0 < G.sat f s v := by
  rw [sat, card_pos]
  constructor
  · rintro ⟨_,w,ws,wn⟩
    exact ⟨f w, mem_image.mpr ⟨w,mem_inter.mpr ⟨wn,ws⟩,rfl⟩⟩
  · rintro ⟨c,h⟩
    obtain ⟨w,hw,_⟩ := mem_image.mp h
    exact ⟨hn,w,(mem_inter.mp hw).2,(mem_inter.mp hw).1⟩

theorem saturated_first (hf : G.Proper f) (h : (s.image f).card ≤ 2)
    (hi : 2 ≤ G.sat f s v) :
    (s.image f).card = 2 ∧ v ∉ s ∧ G.price f s v = 0 ∧
      ((insert v s).image f).card = 3 := by
  have le := G.sat_bound f s v
  have same := eq_of_subset_of_card_le (G.observed f s v) (h.trans hi)
  have outside : f v ∉ s.image f := by rw [← same]; exact forbid hf s v
  have n : v ∉ s := fun e => outside (mem_image_of_mem _ e)
  refine ⟨by omega,n,by simp [price,same],?_⟩
  rw [image_insert,card_insert_of_notMem outside]
  omega

def Quiet (G : Graph V) (f : V → Fin 3) (s : Finset V) : Prop :=
  ∀ v, G.sat f s v ≤ 1

theorem quiet_shrink (q : G.Quiet f t) (sub : s ⊆ t) : G.Quiet f s := by
  intro w
  have he : G.seen f s w ⊆ G.seen f t w := by
    apply image_subset_image
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp hz).1, sub (mem_inter.mp hz).2⟩
  exact (card_le_card he).trans (q w)

theorem pick_to_choice (q : G.Quiet f s) (h : G.Pick s v) :
    G.Choice f s v := by
  have pos := (sat_border (G := G) (f := f) h.1.1).mp h.1
  refine ⟨h.1.1,fun w wn => ⟨(q w).trans pos,fun e => ?_⟩⟩
  exact h.2 w ((sat_border (G := G) (f := f) wn).mpr (e.symm ▸ pos))

theorem cheap (h : G.Pick s v)
    (few : ((insert v s).image f).card ≤ 2) : G.price f s v = 0 := by
  have pos := (sat_border (G := G) (f := f) h.1.1).mp h.1
  by_cases e : f v ∈ s.image f
  · simp [price,e]
  rw [image_insert,card_insert_of_notMem e] at few
  have eq := eq_of_subset_of_card_le (G.observed f s v)
    (show (s.image f).card ≤ G.sat f s v by omega)
  simp [price,eq]

variable [Fintype V]

def Connected (G : Graph V) : Prop :=
  ∀ s : Finset V, s.Nonempty → s ≠ univ → ∃ w, G.Border s w

def First (G : Graph V) (r : V) : Prop := ∀ u, G.deg u ≤ G.deg r

def Cert (G : Graph V) (f : V → Fin 3) : Prop :=
  ∃ r s v, G.First r ∧ G.Phases {r} s ∧ G.Pick s v ∧
    ((insert v s).image f).card ≤ 2 ∧ G.Quiet f s ∧
    ∃ w, 2 ≤ G.sat f (insert v s) w

theorem from_choice (conn : G.Connected) (hs : s.Nonempty)
    (hv : G.Choice f s v) (q : G.Quiet f s) : G.Pick s v := by
  obtain ⟨u,hu⟩ := conn s hs (fun e => hv.1 (by rw [e]; simp))
  have pos := ((sat_border (f := f) hu.1).mp hu).trans_le (hv.2 u hu.1).1
  refine ⟨(sat_border (f := f) hv.1).mpr pos,fun w hw => ?_⟩
  have pw := (sat_border (f := f) hw.1).mp hw
  exact (hv.2 w hw.1).2 ((q w).trans pos |>.antisymm ((q v).trans pw))

omit [Fintype V] in
theorem walk_subset (h : G.Walk s t) : s ⊆ t := by
  induction h with
  | nil => exact fun _ e => e
  | cons _ _ ih => exact fun _ e => ih (mem_insert_of_mem e)

theorem lift_walk (h : G.Walk s t)
    (q : G.Quiet f t) (few : (t.image f).card ≤ 2)
    (tail : G.Run f t 0) : G.Run f s 0 := by
  induction h with
  | nil => exact tail
  | @cons s t v pick rest ih =>
    have back := walk_subset rest
    have q0 := quiet_shrink q (show s ⊆ t from fun _ e => back (mem_insert_of_mem e))
    have hv := pick_to_choice q0 pick
    have cost := cheap pick ((card_le_card (image_subset_image back)).trans few)
    have step := Run.step hv (ih q few tail)
    rwa [cost] at step

theorem cert_sound (hf : G.Proper f) (cert : G.Cert f) : G.Run f ∅ 0 := by
  obtain ⟨r,s,v,first,ph,hv,few,q,w,high⟩ := cert
  have hw := (saturated_first hf few high).2.1
  obtain ⟨a,play⟩ := G.replay f (insert v s)
  obtain ⟨b,n,hb,tail,_⟩ := G.uncons play hw
  have high' := high.trans (hb.2 w hw).1
  obtain ⟨two,_,free,three⟩ := saturated_first hf few high'
  have bound := G.cost_bound tail
  have n0 : n = 0 := by omega
  subst n
  have last := Run.step hb tail
  rw [free] at last
  have mid := Run.step (pick_to_choice q hv) last
  rw [cheap hv few] at mid
  have sub : s.image f ⊆ (insert v s).image f := image_subset_image (subset_insert _ _)
  have rest := lift_walk (phases_to_walk ph) q ((card_le_card sub).trans few) mid
  have hr : G.Choice f ∅ r := by
    refine ⟨notMem_empty _,fun a _ => ⟨by simp [sat,seen],fun _ => first a⟩⟩
  have pc : G.price f ∅ r = 0 := by simp [price]
  have res := Run.step hr rest
  rwa [pc] at res

theorem first_change {s : Finset V} (hf : G.Proper f) (conn : G.Connected)
    (all : ((univ : Finset V).image f).card = 3)
    (hs : s.Nonempty) (few : (s.image f).card ≤ 2) (q : G.Quiet f s)
    (play : G.Run f s 0) :
    ∃ t v, G.Walk s t ∧ G.Pick t v ∧ ((insert v t).image f).card ≤ 2 ∧
      G.Quiet f t ∧ ∃ w, 2 ≤ G.sat f (insert v t) w := by
  have ne : s ≠ univ := fun e => by rw [e,all] at few; omega
  obtain ⟨a,ha,_⟩ := conn s hs ne
  obtain ⟨v,n,choose,tail,total⟩ := G.uncons play ha
  have pick := from_choice conn hs choose q
  have cf : G.price f s v = 0 := by omega
  have cn : n = 0 := by omega
  subst n
  have few' : ((insert v s).image f).card ≤ 2 := by
    rw [image_insert]
    by_cases old : f v ∈ s.image f
    · simpa [old] using few
    rw [card_insert_of_notMem old]
    by_contra too
    have obs := q v
    have small : (G.seen f s v).card < (s.image f).card := by
      change (G.seen f s v).card ≤ 1 at obs
      omega
    have room := sdiff_nonempty_of_card_lt_card small
    simp [price,old,room] at cf
  by_cases after : G.Quiet f (insert v s)
  · have bigger := card_insert_of_notMem choose.1
    have limit := card_le_univ (insert v s)
    obtain ⟨t,w,rest,tw⟩ := first_change hf conn all (insert_nonempty v s) few' after tail
    exact ⟨t,w,.cons pick rest,tw⟩
  · unfold Quiet at after
    obtain ⟨w,hw⟩ := not_forall.mp after
    exact ⟨s,v,.nil,pick,few',q,w,by omega⟩
termination_by Fintype.card V - s.card
decreasing_by omega

theorem cert_complete (hf : G.Proper f) (conn : G.Connected)
    (all : ((univ : Finset V).image f).card = 3) (play : G.Run f ∅ 0) :
    G.Cert f := by
  have hn : (univ : Finset V).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem] at all
    simp at all
  obtain ⟨u,_⟩ := hn
  obtain ⟨r,n,hr,tail,total⟩ := G.uncons play (notMem_empty u)
  have first : G.First r := fun a =>
    (hr.2 a (notMem_empty _)).2 (by simp [sat,seen])
  have zero : n = 0 := by omega
  subst n
  have q : G.Quiet f {r} := by
    intro v
    rw [sat_single]
    split <;> omega
  obtain ⟨t,v,walk,rest⟩ :=
    first_change hf conn all (singleton_nonempty r) (by simp) q tail
  exact ⟨r,t,v,first,walk_to_phases walk,rest⟩

theorem certificate_iff (hf : G.Proper f) (conn : G.Connected)
    (all : ((univ : Finset V).image f).card = 3) :
    G.Run f ∅ 0 ↔ G.Cert f :=
  ⟨cert_complete hf conn all,cert_sound hf⟩

end EarlyColors.Graph
