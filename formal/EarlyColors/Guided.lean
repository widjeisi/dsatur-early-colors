module
public import EarlyColors.Ranks
public import EarlyColors.Bags
public import EarlyColors.Regular
public import EarlyColors.Three
@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
   {a b : Fin k} {f g : V → Fin k} {s : Finset V} {v : V} {ρ : V → ℕ}

def Top (G : Graph V) (f : V → Fin k) (s : Finset V) (ρ : V → ℕ) (v : V) : Prop :=
  G.Choice f s v ∧
  ∀ u, u ∉ s → u ≠ v → G.sat f s u = G.sat f s v →
    G.deg u = G.deg v → ρ u < ρ v

theorem seen_same (G : Graph V) (agree : ∀ u ∈ s, g u = f u) (w : V) :
    G.seen g s w = G.seen f s w :=
  image_congr (fun u h => agree u (mem_inter.mp h).2)

theorem top_same (top : G.Top f s ρ v) (agree : ∀ u ∈ s, g u = f u) :
    G.Top g s ρ v := by
  simpa only [Top,Choice,sat,seen_same G agree] using top

theorem linked_change {u : V} (h : G.Linked s u) (hv : v ∈ s) : G.Linked s v := by
  refine ⟨hv,?_⟩
  intro P pv step w hw
  by_cases pu : P u
  · exact h.2 P pu step w hw
  have all : ∀ x ∈ s, ¬ P x :=
    h.2 (fun x => ¬ P x) pu (fun x hx y hy e nx py => nx (step y hy x hx (G.symm _ _ e) py))
  exact False.elim (all v hv pv)

theorem linked_insert {u w : V} (h : G.Linked s u)
    (hw : w ∈ s) (e : w ∈ G.N v) : G.Linked (insert v s) u := by
  refine ⟨mem_insert_of_mem h.1,?_⟩
  intro P pu step z hz
  have orig := h.2 P pu (fun x hx y hy => step x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
  rcases mem_insert.mp hz with eq|mem
  · subst z
    exact step w (mem_insert_of_mem hw) v (mem_insert_self _ _) (G.symm _ _ e) (orig w hw)
  exact orig z mem

variable [Fintype V]

theorem choose_rank (G : Graph V) (f : V → Fin k) (s : Finset V) (ne : s ≠ univ)
    (inj : Function.Injective ρ) : ∃ v, G.Top f s ρ v := by
  classical
  obtain ⟨x,hx⟩ := G.choose f s ne
  let ties := univ.filter (G.Choice f s)
  have lives : ties.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨v,hv,hi⟩ := exists_max_image ties ρ lives
  have best := (mem_filter.mp hv).2
  refine ⟨v,best,?_⟩
  intro u out diff e d
  have alt : G.Choice f s u := by
    refine ⟨out,?_⟩
    intro w hw
    rw [e,d]
    exact best.2 w hw
  exact lt_of_le_of_ne (hi u (mem_filter.mpr ⟨mem_univ _,alt⟩)) (fun h => diff (inj h))

theorem ranked_replay (G : Graph V) (f : V → Fin k) (s : Finset V)
    (inj : Function.Injective ρ) : ∃ m, G.Ranked f ρ s m := by
  by_cases e : s = univ
  · subst s; exact ⟨_,.done⟩
  obtain ⟨v,best⟩ := G.choose_rank f s e inj
  have add := card_insert_of_notMem best.1.1
  have lim := card_le_univ (insert v s)
  obtain ⟨n,tail⟩ := ranked_replay G f (insert v s) inj
  exact ⟨_,.step best.1 best.2 tail⟩
termination_by Fintype.card V - s.card
decreasing_by omega

omit [DecidableEq V] [Fintype V] in
theorem two_card (color : ∀ u ∈ s, Within f a b u) : (s.image f).card ≤ 2 := by
  have sub : s.image f ⊆ ({a,b} : Finset (Fin k)) := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    simpa only [Within,mem_insert,mem_singleton] using color u hu
  refine (card_le_card sub).trans ?_
  by_cases e : a=b <;> simp [e]

theorem not_done (h : G.Partial s f) (colors : ∀ u ∈ s, Within f a b u)
    (no2 : ¬ ∃ c : V → Fin 2, G.Proper c) : s ≠ univ := by
  rintro rfl
  apply no2
  refine ⟨fun u => if f u = a then 0 else 1,?_⟩
  intro u v e
  have cu := colors u (mem_univ _)
  have cv := colors v (mem_univ _)
  have prop := h u (mem_univ _) v (mem_univ _) e
  unfold Within at cu cv
  dsimp only; split_ifs <;> grind

theorem ranked_stop (hf : G.Proper f) (few : (s.image f).card ≤ 2)
    (inj : Function.Injective ρ) (hi : ∃ w, w ∉ s ∧ 2 ≤ G.sat f s w) :
    ∃ m, G.Ranked f ρ s m ∧ m+3 ≤ k := by
  obtain ⟨w,ws,high⟩ := hi
  obtain ⟨v,hv⟩ := G.choose_rank f s (fun e => ws (e.symm ▸ mem_univ _)) inj
  obtain ⟨n,tail⟩ := G.ranked_replay f (insert v s) inj
  have full := high.trans (hv.1.2 w ws).1
  have same : G.seen f s v = s.image f :=
    eq_of_subset_of_card_le (image_subset_image inter_subset_right) (few.trans full)
  have fresh : f v ∉ s.image f := by
    rw [← same]
    intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    exact hf v u (mem_inter.mp hu).1 e
  have free : G.price f s v = 0 := by simp [price,same]
  have ub := G.cost_bound (erase_ranks tail)
  rw [image_insert,card_insert_of_notMem fresh,← same] at ub
  unfold sat at full
  exact ⟨_,.step hv.1 hv.2 tail,by omega⟩

omit [Fintype V] in
theorem step_two (ne : a ≠ b) (proper : G.Partial s f)
    (colors : ∀ u ∈ s, Within f a b u) (vs : v ∉ s)
    (sat : G.sat f s v ≤ 1) :
    ∃ g, G.Partial (insert v s) g ∧ (∀ u ∈ insert v s, Within g a b u) ∧
      ∀ u ∈ s, g u = f u := by
  have free : ∃ c, (c = a ∨ c = b) ∧ c ∉ G.seen f s v := by
    by_cases h : a ∈ G.seen f s v
    · exact ⟨b,.inr rfl,fun h' => ne (card_le_one.mp sat a h b h')⟩
    exact ⟨a,.inl rfl,h⟩
  obtain ⟨c,ab,out⟩ := free
  let g (w : V) := if w=v then c else f w
  have gv : g v = c := by simp [g]
  have eq (w) (hw : w ∈ s) : g w = f w := by
    simp [g,show w ≠ v from fun he => vs (he ▸ hw)]
  have legal (w) (hw : w ∈ s) (hn : w ∈ G.N v) : g w ≠ g v := by
    rw [eq w hw,gv]
    exact fun h => out (mem_image.mpr ⟨w,mem_inter.mpr ⟨hn,hw⟩,h⟩)
  refine ⟨g,?_,?_,eq⟩
  · intro x hx y hy e
    rcases mem_insert.mp hx with rfl|h1 <;> rcases mem_insert.mp hy with rfl|h2
    · exact False.elim (G.loopless _ e)
    · exact legal _ h2 e
    · exact (legal _ h1 (G.symm _ _ e)).symm
    · rw [eq _ h1,eq _ h2]; exact proper _ h1 _ h2 e
  · intro w hw
    unfold Within
    rcases mem_insert.mp hw with e|h
    · rw [e,gv]; exact ab
    rw [eq _ h]; exact colors w h

def Flexible (G : Graph V) (k : ℕ) (u : V) : Prop :=
  ∀ (s : Finset V) (v d : V) (g : V → Fin k), G.Linked s u → d ∈ s → d ∈ G.N v →
    (∀ i, G.sat g s i ≤ 1) → G.Partial (insert v s) g →
    ((insert v s).image g).card ≤ 2 →
       ∃ h, G.Proper h ∧ ∀ w ∈ insert v s, h w = g w

theorem flex_width (width : G.Bags k) (u : V) : G.Flexible k u :=
  fun _ _ _ _ link ds dv low part _ => width_extension width (linked_change link ds) dv low part

theorem guided (no2 : ¬ ∃ c : V → Fin 2, G.Proper c) (conn : G.Connected)
    (ne : a ≠ b) (inj : Function.Injective ρ) {u : V} (flex : G.Flexible k u)
    {s : Finset V} {f : V → Fin k}
    (link : G.Linked s u) (good : G.Partial s f)
    (colors : ∀ w ∈ s, Within f a b w)
    (can : ∀ w, w ∉ s → 2 ≤ G.sat f s w →
        ∃ g, G.Proper g ∧ ∀ z ∈ s, g z = f z) :
    ∃ g m, G.Proper g ∧ (∀ w ∈ s, g w = f w) ∧ G.Ranked g ρ s m ∧ m+3 ≤ k := by
  by_cases hit : ∃ w, w ∉ s ∧ 2 ≤ G.sat f s w
  · obtain ⟨w,ws,high⟩ := hit
    obtain ⟨g,hg,eq⟩ := can w ws high
    have few := two_card (f := g) (s := s) (a := a) (b := b)
      (fun z hz => by unfold Within; rw [eq _ hz]; exact colors z hz)
    have hi : 2 ≤ G.sat g s w := by rwa [sat,seen_same G eq]
    obtain ⟨m,r,bnd⟩ := ranked_stop hg few inj ⟨w,ws,hi⟩
    exact ⟨g,m,hg,eq,r,bnd⟩
  have low (w) (hw : w ∉ s) : G.sat f s w ≤ 1 := by
    by_contra h
    exact hit ⟨w,hw,by omega⟩
  have notfull := not_done good colors no2
  obtain ⟨v,top⟩ := G.choose_rank f s notfull inj
  obtain ⟨w,ws,z,zs,zw⟩ := conn s ⟨u,link.1⟩ notfull
  have pos : 1 ≤ G.sat f s w := card_pos.mpr
    ⟨f z,mem_image.mpr ⟨z,mem_inter.mpr ⟨zw,zs⟩,rfl⟩⟩
  have live : (G.seen f s v).Nonempty := card_pos.mp (pos.trans (top.1.2 w ws).1)
  obtain ⟨_,mem⟩ := live
  obtain ⟨d,dh,_⟩ := mem_image.mp mem
  obtain ⟨dv,ds⟩ := mem_inter.mp dh
  have vs := top.1.1
  obtain ⟨g,hg,cg,eq⟩ := step_two ne good colors vs (low v vs)
  have allLow (i) : G.sat g s i ≤ 1 := by
    rw [sat,seen_same G eq]
    by_cases inside : i ∈ s
    · have sub : insert (f i) (G.seen f s i) ⊆ s.image f :=
        insert_subset (mem_image_of_mem _ inside) (image_subset_image inter_subset_right)
      have fresh : f i ∉ G.seen f s i := by
        intro h
        obtain ⟨t,ht,e⟩ := mem_image.mp h
        exact good i inside t (mem_inter.mp ht).2 (mem_inter.mp ht).1 e
      have small := (card_le_card sub).trans (two_card colors)
      rw [card_insert_of_notMem fresh] at small
      omega
    exact low i inside
  have safe := flex s v d g link ds dv allLow hg (two_card cg)
  have more := card_insert_of_notMem vs
  have lim := card_le_univ (insert v s)
  obtain ⟨p,m,hp,fix,r,bnd⟩ :=
    guided no2 conn ne inj flex (linked_insert link ds dv) hg cg (fun _ _ _ => safe)
  have agree (i) (hi : i ∈ s) : p i = f i := (fix i (mem_insert_of_mem hi)).trans (eq i hi)
  have best := top_same top agree
  have few := two_card (f := p) (s := insert v s) (a := a) (b := b)
    (fun i hi => by unfold Within; rw [fix _ hi]; exact cg i hi)
  have free : G.price p s v = 0 := by
    by_cases old : p v ∈ s.image p
    · simp [price,old]
    rw [image_insert,card_insert_of_notMem old] at few
    have one : 1 ≤ (G.seen p s v).card := card_pos.mpr
      ⟨p d,mem_image.mpr ⟨d,dh,rfl⟩⟩
    have same : G.seen p s v = s.image p :=
      eq_of_subset_of_card_le (image_subset_image inter_subset_right) (by omega)
    simp [price,same]
  exact ⟨p,_,hp,agree,.step best.1 best.2 r,by omega⟩
termination_by Fintype.card V - s.card
decreasing_by omega

theorem width_bound (hk : 3 ≤ k) (width : G.Bags k) (conn : G.Connected)
    (no2 : ¬ ∃ c : V → Fin 2, G.Proper c) (inj : Function.Injective ρ) :
    ∃ (f : V → Fin k) (m : ℕ), G.Proper f ∧ G.Ranked f ρ ∅ m ∧ m+3 ≤ k := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  have nonempty : (∅ : Finset V) ≠ univ := by
    intro h
    apply no2
    refine ⟨fun _ => 0,?_⟩
    intro u _ _
    exact False.elim (notMem_empty u (h.symm ▸ mem_univ u))
  obtain ⟨v,hv⟩ := G.choose_rank (fun _ => a) ∅ nonempty inj
  have linked : G.Linked {v} v := by
    refine ⟨mem_singleton_self _,fun P p _ u hu => ?_⟩
    exact (mem_singleton.mp hu).symm ▸ p
  have ok : G.Partial {v} (fun _ => a) := by
    intro u hu w hw edge
    rw [mem_singleton.mp hu,mem_singleton.mp hw] at edge
    exact False.elim (G.loopless _ edge)
  have low (w) : G.sat (fun _ => a) {v} w ≤ 1 := by
    rw [sat_single]; split <;> omega
  obtain ⟨g,m,hg,_,r,lim⟩ := guided no2 conn ne inj (flex_width width v) linked ok
    (fun _ _ => .inl rfl) (fun w _ hi => False.elim (by have := low w; omega))
  have t := top_same (g := g) hv (by simp)
  have pc : G.price g ∅ v = 0 := by simp [price]
  exact ⟨g,_,hg,.step t.1 t.2 r,by omega⟩

end EarlyColors.Graph
