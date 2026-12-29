module
public import EarlyColors.Lower

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {s : Finset V} {f h : V → Fin k} {a b c l : Fin k}

def highGraph (G : Graph V) (k : ℕ) : Graph V where
  N := fun v => (G.N v).filter (fun z => k ≤ G.deg v ∧ k ≤ G.deg z)
  loopless := fun v hv => G.loopless v (mem_filter.mp hv).1
  symm := by
    intro v w hw
    obtain ⟨e,hv,hw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨G.symm _ _ e,hw,hv⟩

theorem high_edge {u v : V} :
    u ∈ (G.highGraph k).N v ↔ u ∈ G.N v ∧ k ≤ G.deg v ∧ k ≤ G.deg u :=
  mem_filter

def Tied (G : Graph V) (k : ℕ) := ∀ v, k ≤ G.deg v → G.First v

variable [Fintype V]

theorem fill_high (ok : G.Partial s f) (cover : ∀ z, k ≤ G.deg z → z ∈ s) :
    ∃ p, G.Proper p ∧ ∀ w ∈ s, p w = f w := by
  have none : G.leftHigh k s = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨out,hi⟩ := high_mem.mp hx
    exact out (cover x hi)
  apply room ok
  rw [none,card_empty,Nat.add_zero]
  exact card_finset_fin_le _

theorem high_odd (tie : G.Tied k) (ne : a ≠ b) (proper : G.Proper f)
    (no : ¬ ∃ p : V → Fin 2, (G.highGraph k).Proper p) :
    ∃ (p : V → Fin k) (m : ℕ), G.Proper p ∧ G.Run p ∅ m ∧ m+3 ≤ k := by
  obtain ⟨g,ok,w,x,y,xw,yw,cx,cy,path⟩ := kempe a b ne
    ⟨f,fun u v e => proper u v (high_edge.mp e).1⟩ no
  let t := univ.filter (fun z => k ≤ G.deg z)
  have inc (z) (hz : k ≤ G.deg z) : z ∈ t := mem_filter.mpr ⟨mem_univ _,hz⟩
  have part : G.Partial t g := fun u hu v hv e =>
    ok u v (high_edge.mpr ⟨e,(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩)
  obtain ⟨p,hp,eq⟩ := fill_high part inc
  obtain ⟨ex,_,hx⟩ := high_edge.mp xw
  obtain ⟨ey,_,hy⟩ := high_edge.mp yw
  have cross (s : Finset V) (xs : x ∈ s) (ys : y ∉ s) :
      ∃ v, v ∉ s ∧ Within p a b v ∧ G.First v ∧ ∃ u ∈ s, u ∈ G.N v := by
    obtain ⟨v,hv,col,u,us,edge⟩ := crossing path xs ys
    obtain ⟨e,hi,_⟩ := high_edge.mp edge
    exact ⟨v,hv,by unfold Within; rw [eq v (inc v hi)]; exact col,tie v hi,u,us,e⟩
  have px := (eq x (inc x hx)).trans cx
  have py := (eq y (inc y hy)).trans cy
  obtain ⟨m,run,bd⟩ := inside_max hp cross ne ex ey px py {x} (mem_singleton_self _)
    (fun u hu => .inl (by rw [mem_singleton.mp hu,px]))
  have first : G.Choice p ∅ x :=
    ⟨notMem_empty _,fun u _ => ⟨by simp [sat,seen],fun _ => tie x hx u⟩⟩
  have cost : G.price p ∅ x = 0 := by simp [price]
  exact ⟨p,_,hp,.step first run,by omega⟩

/-- Across the cut into unvisited high vertices the old high neighbors
    agree with h. All old low neighbors have the single color l. -/
def Shield (G : Graph V) (s : Finset V) (f h : V → Fin k) (l : Fin k) :=
  ∀ v, v ∉ s → k ≤ G.deg v → ∀ u ∈ s, u ∈ G.N v →
    (k ≤ G.deg u → f u = h u) ∧ (G.deg u < k → f u = l)

theorem shield_finish (proper : G.Partial s f) (shield : G.Shield s f h l)
    (cols : ∀ u, Within h a b u) (used : ∀ u ∈ s, Within f a b u)
    (ca : c ≠ a) (cb : c ≠ b)
    (bip : (G.highGraph k).Proper h) :
    ∃ p, G.Proper p ∧ ∀ w ∈ s, p w = f w := by
  let t := s ∪ G.leftHigh k s
  let p (u : V) := if u ∈ s then f u else if h u = l then c else h u
  have same (u) (hu : u ∈ s) : p u = f u := by simp [p,hu]
  have big (u) (hu : u ∈ t) (out : u ∉ s) : k ≤ G.deg u :=
    (high_mem.mp ((mem_union.mp hu).resolve_left out)).2
  have cover (u) (hi : k ≤ G.deg u) : u ∈ t := by
    by_cases prev : u ∈ s
    · exact mem_union_left _ prev
    exact mem_union_right _ (high_mem.mpr ⟨prev,hi⟩)
  have cut (u) (hu : u ∈ s) (v) (out : v ∉ s) (hi : k ≤ G.deg v) (e : u ∈ G.N v) :
      p u ≠ p v := by
    obtain ⟨hh,lo⟩ := shield v out hi u hu e
    have col := used u hu
    unfold Within at col
    rw [same _ hu]
    simp only [p,ite_eq_right out]
    split
    · grind
    by_cases uh : k ≤ G.deg u
    · rw [hh uh]
      exact bip v u (high_edge.mpr ⟨e,hi,uh⟩)
    rw [lo (by omega)]
    grind
  have part : G.Partial t p := by
    intro u hu v hv e
    by_cases us : u ∈ s
    · by_cases vs : v ∈ s
      · rw [same _ us,same _ vs]; exact proper _ us _ vs e
      exact (cut u us v vs (big _ hv vs) (G.symm _ _ e)).symm
    by_cases vs : v ∈ s
    · exact cut v vs u us (big _ hu us) e
    have diff := bip u v (high_edge.mpr ⟨e,big _ hu us,big _ hv vs⟩)
    have cu := cols u
    have cv := cols v
    unfold Within at cu cv
    simp only [p,ite_eq_right vs,ite_eq_right us]
    split_ifs <;> grind
  obtain ⟨g,hg,eq⟩ := fill_high part cover
  exact ⟨g,hg,fun u hu => (eq u (mem_union_left _ hu)).trans (same u hu)⟩

omit [Fintype V] in
theorem orient (ne : a ≠ b) (cols : ∀ u, Within h a b u)
    (bip : (G.highGraph k).Proper h) (v : V) (col : c = a ∨ c = b) :
    ∃ h' : V → Fin k, (∀ u, Within h' a b u) ∧ (G.highGraph k).Proper h' ∧ h' v = c := by
  by_cases e : h v = c
  · exact ⟨h,cols,bip,e⟩
  refine ⟨fun w => if h w = a then b else a,?_,?_,?_⟩
  · intro w; unfold Within; dsimp; split <;> simp
  · intro x y edge
    have diff := bip x y edge
    have one := cols x
    have two := cols y
    unfold Within at one two
    dsimp; split_ifs <;> grind
  · have hv := cols v
    unfold Within at hv
    dsimp; split <;> grind

theorem shield_step (tie : G.Tied k) (ne : a ≠ b)
    (proper : G.Partial s f) (shield : G.Shield s f h l)
    (cols : ∀ u, Within h a b u) (used : ∀ u ∈ s, Within f a b u)
    (bip : (G.highGraph k).Proper h)
    (small : ∀ u, u ∉ s → G.sat f s u ≤ 1) (missing : s ≠ univ) :
    ∃ v g h' l', G.Choice f s v ∧ G.Partial (insert v s) g ∧
      (∀ u ∈ s, g u = f u) ∧ (∀ u ∈ insert v s, Within g a b u) ∧
      (∀ u, Within h' a b u) ∧ (G.highGraph k).Proper h' ∧
      G.Shield (insert v s) g h' l' := by
  by_cases active : ∃ v, v ∉ s ∧ k ≤ G.deg v ∧ ∃ u ∈ s, u ∈ G.N v ∧ k ≤ G.deg u
  · obtain ⟨v,out,high,u,us,e,uh⟩ := active
    have pos : 1 ≤ G.sat f s v :=
      card_pos.mpr ⟨f u, mem_image.mpr ⟨u,mem_inter.mpr ⟨e,us⟩,rfl⟩⟩
    have choice : G.Choice f s v :=
      ⟨out,fun z hz => ⟨(small z hz).trans pos,fun _ => tie v high z⟩⟩
    obtain ⟨g,good,colors,eq⟩ := step_two ne proper used out (small v out)
    have gv : g v = h v := by
      have diff := good v (mem_insert_self _ _) u (mem_insert_of_mem us) e
      rw [eq _ us,(shield v out high u us e).1 uh] at diff
      have sep := bip v u (high_edge.mpr ⟨e,high,uh⟩)
      have cu := cols u
      have cv := cols v
      have nv := colors v (mem_insert_self _ _)
      unfold Within at cu cv nv
      grind
    refine ⟨v,g,h,l,choice,good,eq,colors,cols,bip,?_⟩
    intro w wo wh z zs ez
    rcases mem_insert.mp zs with same|old
    · subst z; exact ⟨fun _ => gv,fun lo => False.elim (lo.not_ge high)⟩
    rw [eq _ old]
    exact shield w (fun h => wo (mem_insert_of_mem h)) wh z old ez
  obtain ⟨v,choice⟩ := G.choose f s missing
  have out := choice.1
  obtain ⟨g,good,colors,eq⟩ := step_two ne proper used out (small v out)
  obtain ⟨p,cp,hp,pv⟩ := orient ne cols bip v (c := g v) (colors v (mem_insert_self _ _))
  refine ⟨v,g,p,if k ≤ G.deg v then l else g v,choice,good,eq,colors,cp,hp,?_⟩
  intro w wo wh z zs ez
  have ws : w ∉ s := fun hz => wo (mem_insert_of_mem hz)
  rcases mem_insert.mp zs with same|old
  · subst z
    exact ⟨fun _ => pv.symm,fun lt => by rw [ite_eq_right lt.not_ge]⟩
  have pos : 1 ≤ G.sat f s w :=
    card_pos.mpr ⟨f z,mem_image.mpr ⟨z,mem_inter.mpr ⟨ez,old⟩,rfl⟩⟩
  have high : k ≤ G.deg v := wh.trans ((choice.2 w ws).2
    ((choice.2 w ws).1.antisymm ((small v out).trans pos)))
  rw [eq _ old,ite_eq_left high]
  exact ⟨fun zh => False.elim (active ⟨w,ws,wh,z,old,ez,zh⟩),(shield w ws wh z old ez).2⟩

theorem high_even {s : Finset V} {f h : V → Fin k} {l : Fin k}
    (conn : G.Connected) (no2 : ¬ ∃ p : V → Fin 2, G.Proper p)
    (tie : G.Tied k) (ne : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (proper : G.Partial s f) (shield : G.Shield s f h l)
    (cols : ∀ u, Within h a b u) (used : ∀ u ∈ s, Within f a b u)
    (bip : (G.highGraph k).Proper h) :
    ∃ (p : V → Fin k) (m : ℕ), G.Proper p ∧ (∀ z ∈ s, p z = f z) ∧
      G.Run p s m ∧ m+3 ≤ k := by
  by_cases high : ∃ v, v ∉ s ∧ 2 ≤ G.sat f s v
  · obtain ⟨v,out,sat⟩ := high
    obtain ⟨p,hp,eq⟩ := shield_finish proper shield cols used ca cb bip
    have sat' : 2 ≤ G.sat p s v := by rwa [Graph.sat,seen_same G eq]
    have col (u) (hu : u ∈ s) : Within p a b u := by
      unfold Within; rw [eq u hu]; exact used u hu
    obtain ⟨m,run,lim⟩ := at_two hp col ⟨v,out,sat'⟩
    exact ⟨p,m,hp,eq,run,lim⟩
  have small (u) (hu : u ∉ s) : G.sat f s u ≤ 1 :=
    by by_contra bad; exact high ⟨u,hu,by omega⟩
  have miss := not_done proper used no2
  obtain ⟨v,g,h',l',choice,good,eq,colors,cols',bip',shield'⟩ :=
    shield_step tie ne proper shield cols used bip small miss
  have inc := card_insert_of_notMem choice.1
  have max := card_le_univ (insert v s)
  obtain ⟨p,m,hp,keep,run,lim⟩ := high_even conn no2 tie ne ca cb good shield' cols' colors bip'
  have agree (z) (hz : z ∈ s) := (keep z (mem_insert_of_mem hz)).trans (eq z hz)
  have ch : G.Choice p s v := by simpa only [Choice,sat,seen_same G agree] using choice
  have free : G.price p s v = 0 := by
    by_cases old : p v ∈ s.image p
    · simp [price,old]
    by_cases null : s = ∅
    · simp [price,null]
    obtain ⟨z,zo,u,us,e⟩ := conn s (ne_empty_iff_nonempty.mp null) miss
    have pos : 1 ≤ G.sat p s z :=
      card_pos.mpr ⟨p u,mem_image.mpr ⟨u,mem_inter.mpr ⟨e,us⟩,rfl⟩⟩
    have one : 1 ≤ (G.seen p s v).card := pos.trans (ch.2 z zo).1
    have bound := two_card (f := p) (a := a) (b := b) (s := insert v s)
      (fun z hz => by unfold Within; rw [keep z hz]; exact colors _ hz)
    rw [image_insert,card_insert_of_notMem old] at bound
    have same : G.seen p s v = s.image p :=
      eq_of_subset_of_card_le (image_subset_image inter_subset_right) (by omega)
    simp [price,same]
  exact ⟨p,_,hp,agree,.step ch run,by omega⟩
termination_by Fintype.card V - s.card
decreasing_by omega

theorem high_tied (hk : 3 ≤ k) (conn : G.Connected)
    (no2 : ¬ ∃ p : V → Fin 2, G.Proper p) (proper : G.Proper f)
    (ties : ∀ v w, k ≤ G.deg v → k ≤ G.deg w → G.deg v = G.deg w) :
    ∃ (p : V → Fin k) (m : ℕ), G.Proper p ∧ G.Run p ∅ m ∧ m+3 ≤ k := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  have ca : c ≠ a := by simp [a,c]
  have cb : c ≠ b := by simp [b,c]
  have tie : G.Tied k := by
    intro v hv w
    by_cases wh : k ≤ G.deg w
    · exact (ties w v wh hv).le
    omega
  by_cases yes : ∃ p : V → Fin 2, (G.highGraph k).Proper p
  · obtain ⟨p,hp⟩ := yes
    let h (u : V) := if p u = 0 then a else b
    have cols (u) : Within h a b u := by unfold Within h; split <;> simp
    have bip : (G.highGraph k).Proper h := by
      intro u v e
      have diff := hp u v e
      unfold h
      split_ifs <;> first | assumption | omega
    obtain ⟨g,m,hg,_,r,bound⟩ := high_even conn no2 tie ne ca cb
      (s := ∅) (f := fun _ => a) (l := a) (by simp [Partial]) (by simp [Shield]) cols
      (by simp) bip
    exact ⟨g,m,hg,r,bound⟩
  exact high_odd tie ne proper yes
end EarlyColors.Graph
