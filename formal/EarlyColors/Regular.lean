module
public import EarlyColors.Kempe
public import EarlyColors.Ranks
public import EarlyColors.Three

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {k : ℕ}
    {G : Graph V} {a b : Fin k} {f : V → Fin k}
    {s : Finset V} {x y : V}

theorem crossing (path : G.Chain f a b x y) (hx : x ∈ s) (hy : y ∉ s) :
    ∃ v, v ∉ s ∧ Within f a b v ∧ ∃ u ∈ s, u ∈ G.N v := by
  induction path with
  | start => exact False.elim (hy hx)
  | @step u v _ edge col ih =>
    by_cases hu : u ∈ s
    · exact ⟨v,hy,col,u,hu,G.symm _ _ edge⟩
    · exact ih hu

theorem low_sat (h : ∀ u ∈ s, Within f a b u) (v : V) :
    G.sat f s v ≤ 2 := by
  have sub : G.seen f s v ⊆ ({a,b} : Finset (Fin k)) := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    have cu := h u (mem_inter.mp hu).2
    simpa only [Within,mem_insert,mem_singleton] using cu
  have hi : ({a,b} : Finset (Fin k)).card ≤ 2 := by
    by_cases e : a = b <;> simp [e]
  exact (card_le_card sub).trans hi

variable [Fintype V]

theorem at_two (hf : G.Proper f) (colors : ∀ u ∈ s, Within f a b u)
    (hi : ∃ w, w ∉ s ∧ 2 ≤ G.sat f s w) :
    ∃ m, G.Run f s m ∧ m + 3 ≤ k := by
  obtain ⟨w,ws,high⟩ := hi
  obtain ⟨d,path⟩ := G.replay f s
  obtain ⟨v,n,choose,tail,_⟩ := G.uncons path ws
  have full := high.trans (choose.2 w ws).1
  have sub : s.image f ⊆ ({a,b} : Finset (Fin k)) := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    simpa only [Within,mem_insert,mem_singleton] using colors u hu
  have ct : (s.image f).card ≤ 2 := by
    refine (card_le_card sub).trans ?_
    by_cases e : a=b <;> simp [e]
  have same : G.seen f s v = s.image f :=
    eq_of_subset_of_card_le (image_subset_image inter_subset_right) (ct.trans full)
  have fresh : f v ∉ s.image f := by
    rw [← same]
    intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    exact hf v u (mem_inter.mp hu).1 e
  have free : G.price f s v = 0 := by simp [price,same]
  have ub := G.cost_bound tail
  rw [image_insert,card_insert_of_notMem fresh,← same] at ub
  unfold sat at full
  exact ⟨_,.step choose tail,by omega⟩

theorem inside_max (hf : G.Proper f) (path : ∀ t : Finset V, x ∈ t → y ∉ t →
    ∃ v, v ∉ t ∧ Within f a b v ∧ G.First v ∧ ∃ u ∈ t, u ∈ G.N v)
    (ne : a ≠ b) {w : V} (xw : x ∈ G.N w) (yw : y ∈ G.N w)
    (cx : f x = a) (cy : f y = b)
    (s : Finset V) (hx : x ∈ s) (colors : ∀ u ∈ s, Within f a b u) :
    ∃ m, G.Run f s m ∧ m + 3 ≤ k := by
  by_cases hi : ∃ u, u ∉ s ∧ 2 ≤ G.sat f s u
  · exact at_two hf colors hi
  have small (u) (out : u ∉ s) : G.sat f s u ≤ 1 := by
    by_contra h
    exact hi ⟨u,out,by omega⟩
  have hy : y ∉ s := by
    intro hy
    have wo : w ∉ s := by
      intro hw
      rcases colors w hw with e | e
      · exact hf w x xw (cx.trans e.symm)
      · exact hf w y yw (cy.trans e.symm)
    apply ne
    have ha : a ∈ G.seen f s w := mem_image.mpr ⟨x,mem_inter.mpr ⟨xw,hx⟩,cx⟩
    have hb : b ∈ G.seen f s w := mem_image.mpr ⟨y,mem_inter.mpr ⟨yw,hy⟩,cy⟩
    exact card_le_one.mp (small w wo) a ha b hb
  obtain ⟨v,vs,col,best,u,us,un⟩ := path s hx hy
  have pos : 1 ≤ G.sat f s v :=
    card_pos.mpr ⟨f u, mem_image.mpr ⟨u,mem_inter.mpr ⟨un,us⟩,rfl⟩⟩
  have choose : G.Choice f s v :=
    ⟨vs,fun z out => ⟨(small z out).trans pos,fun _ => best z⟩⟩
  have free : G.price f s v = 0 := by
    by_cases old : f v ∈ s.image f
    · simp [price,old]
    have no : ¬ ((s.image f) \ G.seen f s v).Nonempty := by
      rintro ⟨c,h⟩
      obtain ⟨mem,miss⟩ := mem_sdiff.mp h
      obtain ⟨z,zs,e⟩ := mem_image.mp mem
      have cu := colors u us
      have cz := colors z zs
      have zv : f z ≠ f v := fun eq => old (mem_image.mpr ⟨z,zs,eq⟩)
      have uv := hf v u un
      have eq : f u = c := by
        unfold Within at col cu cz
        grind
      exact miss (mem_image.mpr ⟨u,mem_inter.mpr ⟨un,us⟩,eq⟩)
    simp [price,no]
  have more : ∀ u ∈ insert v s, Within f a b u := by
    intro z h
    rcases mem_insert.mp h with eq | e
    · exact eq.symm ▸ col
    exact colors _ e
  have inc := card_insert_of_notMem vs
  have lim := card_le_univ (insert v s)
  obtain ⟨m,r,bnd⟩ := inside_max hf path ne xw yw cx cy (insert v s)
    (mem_insert_of_mem hx) more
  exact ⟨_,.step choose r,by omega⟩
termination_by Fintype.card V - s.card
decreasing_by omega

/-- For regular graphs the number of early introductions can be reduced
    by one, even when the best initial clique has just two vertices. -/
theorem regular (hk : 3 ≤ k) (reg : ∀ u v, G.deg u = G.deg v)
    (feas : ∃ f : V → Fin k, G.Proper f)
    (no2 : ¬ ∃ c : V → Fin 2, G.Proper c) :
    ∃ (f : V → Fin k) (m : ℕ) (r : V → ℕ), G.Proper f ∧
      G.Ranked f r ∅ m ∧ Function.Injective r ∧
      (∀ u, r u < Fintype.card V) ∧ m + 3 ≤ k := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  obtain ⟨f,hf,w,x,y,xw,yw,cx,cy,path⟩ := kempe a b ne feas no2
  have c : ∀ u ∈ ({x} : Finset V), Within f a b u := by
    intro u h
    have e := mem_singleton.mp h
    subst u; exact .inl cx
  have cross (t : Finset V) (hx : x ∈ t) (hy : y ∉ t) :
      ∃ v, v ∉ t ∧ Within f a b v ∧ G.First v ∧ ∃ u ∈ t, u ∈ G.N v := by
    obtain ⟨v,hv,col,more⟩ := crossing path hx hy
    exact ⟨v,hv,col,fun u => (reg u v).le,more⟩
  obtain ⟨m,tail,lim⟩ := inside_max hf cross ne xw yw cx cy {x} (mem_singleton_self _) c
  have hx : G.Choice f ∅ x :=
    ⟨notMem_empty _,fun v _ => ⟨by simp [sat,seen],fun _ => (reg v x).le⟩⟩
  have free : G.price f ∅ x = 0 := by simp [price]
  have play := Run.step hx tail
  rw [free,Nat.zero_add] at play
  obtain ⟨r,hr,bd,inj⟩ := static_iff.mp play
  exact ⟨f,m,r,hf,hr,inj,bd,lim⟩

end EarlyColors.Graph
