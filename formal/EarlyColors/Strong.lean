module
public import EarlyColors.Advance
public import EarlyColors.Asymptotic

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {k : ℕ}
  {s : Finset V} {f g : V → Fin k} {a b c : Fin k} {u v x y : V}

structure Hard (G : Graph V) (f : V → Fin k) : Prop where
  hk : 3 ≤ k
  conn : G.Connected
  no2 : ¬ ∃ p : V → Fin 2, G.Proper p
  proper : G.Proper f
  cost : ∀ g : V → Fin k, G.Proper g → ∀ m, G.Run g ∅ m → m+2=k

namespace Hard
variable (H : G.Hard f)
include H

theorem large (first : G.First x) : k < G.deg x := by
  by_contra bad
  have ties (v w) (hv : k ≤ G.deg v) (hw : k ≤ G.deg w) : G.deg v = G.deg w :=
    by have := first v; have := first w; omega
  obtain ⟨g,m,hg,r,bd⟩ := high_tied H.hk H.conn H.no2 H.proper ties
  have := H.cost g hg m r
  omega

theorem starts (first : G.First x) (edge : y ∈ G.N x)
    (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y) :
    G.Trap (f x) (f y) {y,x} f := by
  have ne := H.proper y x (G.symm _ _ edge)
  refine ⟨H.hk,H.conn,H.no2,ne,insert_nonempty _ _,fun z _ w _ => H.proper z w,?_,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    unfold Within; grind
  intro p hp _ m run lim
  have hx : G.Choice p ∅ x :=
    ⟨notMem_empty _,fun z _ => ⟨by simp [sat,seen],fun _ => first z⟩⟩
  have xy := G.symm _ _ edge
  have hy : G.Choice p {x} y := by
    have neq : y ≠ x := fun e => G.loopless _ (e ▸ edge)
    refine ⟨by simp [neq],fun u _ => ?_⟩
    by_cases e : x ∈ G.N u
    · exact ⟨by simp [sat_single,xy,e],fun _ => best _ (G.symm _ _ e)⟩
    simp [sat_single,xy,e]
  have total := H.cost p hp _ (.step hx (.step hy run))
  simp only [insert_empty_eq] at total
  have a0 : G.price p ∅ x = 0 := by simp [price]
  have b0 : G.price p {x} y = 0 := by simp [price,seen,xy]
  omega

theorem apart (bound : Fintype.card V ≤ 2*k+2) (mx : G.First x) (my : G.First y)
    (edge : y ∈ G.N x) : False := by
  have dj (u v) (mu : G.First u) (mv : G.First v) (e : v ∈ G.N u) :
      Disjoint (G.N u) (G.N v) :=
    (disjoint_starts H.proper mu e (fun z _ => mv z) (H.cost f H.proper)).1
  exact adjacent_max bound (H.large mx) mx my edge dj (H.starts mx edge (fun z _ => my z))
    ⟨f,H.proper,fun _ _ => rfl⟩

theorem limit (bound : Fintype.card V ≤ 2*k+2) (first : G.First x)
    (edge : y ∈ G.N x) : G.deg y ≤ k := by
  obtain ⟨w,e,top⟩ := exists_max_image (G.N x) G.deg ⟨y,edge⟩
  have d := (disjoint_starts H.proper first e top (H.cost f H.proper)).2
  have strict : G.deg w < G.deg x := Nat.lt_of_not_ge
    (fun high => H.apart bound first (fun z => (first z).trans high) e)
  have := top y edge
  omega

theorem small_order (bound : Fintype.card V ≤ 2*k+2) (first : G.First x) : False := by
  have big := H.large first
  have hk := H.hk
  have exterior : (G.outer x).card ≤ k := by
    rw [outer,card_sdiff_of_subset (subset_univ _),card_univ,card_insert_of_notMem (G.loopless _)]
    unfold deg at big; omega
  have max (size : (G.outer x).card = k) (w) (wh : k < G.deg w) : G.First w := by
    rw [outer,card_sdiff_of_subset (subset_univ _),card_univ,card_insert_of_notMem (G.loopless _)] at size
    intro z
    have le := first z
    unfold deg at *
    omega
  have sep (u v) (mu : G.First u) (dv : k ≤ G.deg v) (vu : v ∈ G.N u) :
      Disjoint (G.N u) (G.N v) :=
    (disjoint_starts H.proper mu vu (fun _ e => (H.limit bound mu e).trans dv) (H.cost f H.proper)).1
  by_cases nonempty : ∃ y, G.Side k x y
  · obtain ⟨y,sy⟩ := nonempty
    have P : G.Sparse k x :=
      ⟨hk,bound,big,first,⟨y,sy⟩,fun z sz => sep x z first sz.2 sz.1,
        fun _ sz => (H.limit bound first sz.1).antisymm sz.2,
        fun size u v uh vh e => H.apart bound (max size u uh) (max size v vh) e,
        fun size u v uh vh e => sep u v (max size u uh) vh.ge e⟩
    have T := H.starts first sy.1 (fun z e => (H.limit bound first e).trans sy.2)
    have xx := G.loopless x
    have L : G.Position x (f x) (f y) {y,x} f := by
      refine ⟨T.ne,T.ok,by simp,rfl,?_,?_,?_⟩
      · intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact sy.2
        exact big.le
      · intro z hz sz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · rfl
        exact False.elim (xx sz.1)
      intro z hz zo
      obtain ⟨zx,zn⟩ := outer_mem.mp zo
      simp only [mem_insert,mem_singleton] at hz
      exact False.elim (zn ((hz.resolve_right zx).symm ▸ sy.1))
    apply Position.grow P T L ⟨y,by simp,sy⟩
    intro z _ _ w hw wo
    obtain ⟨wx,wn⟩ := outer_mem.mp wo
    simp only [mem_insert,mem_singleton] at hw
    exact False.elim (wn ((hw.resolve_right wx).symm ▸ sy.1))
  have pos : (G.N x).Nonempty := card_pos.mp (by unfold deg at big; omega)
  obtain ⟨y,edge,best⟩ := exists_max_image (G.N x) G.deg pos
  have T := H.starts first edge best
  have off : ∀ z ∈ G.leftHigh k {x}, ¬ G.Border {x} z := by
    intro z zh zb
    obtain ⟨_,w,ws,e⟩ := zb
    exact nonempty ⟨z,G.symm _ _ ((mem_singleton.mp ws) ▸ e),(high_mem.mp zh).2⟩
  have one : G.Trap (f x) (f y) {x} f := by
    refine ⟨hk,H.conn,H.no2,T.ne,singleton_nonempty _,fun z _ w _ => H.proper z w,
      fun z hz => .inl (by rw [mem_singleton.mp hz]),?_⟩
    intro q hq _ n r lim
    have choose : G.Choice q ∅ x :=
      ⟨notMem_empty _,fun z _ => ⟨by simp [sat,seen],fun _ => first z⟩⟩
    have cost := H.cost q hq _ (.step choose r)
    have pc : G.price q ∅ x = 0 := by simp [price]
    omega
  apply one.isolated H.proper _ off
  have few : G.leftHigh k {x} ⊆ G.outer x := by
    intro z hz
    obtain ⟨out,hi⟩ := high_mem.mp hz
    exact outer_mem.mpr ⟨fun e => out (mem_singleton.mpr e),fun e => nonempty ⟨z,e,hi⟩⟩
  exact (card_le_card few).trans exterior

theorem lower : 2*k + 3 ≤ Fintype.card V := by
  have live : (univ : Finset V).Nonempty := by
    by_contra empty
    apply H.no2
    exact ⟨fun _ => 0,fun v _ _ => False.elim (empty ⟨v,mem_univ _⟩)⟩
  obtain ⟨x,_,mx⟩ := exists_max_image univ G.deg live
  exact Nat.le_of_not_gt (fun short => H.small_order (by omega) (x := x) (fun z => mx z (mem_univ _)))

end Hard
end EarlyColors.Graph

namespace EarlyColors.Compact
open Finset
set_option autoImplicit false

theorem strong_lower {k n : ℕ} (hk : 3 ≤ k) (att : Attained k n) : 2*k+3 ≤ n := by
  obtain ⟨V,eq,fin,G,size,conn,low,⟨f,hf,_,_⟩,hard⟩ := att
  have linked : G.Connected := by
    intro s hs ne
    obtain ⟨u,hu,v,hv,out⟩ := conn s hs ne
    exact ⟨v,out,u,hu,G.symm _ _ hv⟩
  have no2 : ¬ ∃ g : V → Fin 2, G.Proper g := by
    rintro ⟨g,hg⟩
    have := low 2 g hg
    omega
  rw [← size]
  exact Graph.Hard.lower (f := f) (G := G) ⟨hk,linked,no2,hf,hard⟩

theorem sharp_bounds {k n : ℕ} (hk : 3 ≤ k) (h : LeastSize k n) :
    2*k+3 ≤ n ∧ n ≤ 2*k + rootUp (4*(k-1)) :=
  ⟨strong_lower hk h.1,h.2 _ (upper k hk)⟩

theorem exact_three : LeastSize 3 9 :=
  ⟨nine,fun _ h => strong_lower (by decide) h⟩

end EarlyColors.Compact
