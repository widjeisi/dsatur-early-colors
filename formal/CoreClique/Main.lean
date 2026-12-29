module
public import CoreClique.Reserve

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

namespace CoreClique
variable {a b c d : V} {l : Fin k}


/-- In a locked trace retain all non-initial pairs, apart from the first
one and colours hit twice by its second vertex. -/
theorem extract (B : Book G f s S e) (big : 10*e+18 ≤ k) :
    ∃ U, G.Clique U ∧ k ≤ U.card + 3*e + 6 := by
  classical
  let E := univ \ (s.image f ∪ large f)
  have size : k ≤ E.card + e + 4 := by
    have := B.large_count
    have := B.two
    have := card_union_le (s.image f) (large f)
    have lim : (univ : Finset (Fin k)).card - (s.image f ∪ large f).card ≤ E.card :=
      le_card_sdiff _ _
    rw [card_univ,Fintype.card_fin] at lim
    omega
  have paid (i) (hi : i ∈ E) : i ∉ s.image f :=
    fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)
  have sm (i) (hi : i ∈ E) : (cls f i).card ≤ 2 := by
    by_contra! h
    exact (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨j,hj,first⟩ := exists_min_image E (fun i => (S i).card) (card_pos.mp (by omega))
  obtain ⟨_,v,eq,L⟩ := B.tr.node j (paid j hj)
  subst j
  obtain ⟨u,eu,uv,full⟩ := Rigid.second B.good L (sm _ hj)
  have H : Pivot G f (S (f v)) v f u := by
    refine ⟨L,fun x _ y ey _ => B.good x y ey,fun _ _ => rfl,
      fun h => L.fresh (mem_image.mpr ⟨u,h,eu⟩),uv,eu,?_⟩
    exact fun z nz hz => (pair_cases (sm _ hj) rfl eu uv z hz).resolve_left nz
  let D := E \ insert (f v) (targets G f u)
  have sub : D ⊆ E := sdiff_subset
  have ds : E.card ≤ D.card + e + 2 := by
    have := B.few_of_full u full
    have := card_insert_le (f v) (targets G f u)
    have z : E.card - (insert (f v) (targets G f u)).card ≤ D.card := le_card_sdiff _ _
    omega
  have get (i) (hi : i ∈ D) : ∃ a b, Arm G f (S (f v)) v u i a b := by
    have pr := sub hi
    have ni := paid i pr
    have fresh : i ∉ (S (f v)).image f := by
      obtain ⟨_,x,hx,Lx⟩ := B.tr.node i ni
      intro h
      have inc := B.earlier (paid _ hj) ni (first _ pr)
      exact Lx.fresh (hx.symm ▸ image_subset_image inc h)
    have diff : i ≠ f v := fun h => (mem_sdiff.mp hi).2 (mem_insert.mpr (.inl h))
    obtain ⟨b,hb,eb⟩ := full i (by rwa [eu])
    obtain ⟨a,ea,ba⟩ := B.another ni eb
    have off : a ∉ G.N u := by
      intro ha
      apply (mem_sdiff.mp hi).2
      exact mem_insert_of_mem (show i ∈ targets G f u from
        mem_filter.mpr ⟨mem_univ _,b,hb,a,ha,ba,eb,ea⟩)
    have pair : Pair f (S (f v)) v f i a b :=
      ⟨fresh,diff,ea,eb,fun h => diff (ea.symm.trans (congrArg f h)),
        fun h => diff (eb.symm.trans (congrArg f h)),ba.symm,
        fun z _ ez => pair_cases (sm i pr) ea eb ba z ez⟩
    exact ⟨a,b,pair,off,hb,H.secondFull pair off⟩
  let : Nonempty V := ⟨v⟩
  choose! A C h using get
  have P : Pool G f s S e v u D A C :=
    ⟨B,H,h,fun i hi => paid i (sub hi),fun i hi => sm i (sub hi),by omega⟩
  obtain ⟨U,cl,bd⟩ := P.clique
  exact ⟨U,cl,by omega⟩

/-- An ordinary clique. The statement includes no constraint on the
two starting vertices of DSATUR. -/
theorem hard_clique (H : G.Hard f) (size : Fintype.card V = 2*k+e)
    (big : 10*e+18 ≤ k) : ∃ U, G.Clique U ∧ k ≤ U.card + 3*e + 6 := by
  obtain ⟨g,s,S,B,_⟩ := assemble H size
  exact extract B big

end CoreClique
end EarlyColors.Graph.Growth
