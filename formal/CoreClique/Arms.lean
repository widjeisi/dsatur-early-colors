module
public import CoreClique.Pivot

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

namespace CoreClique
variable {a b c d : V} {l : Fin k}


/-- The order on the two vertices is fixed by the neighbour of the pivot. -/
structure Arm (G : Graph V) (f : V → Fin k) (s : Finset V) (v u : V)
    (i : Fin k) (a b : V) : Prop extends Pair f s v f i a b where
  miss : a ∉ G.N u
  edge : b ∈ G.N u
  full : Full G f b

theorem aligned (H : Pivot G f s v f u)
    (P : Arm G f s v u i a b) (Q : Arm G f s v u j c d)
    (ne : i ≠ j) (thin : j ∉ dense G f i) : d ∈ G.N b := by
  by_contra no
  obtain ⟨r,R,X,old,_⟩ := H.move P.toPair P.miss
  have C := old j c d ne.symm Q.toPair
  have bc := (R.hits C).resolve_right no
  have da : a ∈ G.N d := by
    obtain ⟨r',R',_,old',_⟩ := H.move Q.toPair Q.miss
    exact (R'.hits (old' i a b ne P.toPair)).resolve_right
      (fun e => no (G.symm _ _ e))
  have ac : c ∈ G.N a := by
    obtain ⟨r',R',_,old',_⟩ := R.move C.flip no
    -- The old colour i now consists of a and u.
    exact G.symm _ _ ((R'.hits (old' i a u ne X)).resolve_right (fun e => Q.miss (G.symm _ _ e)))
  have cntA := two_cnt (show Twice G f a j from
    ⟨c,ac,d,G.symm _ _ da,Q.ab,Q.left,Q.right⟩)
  have cntB := one_cnt (show Touch G f b j from ⟨c,bc,Q.left⟩)
  have z := count_two (G := G) (j := j) a b P.left P.right P.ab
  exact thin (mem_filter.mpr ⟨mem_univ _,by omega⟩)

theorem noCross (H : Pivot G f s v f u)
    (P : Arm G f s v u i a b) (Q : Arm G f s v u j c d)
    (ne : i ≠ j) (thin : j ∉ dense G f i) (one : j ∉ targets G f b) :
    c ∉ G.N b := by
  classical
  intro z
  have bd := aligned H P Q ne thin
  exact one (mem_filter.mpr ⟨mem_univ _,c,z,d,bd,Q.ab,Q.left,Q.right⟩)

theorem swapped (thin : j ∉ dense G f i) : i ∉ dense G f j := by
  intro h
  have hh := (mem_filter.mp h).2
  rw [swap] at hh
  exact thin (mem_filter.mpr ⟨mem_univ _,hh⟩)

variable {a₁ b₁ a₂ b₂ : V} {m : Fin k}
omit [Fintype V] in
/-- Four moves of the unpaired vertex. In the last state it misses a
whole class, which would leave the opener alone in its colour. -/
theorem four_moves (H : Pivot G f s v f u)
    (I : Arm G f s v u i a b) (J : Arm G f s v u j c d)
    (L : Arm G f s v u l a₁ b₁) (M : Arm G f s v u m a₂ b₂)
    (ij : i ≠ j) (il : i ≠ l) (im : i ≠ m) (jl : j ≠ l) (jm : j ≠ m)
    (lm : l ≠ m) (cb : b₁ ∉ G.N c) (ab : b₂ ∉ G.N a₁)
    (ba : a₂ ∉ G.N b) (da : a₂ ∉ G.N d) : d ∈ G.N b := by
  by_contra no
  obtain ⟨r,R,_,o₁,_⟩ := H.move I.toPair I.miss
  obtain ⟨r',R',J',o₂,_⟩ := R.move (o₁ _ _ _ ij.symm J.toPair).flip no
  obtain ⟨t,T,_,o₃,_⟩ :=
    R'.move (o₂ _ _ _ jl.symm (o₁ _ _ _ il.symm L.toPair)).flip cb
  obtain ⟨t',T',_,o₄,_⟩ := T.move
    (o₃ _ _ _ lm.symm (o₂ _ _ _ jm.symm (o₁ _ _ _ im.symm M.toPair))).flip ab
  rcases T'.hits (o₄ _ _ _ jm (o₃ _ _ _ jl J')) with e|e
  · exact da (G.symm _ _ e)
  exact ba (G.symm _ _ e)


omit [Fintype V] in
theorem three_moves (H : Pivot G f s v f u)
    (I : Arm G f s v u i a b) (J : Arm G f s v u j c d)
    (M : Arm G f s v u m a₂ b₂)
    (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m)
    (cb : b₂ ∉ G.N c) (ba : a₂ ∉ G.N b) (da : a₂ ∉ G.N d) : d ∈ G.N b := by
  by_contra no
  obtain ⟨r,R,_,o₁,_⟩ := H.move I.toPair I.miss
  obtain ⟨r',R',J',o₂,_⟩ := R.move (o₁ _ _ _ ij.symm J.toPair).flip no
  obtain ⟨t,T,_,o₃,_⟩ :=
    R'.move (o₂ _ _ _ jm.symm (o₁ _ _ _ im.symm M.toPair)).flip cb
  rcases T.hits (o₃ _ _ _ jm J') with e|e
  · exact da (G.symm _ _ e)
  exact ba (G.symm _ _ e)

theorem noEarlyCross (B : Book G f s S e) {pfx : Finset V}
    (H : Pivot G f pfx v f u) (P : Arm G f pfx v u i a b) (Q : Arm G f pfx v u j c d)
    (hi : i ∉ s.image f) (hj : j ∉ s.image f) (pre : (S i).card ≤ (S j).card)
    (ne : i ≠ j) (thin : j ∉ dense G f i) : d ∉ G.N a := by
  intro hit
  have bd := aligned H P Q ne thin
  have old : i ∈ (S j).image f := by
    rcases B.tr.ordered i hi j hj ne with z|z
    · exact z.2
    obtain ⟨_,x,hx,L⟩ := B.tr.node j hj
    exact False.elim (L.fresh (hx.symm ▸ image_subset_image (B.earlier hi hj pre) z.2))
  obtain ⟨_,x,hx,L⟩ := B.tr.node j hj
  have tw : Twice G f d i :=
    ⟨a,G.symm _ _ hit,b,G.symm _ _ bd,P.ab,P.left,P.right⟩
  have sz := extra_edge L B.good old d (Q.right.trans hx.symm) tw
  rw [hx,swap] at sz
  exact thin (mem_filter.mpr ⟨mem_univ _,sz⟩)

end CoreClique
end EarlyColors.Graph.Growth
