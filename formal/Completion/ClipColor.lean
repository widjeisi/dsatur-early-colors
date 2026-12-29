module
public import Completion.TripleResult

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

/-- Every proper k-colouring of a k-chromatic graph is surjective. -/
theorem all_used (chi : ∀ c, ∀ p : V → Fin c, G.Proper p → k ≤ c)
    (ok : G.Proper f) (i : Fin k) : ∃ v, f v = i := by
  let U := univ.image f
  let g : V → U := fun v => ⟨f v,mem_image_of_mem _ (mem_univ _)⟩
  let e := Fintype.equivFin U
  have low := chi _ (fun v => e (g v)) (by
    intro v w h eq
    exact ok v w h (congrArg Subtype.val (e.injective eq)))
  rw [Fintype.card_coe] at low
  have eq := eq_of_subset_of_card_le (subset_univ U) (by simpa using low)
  obtain ⟨v,_,a⟩ := mem_image.mp (show i ∈ U by rw [eq];simp)
  exact ⟨v,a⟩

omit [Fintype V] in
theorem sparse_labels (G : Graph V) (U L : Finset V)
    (few : (∑ v ∈ U, (G.N v ∩ U).card) < L.card^2) :
    ∃ p : V → V, (∀ w ∈ U, p w ∈ L) ∧ ∀ w ∈ U, ∀ u ∈ U, u ∈ G.N w → p u ≠ p w := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases pop : U.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp pop]
      exact ⟨id, by simp⟩
    have low : ∃ w ∈ U, (G.N w ∩ U).card < L.card := by
      by_contra! bad
      obtain ⟨v,h⟩ := pop
      have m := (bad v h).trans (card_le_card inter_subset_right)
      have q := sum_le_sum bad
      rw [sum_const,smul_eq_mul] at q
      rw [pow_two] at few
      exact few.not_ge ((Nat.mul_le_mul_right _ m).trans q)
    obtain ⟨v,h,low⟩ := low
    have sub := erase_subset v U
    obtain ⟨p,a,b⟩ := ih (U.erase v) (erase_ssubset h) (by
      have q : (∑ w ∈ U.erase v, (G.N w ∩ U.erase v).card) ≤
          ∑ w ∈ U.erase v, (G.N w ∩ U).card :=
        sum_le_sum fun _ _ => card_le_card (inter_subset_inter (Subset.refl _) sub)
      exact lt_of_le_of_lt (q.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))) few)
    obtain ⟨c,cl,free⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_image_le (f:=p)) low)
    refine ⟨fun w => if w = v then c else p w,?_,?_⟩
    · intro w m
      dsimp only;split
      · exact cl
      rename_i ne
      exact a _ (mem_erase.mpr ⟨ne,m⟩)
    intro w m u n adj
    dsimp only;split_ifs with e d d
    · subst w;subst u;exact (G.loopless _ adj).elim
    · subst u;intro eq;exact free (mem_image.mpr ⟨w,mem_inter.mpr ⟨G.symm _ _ adj,m⟩,eq.symm⟩)
    · subst w;intro eq;exact free (mem_image.mpr ⟨u,mem_inter.mpr ⟨adj,n⟩,eq⟩)
    exact b w (mem_erase.mpr ⟨d,m⟩) u (mem_erase.mpr ⟨e,n⟩) adj

def CompleteAcross (G : Graph V) (R : V → V → Prop) (U : Finset V) :=
  ∀ w ∈ U, ∀ v ∈ U, w ≠ v → ∀ r, R w r → ∀ z, R v z → z ∈ G.N r

/- Pair nonadjacent representatives. Each pair releases one label for the witnesses. -/
omit [Fintype V] in
theorem pair_labels (G : Graph V) (R : V → V → Prop) (B : Finset V)
    (pop : ∀ w ∈ B, ∃ r, R w r) :
    ∃ (U Z : Finset V) (r p : V → V), U ⊆ B ∧ Z ⊆ B ∧ B.card = U.card + 2*Z.card ∧
    CompleteAcross G R U ∧ (∀ w ∈ B, R w (r w) ∧ p w ∈ B \ Z) ∧
    (∀ w ∈ B, ∀ v ∈ B, r v ∈ G.N (r w) → p v ≠ p w) := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases all : CompleteAcross G R B
    · let r := fun w => if h : w ∈ B then (pop w h).choose else w
      refine ⟨B,∅,r,id,Subset.refl _,empty_subset _,by simp,all,?_,?_⟩
      · intro w h
        exact ⟨by simpa [r,h] using (pop w h).choose_spec,by simpa using h⟩
      intro w _ v _ adj eq
      change v = w at eq
      subst v
      exact G.loopless _ adj
    unfold CompleteAcross at all
    push Not at all
    obtain ⟨w,m,u,n,ne,x,hx,y,hy,no⟩ := all
    let A := (B.erase w).erase u
    have old : ∀ z, z ∈ A ↔ z ≠ u ∧ z ≠ w ∧ z ∈ B := by simp [A]
    have sub : A ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
    have size : B.card = A.card + 2 := by
      have q := card_pos.mpr ⟨u,show u ∈ B.erase w from mem_erase.mpr ⟨ne.symm,n⟩⟩
      unfold A
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,n⟩),card_erase_of_mem m]
      rw [card_erase_of_mem m] at q
      omega
    obtain ⟨U,Z,r,p,d,e,c,k,b,l⟩ := ih A (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,by intro eq; rw [eq] at size;omega⟩) (fun z h => pop z (sub h))
    have free : u ∉ Z := fun h => ((old _).mp (e h)).1 rfl
    have out : w ∉ Z := fun h => ((old _).mp (e h)).2.1 rfl
    let r' := fun z => if z = w then x else if z = u then y else r z
    let p' := fun z => if z = w ∨ z = u then w else p z
    refine ⟨U,insert u Z,r',p',d.trans sub,insert_subset n (e.trans sub),?_,k,?_,?_⟩
    · rw [card_insert_of_notMem free];omega
    · intro z h
      by_cases zw : z = w
      · subst z;simpa [r',p',hx,ne,out] using m
      by_cases zu : z = u
      · subst z;simpa [r',p',hy,ne,ne.symm,out] using m
      obtain ⟨q,g⟩ := b z ((old _).mpr ⟨zu,zw,h⟩)
      obtain ⟨t,j⟩ := mem_sdiff.mp g
      exact ⟨by simpa [r',zw,zu] using q,by
        simp [p',zw,zu,sub t,((old _).mp t).1,j]⟩
    have alt (z) (h : z ∈ B) :
        (p' z = w ∧ (r' z = x ∨ r' z = y)) ∨
        (p' z ≠ w ∧ p' z = p z ∧ r' z = r z ∧ z ∈ A) := by
      by_cases zw : z = w
      · simp [r',p',zw]
      by_cases zu : z = u
      · simp [r',p',zu,ne.symm]
      have g := (old _).mpr ⟨zu,zw,h⟩
      have a := ((old _).mp (mem_sdiff.mp (b z g).2).1).2.1
      exact .inr (by simp [p',r',zw,zu,a,g])
    intro v h z j adj eq
    have f := alt v h
    have t := alt z j
    have rev : x ∉ G.N y := fun h => no (G.symm _ _ h)
    have := G.loopless x
    have := G.loopless y
    have ll := l v
    grind
end EarlyColors.Graph.Growth
