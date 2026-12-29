module
public import EarlyColors.Join

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V W X : Type} [DecidableEq V] [DecidableEq W] [DecidableEq X]
  {G : Graph V} {H : Graph W} {J : Graph X}
  {k n : ℕ} {f : V → Fin k} {ρ : V → ℕ} {s : Finset V} {m : ℕ}
  {e : Fin k → Fin n}

theorem rename_sat (inj : Function.Injective e) (u : V) :
    G.sat (e ∘ f) s u = G.sat f s u := by
  rw [sat,sat,seen,seen,← image_image,card_image_of_injective _ inj]

theorem rename_price (inj : Function.Injective e) (u : V) :
    G.price (e ∘ f) s u = G.price f s u := by
  have mem (a : Fin k) (U : Finset (Fin k)) : e a ∈ U.image e ↔ a ∈ U := by
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩ := mem_image.mp h
      exact inj eq ▸ hb
    exact fun ha => mem_image_of_mem _ ha
  have diff (A B : Finset (Fin k)) :
      (A.image e \ B.image e).Nonempty ↔ (A \ B).Nonempty := by
    constructor
    · rintro ⟨c,hc⟩
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hc
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      exact ⟨z,mem_sdiff.mpr ⟨hz,fun h => hb ((mem _ _).mpr h)⟩⟩
    rintro ⟨z,hz⟩
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
    exact ⟨e z,mem_sdiff.mpr ⟨(mem _ _).mpr ha,fun h => hb ((mem _ _).mp h)⟩⟩
  simp only [price,seen,← image_image,Function.comp_apply,mem,diff]
  have irr {P : Prop} (x y : Decidable P) :
      @ite ℕ P x 1 0 = @ite ℕ P y 1 0 := by rw [Subsingleton.elim x y]
  exact irr _ _

variable [Fintype V] [Fintype W] [Fintype X]

theorem rename_ranked (inj : Function.Injective e) (h : G.Ranked f ρ s m) :
    G.Ranked (e ∘ f) ρ s m := by
  induction h with
  | done => exact .done
  | @step s v m ch rank _ ih =>
    rw [← rename_price inj]
    refine .step ?_ ?_ ih
    · simpa only [Choice,rename_sat inj] using ch
    simpa only [rename_sat inj] using rank

def Play (G : Graph V) (fixed : Bool) (ρ : V → ℕ) (f : V → Fin k) (m : ℕ) :=
  if fixed then G.Ranked f ρ ∅ m else G.Run f ∅ m

def used (f : V → Fin k) := (univ.image f).card

omit [DecidableEq V] in
theorem used_rename (inj : Function.Injective e) : used (e ∘ f) = used f := by
  rw [used,used,← image_image,card_image_of_injective _ inj]

variable {fixed : Bool}
theorem rename_play (inj : Function.Injective e) (h : G.Play fixed ρ f m) :
    G.Play fixed ρ (e ∘ f) m := by
  cases fixed
  · obtain ⟨r,hr,_,_⟩ := static_iff.mp (show G.Run f ∅ m from h)
    exact erase_ranks (rename_ranked inj hr)
  exact rename_ranked inj h

/-- Both minima are taken over all finite palettes, counting only colors
    actually used. The first bound fixes the chromatic number. -/
structure Optimum (G : Graph V) (fixed : Bool) (ρ : V → ℕ) (k b : ℕ) : Prop where
  existsPlay : ∃ n, ∃ f : V → Fin n, G.Proper f ∧ used f = k ∧ G.Play fixed ρ f b
  chi : ∀ n, ∀ f : V → Fin n, G.Proper f → k ≤ used f
  best : ∀ n, ∀ f : V → Fin n, G.Proper f → used f = k → ∀ m, G.Play fixed ρ f m → b ≤ m

namespace Join
variable (j : Join G H J)

theorem split_card (hf : G.Proper f) : used f = used (f ∘ j.l) + used (f ∘ j.r) := by
  have l : part j.l univ = univ := by ext; simp
  have r : part j.r univ = univ := by ext; simp
  rw [used,j.split_used,l,r,card_union_of_disjoint (j.separated hf _ _)]
  rfl

theorem split_play (hf : G.Proper f) (inj : fixed = true → Function.Injective ρ) :
    G.Play fixed ρ f m ↔ ∃ i h, H.Play fixed (ρ ∘ j.l) (f ∘ j.l) i ∧
       J.Play fixed (ρ ∘ j.r) (f ∘ j.r) h ∧ m = i+h := by
  cases fixed
  · exact j.free_iff hf
  have l : part j.l ∅ = ∅ := by ext; simp
  have r : part j.r ∅ = ∅ := by ext; simp
  simpa only [Play,ite_true,l,r] using j.ranked_iff (s:=∅) (m:=m) hf (inj rfl)

omit [Fintype V] in
theorem paste {p : W → Fin k} {q : X → Fin n} (hp : H.Proper p) (hq : J.Proper q) :
    ∃ (a : Fin k → Fin (k+n)) (b : Fin n → Fin (k+n)) (g : V → Fin (k+n)),
      Function.Injective a ∧ Function.Injective b ∧ G.Proper g ∧
      g ∘ j.l = a ∘ p ∧ g ∘ j.r = b ∘ q := by
  classical
  let a (x : Fin k) : Fin (k+n) := ⟨x.val,by omega⟩
  let b (x : Fin n) : Fin (k+n) := ⟨k+x.val,by omega⟩
  have ia : Function.Injective a := fun x y e => Fin.ext (congrArg (@Fin.val (k+n)) e)
  have ib : Function.Injective b := fun x y e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e : k+x.val = k+y.val))
  have sep (x y) : a x ≠ b y := by
    intro e
    have := congrArg Fin.val e
    simp only [a,b] at this
    omega
  let g (v : V) := if h : ∃ w, v = j.l w then a (p h.choose)
    else b (q (((j.cover v).resolve_left h).choose))
  have l (w) : g (j.l w) = a (p w) := by
    have h : ∃ u, j.l w = j.l u := ⟨w,rfl⟩
    unfold g
    rw [dite_eq_left h,← j.linj h.choose_spec]
  have r (x) : g (j.r x) = b (q x) := by
    have h : ¬ ∃ w, j.r x = j.l w := by rintro ⟨w,e⟩; exact j.apart _ _ e.symm
    unfold g
    rw [dite_eq_right h,← j.rinj ((j.cover _).resolve_left h).choose_spec]
  refine ⟨a,b,g,ia,ib,?_,funext l,funext r⟩
  intro v u e
  rcases j.cover v with ⟨w,rfl⟩|⟨x,rfl⟩
  · rw [j.leftN] at e
    rcases mem_union.mp e with e|e
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      rw [l,l]; exact fun h => hp _ _ hi (ia h)
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    rw [l,r]; exact (sep _ _).symm
  rw [j.rightN] at e
  rcases mem_union.mp e with e|e
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp e
    rw [r,r]; exact fun h => hq _ _ hi (ib h)
  obtain ⟨i,_,rfl⟩ := mem_image.mp e
  rw [l,r]; exact sep _ _

theorem additive {a b : ℕ} (inj : fixed = true → Function.Injective ρ)
    (one : H.Optimum fixed (ρ ∘ j.l) k a) (two : J.Optimum fixed (ρ ∘ j.r) n b) :
    G.Optimum fixed ρ (k+n) (a+b) := by
  constructor
  · obtain ⟨_,p,hp,cp,rp⟩ := one.existsPlay
    obtain ⟨_,q,hq,cq,rq⟩ := two.existsPlay
    obtain ⟨e,d,g,ie,id,ok,l,r⟩ := j.paste hp hq
    refine ⟨_,g,ok,?_,(j.split_play ok inj).mpr ⟨a,b,?_,?_,rfl⟩⟩
    · rw [j.split_card ok,l,r,used_rename ie,used_rename id,cp,cq]
    · rw [l]; exact rename_play ie rp
    rw [r]; exact rename_play id rq
  · intro _ g ok
    rw [j.split_card ok]
    exact Nat.add_le_add (one.chi _ _ (j.local_proper ok)) (two.chi _ _ (j.flip.local_proper ok))
  intro _ g ok eq m play
  obtain ⟨i,h,pi,ph,total⟩ := (j.split_play ok inj).mp play
  have lo := j.local_proper ok
  have ro : J.Proper (g ∘ j.r) := j.flip.local_proper ok
  have l := one.chi _ _ lo
  have r := two.chi _ _ ro
  rw [j.split_card ok] at eq
  exact total.symm ▸ Nat.add_le_add (one.best _ _ lo (by omega) i pi)
    (two.best _ _ ro (by omega) h ph)
end Join
end EarlyColors.Graph
