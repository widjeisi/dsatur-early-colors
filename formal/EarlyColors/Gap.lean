module
public import EarlyColors.Circle

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {n i j l r : ℤ} {p : ℤ → V}
  {u v w x y z : V} {s : Finset V} {k : ℕ} {f : V → Fin k}


structure Gap (G : Graph V) (n : ℤ) (p : ℤ → V) (s : Finset V) (l r : ℤ) : Prop where
  sq : G.Square n p
  range : ∀ v, v ∉ s ↔ ∃ i, l ≤ i ∧ i ≤ r ∧ p i = v
  len : l < r
  space : r-l+4 ≤ n

namespace Gap
variable (h : G.Gap n p s l r)
include h

theorem out (lo : l ≤ i) (hi : i ≤ r) : p i ∉ s := (h.range _).mpr ⟨i,lo,hi,rfl⟩

theorem inside (near : r-n < i) (far : i < l+n) (outside : i < l ∨ r < i) : p i ∈ s := by
  by_contra miss
  obtain ⟨j,lo,hi,e⟩ := (h.range _).mp miss
  have := h.sq.unique j i (by omega) (by omega) e
  omega

theorem left (long : l+2 ≤ r) : G.Gap n p (insert (p l) s) (l+1) r := by
  have bd := h.space
  refine ⟨h.sq,?_,by omega,by omega⟩
  intro v
  rw [mem_insert,not_or,h.range]
  constructor
  · rintro ⟨ne,j,lo,hi,rfl⟩
    exact ⟨j,by by_contra a; exact ne (congrArg p (by omega)),hi,rfl⟩
  rintro ⟨j,lo,hi,rfl⟩
  exact ⟨fun e => by have := h.sq.unique j l (by omega) (by omega) e; omega,
    j,by omega,hi,rfl⟩

theorem right (long : l+2 ≤ r) : G.Gap n p (insert (p r) s) l (r-1) := by
  have bd := h.space
  refine ⟨h.sq,?_,by omega,by omega⟩
  intro v
  rw [mem_insert,not_or,h.range]
  constructor
  · rintro ⟨ne,j,lo,hi,rfl⟩
    exact ⟨j,lo,by by_contra a; exact ne (congrArg p (by omega)),rfl⟩
  rintro ⟨j,lo,hi,rfl⟩
  exact ⟨fun e => by have := h.sq.unique j r (by omega) (by omega) e; omega,
    j,lo,by omega,rfl⟩

theorem borders : p (l-2) ∈ s ∧ p (l-1) ∈ s ∧ p (r+1) ∈ s ∧ p (r+2) ∈ s := by
  have := h.len; have := h.space
  exact ⟨h.inside (by omega) (by omega) (by omega),h.inside (by omega) (by omega) (by omega),
    h.inside (by omega) (by omega) (by omega),h.inside (by omega) (by omega) (by omega)⟩

theorem ends (long : l+2 ≤ r) (f : V → Fin k) :
    G.seen f s (p l) = {f (p (l-2)),f (p (l-1))} ∧
    G.seen f s (p r) = {f (p (r+1)),f (p (r+2))} := by
  obtain ⟨a,b,c,d⟩ := h.borders
  have l1 : p (l-1) ∈ G.N (p l) := (h.sq.edges _ _).mpr (by simp)
  have l2 : p (l-2) ∈ G.N (p l) := (h.sq.edges _ _).mpr (by simp)
  have r1 := (h.sq.consecutive r).1
  have r2 := (h.sq.consecutive r).2
  constructor
  · ext t
    simp only [seen,mem_image,mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨u,⟨e,us⟩,rfl⟩
      rcases (h.sq.edges _ _).mp e with eq|eq|eq|eq
      · exact .inl (congrArg f eq)
      · exact .inr (congrArg f eq)
      · exact False.elim (h.out (i:=l+1) (by omega) (by omega) (eq ▸ us))
      exact False.elim (h.out (i:=l+2) (by omega) (by omega) (eq ▸ us))
    rintro (rfl|rfl)
    · exact ⟨_,⟨l2,a⟩,rfl⟩
    exact ⟨_,⟨l1,b⟩,rfl⟩
  ext t
  simp only [seen,mem_image,mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨u,⟨e,us⟩,rfl⟩
    rcases (h.sq.edges _ _).mp e with eq|eq|eq|eq
    · exact False.elim (h.out (i:=r-2) (by omega) (by omega) (eq ▸ us))
    · exact False.elim (h.out (i:=r-1) (by omega) (by omega) (eq ▸ us))
    · exact .inl (congrArg f eq)
    exact .inr (congrArg f eq)
  rintro (rfl|rfl)
  · exact ⟨_,⟨r1,c⟩,rfl⟩
  exact ⟨_,⟨r2,d⟩,rfl⟩

theorem endpoint (long : l+2 ≤ r) (proper : G.Partial s f)
    (tie : l+2 = r → f (p (l-1)) = f (p (r+1))) (best : G.Choice f s v) :
    v = p l ∨ v = p r := by
  obtain ⟨a,b,_,_⟩ := h.borders
  have diff : f (p (l-2)) ≠ f (p (l-1)) :=
    proper _ b _ a ((h.sq.edges _ _).mpr (by right; left; congr 1; omega))
  have high := (best.2 (p l) (h.out (by omega) (by omega))).1
  rw [sat,(h.ends long f).1] at high
  simp only [card_insert_of_notMem (by simp [diff] : f (p (l-2)) ∉ ({f (p (l-1))} : Finset _)),card_singleton] at high
  obtain ⟨j,lo,hi,rfl⟩ := (h.range v).mp best.1
  by_cases jl : j=l
  · exact .inl (congrArg p jl)
  by_cases jr : j=r
  · exact .inr (congrArg p jr)
  have outside (u) (hu : u ∈ G.N (p j) ∩ s) :
      (j=l+1 ∧ u=p (l-1)) ∨ (j=r-1 ∧ u=p (r+1)) := by
    obtain ⟨e,us⟩ := mem_inter.mp hu
    have dead (i) (eq : u=p i) (left : l ≤ i) (right : i ≤ r) :=
      h.out left right (eq ▸ us)
    rcases (h.sq.edges _ _).mp e with eq|eq|eq|eq
    · have h1 : j=l+1 := by by_contra bad; exact dead _ eq (by omega) (by omega)
      exact .inl ⟨h1,eq.trans (congrArg p (by omega))⟩
    · exact False.elim (dead _ eq (by omega) (by omega))
    · exact False.elim (dead _ eq (by omega) (by omega))
    have h1 : j=r-1 := by by_contra bad; exact dead _ eq (by omega) (by omega)
    exact .inr ⟨h1,eq.trans (congrArg p (by omega))⟩
  have low : G.sat f s (p j) ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    rcases outside u hu with ⟨e,rfl⟩|⟨e,rfl⟩ <;> rcases outside w hw with ⟨t,rfl⟩|⟨t,rfl⟩
    · rfl
    · exact tie (by omega)
    · exact (tie (by omega)).symm
    rfl
  omega

end Gap
end EarlyColors.Graph
