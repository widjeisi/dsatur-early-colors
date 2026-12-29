module
public import EarlyColors.Fixed
public import EarlyColors.Join

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {n i j l r : ℤ} {p : ℤ → V}
  {u v w x y z : V} {s : Finset V} {k : ℕ} {f : V → Fin k}

/-- A square of a cycle, indexed by consecutive integers modulo n. -/
structure Square (G : Graph V) (n : ℤ) (p : ℤ → V) : Prop where
  length : 6 ≤ n
  next : ∀ i, p (i+n) = p i
  unique : ∀ i j, i < j+n → j < i+n → p i = p j → i = j
  cover : ∀ l v, ∃ i, l ≤ i ∧ i < l+n ∧ p i = v
  edges : ∀ i v, v ∈ G.N (p i) ↔ v = p (i-2) ∨ v = p (i-1) ∨ v = p (i+1) ∨ v = p (i+2)

namespace Square
variable (Q : G.Square n p)
include Q

theorem adj (h : i < j+n) (g : j < i+n) :
    p j ∈ G.N (p i) ↔
    j=i-2 ∨ j=i-1 ∨ j=i+1 ∨ j=i+2 ∨ j=i-2+n ∨ j=i-1+n ∨ j+n=i+1 ∨ j+n=i+2 := by
  have len := Q.length
  have test (t) (a : i-2 ≤ t) (b : t ≤ i+2) (e : p j = p t) :
      j=t ∨ j=t+n ∨ j+n=t := by
    by_cases left : j < t+n
    · by_cases right : t < j+n
      · exact .inl (Q.unique _ _ left right e)
      exact .inr (.inr (Q.unique _ _ (by omega) (by omega) ((Q.next j).trans e)))
    exact .inr (.inl (Q.unique _ _ (by omega) (by omega) (e.trans (Q.next t).symm)))
  rw [Q.edges]
  constructor
  · rintro (e|e|e|e)
    · have := test (i-2) (by omega) (by omega) e; omega
    · have := test (i-1) (by omega) (by omega) e; omega
    · have := test (i+1) (by omega) (by omega) e; omega
    have := test (i+2) (by omega) (by omega) e; omega
  rintro (e|e|e|e|e|e|e|e)
  · exact .inl (congrArg p e)
  · exact .inr (.inl (congrArg p e))
  · exact .inr (.inr (.inl (congrArg p e)))
  · exact .inr (.inr (.inr (congrArg p e)))
  · rw [e,Q.next]; simp
  · rw [e,Q.next]; simp
  · exact .inr (.inr (.inl ((Q.next _).symm.trans (congrArg p e))))
  exact .inr (.inr (.inr ((Q.next _).symm.trans (congrArg p e))))

theorem consecutive (i : ℤ) : p (i+1) ∈ G.N (p i) ∧ p (i+2) ∈ G.N (p i) :=
  ⟨(Q.edges _ _).mpr (by simp),(Q.edges _ _).mpr (by simp)⟩

theorem shared (e : y ∈ G.N x) : ∃ z, z ∈ G.N x ∧ z ∈ G.N y := by
  obtain ⟨i,_,_,rfl⟩ := Q.cover 0 x
  rcases (Q.edges i y).mp e with rfl|rfl|rfl|rfl
  · exact ⟨p (i-1),(Q.edges _ _).mpr (by simp),(Q.edges _ _).mpr (by
      right; right; left; congr 1; omega)⟩
  · exact ⟨p (i+1),(Q.consecutive _).1,(Q.edges _ _).mpr (by
      right; right; right; congr 1; omega)⟩
  · exact ⟨p (i+2),(Q.consecutive _).2,(Q.edges _ _).mpr (by
      right; right; left; congr 1; omega)⟩
  exact ⟨p (i+1),(Q.consecutive _).1,(Q.edges _ _).mpr (by
    right; left; congr 1; omega)⟩

theorem periodic (hc : G.Proper f) (small : k ≤ 3) (i : ℤ) : f (p (i+3)) = f (p i) := by
  have edge (u v : ℤ) (h : u<v) (d : v≤u+2) : f (p v) ≠ f (p u) := by
    apply hc
    rw [Q.edges]
    rcases (show v=u+1 ∨ v=u+2 by omega) with e|e <;> simp [e]
  have e1 := edge i (i+1) (by omega) (by omega)
  have e2 := edge i (i+2) (by omega) (by omega)
  have e3 := edge (i+1) (i+2) (by omega) (by omega)
  have e4 := edge (i+1) (i+3) (by omega) (by omega)
  have e5 := edge (i+2) (i+3) (by omega) (by omega)
  by_contra ne
  have lim := card_finset_fin_le ({f (p (i+3)),f (p (i+2)),f (p (i+1)),f (p i)} : Finset (Fin k))
  simp [e1,e2,e3,e4,e5,ne] at lim
  omega

theorem lower (hc : G.Proper f) : 3 ≤ k ∧ (n%3 ≠ 0 → 4 ≤ k) := by
  have tri : G.Clique {p 0,p 1,p 2} := by
    have a : p 1 ∈ G.N (p 0) := (Q.consecutive 0).1
    have b : p 2 ∈ G.N (p 0) := (Q.consecutive 0).2
    have c : p 2 ∈ G.N (p 1) := (Q.consecutive 1).1
    have := G.symm _ _ a; have := G.symm _ _ b; have := G.symm _ _ c
    intro u hu v hv diff
    simp only [mem_insert,mem_singleton] at hu hv
    grind
  have len := Q.length
  have d (u v : ℤ) (a : 0 ≤ u) (b : u < v) (c : v ≤ 2) : p u ≠ p v :=
    fun e => by have := Q.unique u v (by omega) (by omega) e; omega
  have three := G.clique_bound hc tri
  simp [d 0 1 (by decide) (by decide) (by decide),d 0 2 (by decide) (by decide) (by decide),
    d 1 2 (by decide) (by decide) (by decide)] at three
  refine ⟨three,?_⟩
  intro rem
  by_contra short
  have period (i : ℤ) (hi : 0 ≤ i) : f (p i) = f (p (i%3)) := by
    have shift (m : ℕ) (l : ℤ) : f (p (l+3*m)) = f (p l) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show l+3*((m+1 : ℕ) : ℤ) = (l+3*m)+3 by omega,Q.periodic hc (by omega),ih]
    exact (congrArg (fun w => f (p w))
      (show i = i%3+3*((i/3).toNat : ℤ) by omega)).trans (shift _ _)
  have e := period n (by omega)
  rw [show p n = p 0 from (by simpa using Q.next 0)] at e
  exact hc (p (n%3)) _ (G.symm _ _ ((Q.edges 0 _).mpr
    (by rcases (show n%3=1 ∨ n%3=2 by omega) with z|z <;> simp [z]))) e

theorem word (cap : 3 ≤ k) (extra : n%3 ≠ 0 → 4 ≤ k) :
    ∃ f : V → Fin k, G.Proper f := by
  have len := Q.length
  choose pos bounds using Q.cover 0
  let col (i : ℤ) := if i < 4*(n%3) then i%4 else (i - 4*(n%3))%3
  have less (i : ℤ) (hi : 0 ≤ i) : (col i).toNat < k := by
    by_cases rem : n%3 = 0
    · unfold col; split <;> omega
    have := extra rem
    unfold col; split <;> omega
  refine ⟨fun v => ⟨_,less (pos v) (bounds v).1⟩,?_⟩
  intro u v edge eq
  obtain ⟨au,bu,eu⟩ := bounds u
  obtain ⟨av,bv,ev⟩ := bounds v
  rw [← eu,← ev] at edge
  have e := (Q.adj (by omega : pos u < pos v+n) (by omega)).mp edge
  have c : (col (pos v)).toNat = (col (pos u)).toNat := congrArg Fin.val eq
  unfold col at c
  have rem : n%3 = 0 ∨ (n%3 = 1 ∧ n ≥ 7) ∨ (n%3=2 ∧ n≥8) := by omega
  split_ifs at c <;> rcases rem with a|a|a <;> omega

end Square
end EarlyColors.Graph
