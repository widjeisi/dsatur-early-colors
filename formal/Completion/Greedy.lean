module
public import Completion.PrefixRoute

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

def Greedy (G : Graph V) (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V) : Prop :=
  ∀ t, t ∉ s.image f → ∀ i ∈ (S t).image f, ∀ q, f q = t →
    ∀ U : Finset V, (U = univ ∨ ∃ j, j ∉ s.image f ∧ U = S j) → q ∈ U →
      ∀ g : V → Fin k, G.Proper g → (∀ u ∈ U, u ≠ q → g u = f u) → g q ≠ i

def History (G : Graph V) (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V)
    (P : Fin k → Finset (Fin k)) : Prop :=
  ∀ v, v ∉ s → ∀ i, (if f v ∈ s.image f then i ∈ P (f v) else i ∈ (S (f v)).image f) →
    ∀ U : Finset V, (U = univ ∨ ∃ j, j ∉ s.image f ∧ U = S j) → v ∈ U →
      ∀ g : V → Fin k, G.Proper g → (∀ u ∈ U, u ≠ v → g u = f u) → g v ≠ i

def RankedPast (P : Fin k → Finset (Fin k)) (A : Finset (Fin k)) :=
  ∀ t ∈ A, ∀ i ∈ P t, i ∈ A ∧ (P i).card < (P t).card

omit [Fintype V] in
theorem pickCheap {P : Fin k → Finset (Fin k)} (hf : G.Proper f) (v : V)
    (h : RankedPast P (s.image f)) :
    ∃ p : V → Fin k, G.Proper p ∧ (∀ u ∈ s, p u = f u) ∧
      (∀ q : V → Fin k, G.Proper q → (∀ u ∈ s, q u = f u) →
      (p v ∉ s.image f → q v ∉ s.image f) ∧ (p v ∈ s.image f → q v ∉ P (p v))) := by
  classical
  let A := (s.image f).filter (fun i => ∃ q : V → Fin k, G.Proper q ∧ (∀ u ∈ s, q u = f u) ∧ q v = i)
  by_cases n : A.Nonempty
  · obtain ⟨i,m,b⟩ := exists_min_image A (fun t => (P t).card) n
    obtain ⟨a,p,hp,e,rfl⟩ := mem_filter.mp m
    refine ⟨p,hp,e,fun q hq kq => ⟨fun bad => False.elim (bad a),fun _ hit => ?_⟩⟩
    obtain ⟨y,z⟩ := h _ a _ hit
    exact z.not_ge (b (q v) (mem_filter.mpr ⟨y,q,hq,kq,rfl⟩))
  refine ⟨f,hf,fun _ _ => rfl,fun q hq kq => ⟨fun _ m =>
    n ⟨q v,mem_filter.mpr ⟨m,q,hq,kq,rfl⟩⟩,fun hv =>
      False.elim (n ⟨f v,mem_filter.mpr ⟨hv,f,hf,fun _ _ => rfl,rfl⟩⟩)⟩⟩

theorem RankedPast.extend {P : Fin k → Finset (Fin k)} {A : Finset (Fin k)}
    (h : RankedPast P A) (b : Fin k) :
    RankedPast (fun i => if i ∈ A then P i else A) (insert b A) := by
  intro t _ i
  by_cases ht : t ∈ A
  · simp only [ht,ite_true]
    intro m
    obtain ⟨u,z⟩ := h _ ht i m
    exact ⟨mem_insert_of_mem u,by simpa [u] using z⟩
  simp only [ht,ite_false]
  intro hi
  refine ⟨mem_insert_of_mem hi,?_⟩
  rw [ite_eq_left hi]
  exact card_lt_card ⟨fun j hj => (h _ hi j hj).1,fun sub =>
    (Nat.lt_irrefl _) (h _ hi i (sub hi)).2⟩

theorem Greedy.touch (A : Greedy G f s S) (good : G.Proper f) (ht : t ∉ s.image f)
    (hi : i ∈ (S t).image f) (eq : f q = t) : Touch G f q i := by
  by_contra no
  let g (x : V) := if x = q then i else f x
  have h : G.Proper g := by
    intro x y e
    have := good x y e
    have a : x = q → f y ≠ i := fun ex ey => no ⟨y,ex ▸ e,ey⟩
    have b : y = q → f x ≠ i := fun ey ex => no ⟨x,ey ▸ G.symm _ _ e,ex⟩
    have n : y ≠ x := fun m => G.loopless x (m ▸ e)
    unfold g
    grind
  exact A _ ht _ hi q eq univ (.inl rfl) (mem_univ _) g h
    (fun x _ ne => by simp [g,ne]) (by simp [g])
end EarlyColors.Graph.Growth
