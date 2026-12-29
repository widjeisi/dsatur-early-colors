module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Basic

@[expose] public section


/- Colors are names of classes in a fixed total coloring. They need not be
   numbered in order of appearance, since only equality is ever inspected. -/
namespace EarlyColors
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {k : ℕ}

structure Graph (V : Type) [DecidableEq V] where
  N : V → Finset V
  loopless : ∀ v, v ∉ N v
  symm : ∀ v w, w ∈ N v → v ∈ N w

namespace Graph
variable (G : Graph V)

def deg (v : V) := (G.N v).card

def Proper (f : V → Fin k) : Prop :=
  ∀ v, ∀ w ∈ G.N v, f w ≠ f v

def Clique (A : Finset V) : Prop :=
  ∀ v ∈ A, ∀ w ∈ A, v ≠ w → w ∈ G.N v

def seen (f : V → Fin k) (s : Finset V) (v : V) : Finset (Fin k) :=
  (G.N v ∩ s).image f

def sat (f : V → Fin k) (s : Finset V) (v : V) : ℕ := (G.seen f s v).card

def Choice (f : V → Fin k) (s : Finset V) (v : V) : Prop :=
  v ∉ s ∧ ∀ u, u ∉ s →
    G.sat f s u ≤ G.sat f s v ∧
    (G.sat f s u = G.sat f s v → G.deg u ≤ G.deg v)

def price (f : V → Fin k) (s : Finset V) (v : V) : ℕ :=
  if f v ∉ s.image f ∧ ((s.image f) \ G.seen f s v).Nonempty then 1 else 0

variable [Fintype V]

/-- All completions with the given partition, with free degree ties. -/
inductive Run (f : V → Fin k) : Finset V → ℕ → Prop where
  | done : Run f univ 0
  | step {s : Finset V} {v : V} {m : ℕ} :
      G.Choice f s v → Run f (insert v s) m → Run f s (G.price f s v + m)

theorem choose (f : V → Fin k) (s : Finset V) (h : s ≠ univ) :
    ∃ v, G.Choice f s v := by
  have h0 : (univ \ s).Nonempty := by
    by_contra hem
    apply h
    ext u
    simp only [mem_univ, iff_true]
    by_contra hn
    exact hem ⟨u, mem_sdiff.mpr ⟨mem_univ _, hn⟩⟩
  obtain ⟨a, ham, ha⟩ := exists_max_image _ (G.sat f s) h0
  let M := (univ \ s).filter (fun u => G.sat f s u = G.sat f s a)
  have hM : M.Nonempty := ⟨a, mem_filter.mpr ⟨ham, rfl⟩⟩
  obtain ⟨v,hv,hd⟩ := exists_max_image M G.deg hM
  obtain ⟨hs, he⟩ := mem_filter.mp hv
  refine ⟨v, (mem_sdiff.mp hs).2, fun u hu => ?_⟩
  have hx : u ∈ univ \ s := mem_sdiff.mpr ⟨mem_univ u, hu⟩
  exact ⟨(ha u hx).trans_eq he.symm, fun e => hd u (mem_filter.mpr ⟨hx, e.trans he⟩)⟩

theorem replay (f : V → Fin k) (s : Finset V) :
    ∃ m, G.Run f s m := by
  by_cases h : s = univ
  · subst s
    exact ⟨0, .done⟩
  obtain ⟨v, hv⟩ := G.choose f s h
  have hy : s.card < (insert v s).card := by simp [hv.1]
  have hz : (insert v s).card ≤ Fintype.card V := card_le_univ _
  obtain ⟨m, hm⟩ := replay f (insert v s)
  exact ⟨_, .step hv hm⟩
termination_by Fintype.card V - s.card
decreasing_by omega

omit [Fintype V] in
theorem price_bound (f : V → Fin k) (s : Finset V) (v : V) :
    G.price f s v + (s.image f).card ≤ ((insert v s).image f).card := by
  rw [image_insert]
  by_cases h : f v ∈ s.image f
  · simp [price, h]
  · rw [card_insert_of_notMem h]
    unfold price
    split <;> omega

theorem cost_bound {f : V → Fin k} {s : Finset V} {m : ℕ} (r : G.Run f s m) :
    m + (s.image f).card ≤ k := by
  induction r with
  | done => simpa using card_finset_fin_le ((univ : Finset V).image f)
  | @step s v m _ _ ih =>
      have hp := G.price_bound f s v
      omega

omit [Fintype V] in
theorem clique_inj {f : V → Fin k} {A : Finset V} (hf : G.Proper f)
    (hA : G.Clique A) : Set.InjOn f (A : Set V) := by
  intro u hu v hv e
  by_contra h
  exact hf u v (hA u hu v hv h) e.symm

omit [Fintype V] in
theorem clique_bound {f : V → Fin k} {A : Finset V} (hf : G.Proper f)
    (hA : G.Clique A) : A.card ≤ k := by
  rw [← card_image_of_injOn (G.clique_inj hf hA)]
  exact card_finset_fin_le _

omit [Fintype V] in
theorem sat_single (f : V → Fin k) (x v : V) :
    G.sat f {x} v = if x ∈ G.N v then 1 else 0 := by
  unfold sat seen
  by_cases e : x ∈ G.N v <;> simp [e]

theorem uncons {f : V → Fin k} {s : Finset V} {m : ℕ}
    (r : G.Run f s m) {u : V} (hu : u ∉ s) :
    ∃ v t, G.Choice f s v ∧ G.Run f (insert v s) t ∧ m = G.price f s v + t := by
  cases r with
  | done => exact False.elim (hu (mem_univ _))
  | step hv next => exact ⟨_, _, hv, next, rfl⟩

theorem tight_initial {f : V → Fin k} {x y : V}
    (he : x ∈ G.N y) (tri : ∃ z, z ∈ G.N x ∧ z ∈ G.N y)
    (hf : G.Proper f) {m : ℕ} (r : G.Run f (insert y {x}) m) :
    m + 3 ≤ k := by
  obtain ⟨z,hzx,hzy⟩ := tri
  have ne : f x ≠ f y := hf y x he
  have sz : z ∉ (insert y {x} : Finset V) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact G.loopless _ hzy
    · exact G.loopless _ hzx
  have cz : G.sat f (insert y {x}) z = 2 := by
    have sub : (insert y {x} : Finset V) ⊆ G.N z := by
      exact insert_subset (G.symm _ _ hzy) (singleton_subset_iff.mpr (G.symm _ _ hzx))
    rw [sat, seen, inter_eq_right.mpr sub]
    simp [ne.symm]
  obtain ⟨v,t,hv,ih,hm⟩ := G.uncons r sz
  have cs : 2 ≤ (G.seen f (insert y {x}) v).card := cz.ge.trans (hv.2 z sz).1
  have excl : f v ∉ G.seen f (insert y {x}) v := by
    rintro h
    obtain ⟨w,hw,eq⟩ := mem_image.mp h
    exact hf v w (mem_inter.mp hw).1 eq
  have ss : G.seen f (insert y {x}) v ⊆ (insert y {x} : Finset V).image f :=
    image_subset_image inter_subset_right
  have sc : ((insert y {x} : Finset V).image f).card = 2 := by simp [ne.symm]
  have eq := eq_of_subset_of_card_le ss (by omega)
  have fresh : f v ∉ (insert y {x} : Finset V).image f := by rwa [← eq]
  have pc : G.price f (insert y {x}) v = 0 := by simp [price,eq]
  have res := G.cost_bound ih
  rw [image_insert,card_insert_of_notMem fresh] at res
  omega

end Graph
end EarlyColors

