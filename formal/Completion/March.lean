module
public import Completion.Switch
@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ} {x y a z : V}
  {S : Finset V} {f : V → Fin k} {ρ : V → ℕ} {d : Bool} {v u : V}

abbrev atSet (x y a z : V) (Q : Finset V) := Q ∪ begin4 x y a z

theorem closed_pick {s : Finset V} (w : G.Win d ρ f s v)
    (hu : u ∉ s) (h : s.image f ⊆ G.seen f s u)
    (few : (G.N u ∩ s).card ≤ (s.image f).card) :
    G.deg u ≤ G.deg v ∧ G.price f s v = 0 := by
  have b := card_le_card h
  change _ ≤ G.sat f s u at b
  have a := w.sat u hu
  have c := sat_all (G := G) (f := f) (s := s) (v := v)
  have e : G.seen f s v = s.image f :=
    eq_of_subset_of_card_le (image_subset_image inter_subset_right) (b.trans a)
  exact ⟨w.tight hu (by omega) (few.trans b),price_all e.symm.subset⟩

namespace Switch
variable (H : G.Switch x y a z S)
include H
theorem advance [Fintype V] (hf : G.Proper f) (same : f z = f x)
    (Q : Finset V) (inside : Q ⊆ S) (ma : f a ∈ Q.image f) {m : ℕ}
    (run : G.Trace d ρ f (atSet x y a z Q) m) : G.Trace d ρ f (atSet x y a z S) m := by
  by_cases e : S ⊆ Q
  · rw [Subset.antisymm e inside]; exact run
  obtain ⟨u,us,uq⟩ := not_subset.mp e
  have off : u ∉ atSet x y a z Q := fun h => (H.separate us) ((mem_union.mp h).resolve_left uq)
  obtain ⟨v,n,w,r,eq⟩ := run.pop off
  obtain ⟨uy,uz,ux,ua⟩ := H.shape _ us
  have near : G.N u ∩ atSet x y a z Q = insert z (insert y Q) := by
    ext b
    have ed (b) (h : b ∈ Q) := H.cl u us b (inside h) (fun e => uq (e.symm ▸ h))
    simp only [atSet,begin4,mem_inter,mem_union,mem_insert,mem_singleton]
    grind
  have cov : (atSet x y a z Q).image f ⊆ G.seen f (atSet x y a z Q) u := by
    rw [seen,near]
    simp only [atSet,begin4,image_union,image_insert,image_singleton]
    intro i hi
    simp only [mem_union,mem_insert,mem_singleton] at *
    rcases hi with h|rfl|rfl|rfl|rfl <;> simp_all
  have few : (G.N u ∩ atSet x y a z Q).card ≤ ((atSet x y a z Q).image f).card := by
    rw [near]
    have inj : Set.InjOn f (insert z (insert y Q) : Finset V) := by
      apply G.clique_inj hf
      intro b hb c hc ne
      simp only [mem_insert] at hb hc
      rcases hb with rfl|rfl|hb <;> rcases hc with rfl|rfl|hc <;> try contradiction
      all_goals first
        | exact H.zy | exact G.symm _ _ H.zy
        | exact G.symm _ _ (H.shape _ (inside hc)).1
        | exact G.symm _ _ (H.shape _ (inside hc)).2.1
        | exact (H.shape _ (inside hb)).1
        | exact (H.shape _ (inside hb)).2.1
        | exact H.cl _ (inside hb) _ (inside hc) ne
    rw [← card_image_of_injOn inj]
    apply card_le_card
    apply image_subset_image
    rw [← near]
    exact inter_subset_right
  obtain ⟨ord,zero⟩ := closed_pick w off cov few
  have o := w.out
  simp only [atSet,begin4,mem_union,mem_insert,mem_singleton,not_or] at o
  have vs : v ∈ S := by
    by_contra no
    exact (H.top _ us _ no o.2.2.2.2 o.2.2.2.1 o.2.2.1 o.2.1).not_ge ord
  have r' : G.Trace d ρ f (atSet x y a z (insert v Q)) m := by
    rw [show m = n by omega]
    simpa only [atSet,insert_union] using r
  exact advance hf same (insert v Q) (insert_subset vs inside) (by simp [ma]) r'
termination_by S.card-Q.card
decreasing_by have := card_insert_of_notMem (show v ∉ Q from fun h => w.out (mem_union_left _ h)); have := card_le_card (insert_subset vs inside); omega

theorem zeroBlock [Fintype V] (hf : G.Proper f) (same : f z = f x)
    (hu : u ∈ S) (eq : f a = f u)
    (best : ∀ v ∈ S, G.deg u ≤ G.deg v → G.deg v ≤ G.deg u ∧ ρ v ≤ ρ u)
    (inj : Function.Injective ρ) {m : ℕ} (run : G.Trace d ρ f ∅ m) :
    G.Trace d ρ f (atSet x y a z S) m := by
  obtain ⟨v,n,w,r,e⟩ := (H.after4 hf same run).pop (H.separate hu)
  obtain ⟨h,l,t⟩ := H.before hf same hu w
  obtain ⟨b,c⟩ := best v h l
  have vu := t b c inj
  subst v
  have pc : G.price f (begin4 x y a z) u = 0 := price_used (by simp [begin4,eq])
  rw [pc,zero_add] at e
  subst m
  apply H.advance hf same {u} (singleton_subset_iff.mpr hu) (by simp [eq])
  simpa only [atSet,singleton_union] using r
end Switch

/-- A genuine one-edge change, and the two extreme optimal costs.
For each injective assignment of priorities the cheap colouring may depend on it. -/
def MaxDrop (G H : Graph V) [Fintype V] (k : ℕ) : Prop :=
  (∃ a y, a ≠ y ∧ a ∉ G.N y ∧ ∀ u v, v ∈ H.N u ↔
    v ∈ G.N u ∨ (u = a ∧ v = y) ∨ (u = y ∧ v = a)) ∧
  (∀ s : Finset V, s.Nonempty → s ≠ univ → ∃ u ∈ s, ∃ v ∈ G.N u, v ∉ s) ∧
  (∀ c, ∀ f : V → Fin c, G.Proper f → k ≤ c) ∧
  (∃ f : V → Fin k, G.Proper f) ∧
  (∀ f : V → Fin k, G.Proper f ↔ H.Proper f) ∧
  (∀ d ρ (f : V → Fin k), G.Proper f → ∀ m, G.Trace d ρ f ∅ m → m+2=k) ∧
  (∀ d (ρ : V → ℕ), Function.Injective ρ → ∃ f : V → Fin k, H.Proper f ∧ H.Trace d ρ f ∅ 0)

def DropAt (k n : ℕ) := ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (G H : Graph W),
  Fintype.card W = n ∧ G.MaxDrop H k

theorem drop_attained {n : ℕ} (h : DropAt k n) : Compact.Attained k n := by
  obtain ⟨W,i,j,G,_,size,_,conn,lb,⟨f,hf⟩,_,cost,_⟩ := h
  refine ⟨W,i,j,G,size,conn,lb,⟨f,hf,G.replay f ∅⟩,?_⟩
  intro f good m r
  obtain ⟨ρ,rt,_⟩ := static_iff.mp r
  exact cost false ρ f good _ rt.trace
end EarlyColors.Graph
