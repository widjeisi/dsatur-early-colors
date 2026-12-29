module
public import Completion.Engine
@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ} {x y : V}
  {B : Finset V} {f : V → Fin k}
namespace Frame
variable (H : G.Frame x y B)
include H

theorem chooseBlock {d : Bool} {ρ : V → ℕ} {T : Finset V} (hf : G.Proper f) (sub : T ⊆ B) (hy : y ∈ T)
    {r : V} (hr : r ∈ B) (rt : r ∉ T) {v : V}
    (hv : G.Win d ρ f (insert x T) v) : v ∈ B := by
  have nr : r ≠ y := fun e => rt (e.symm ▸ hy)
  have rx : r ∉ insert x T := by
    simp only [mem_insert,not_or]
    exact ⟨fun e => H.notB (e ▸ hr),rt⟩
  have low : T.card ≤ G.sat f (insert x T) r := by
    have c : T.image f ⊆ G.seen f (insert x T) r := by
      apply image_subset_image
      intro w hw
      exact mem_inter.mpr ⟨H.cl r hr w (sub hw) (fun e => rt (e.symm ▸ hw)),mem_insert_of_mem hw⟩
    have ht := card_le_card c
    rw [card_image_of_injOn (G.clique_inj hf
        (show G.Clique T from fun u hu w hw => H.cl u (sub hu) w (sub hw)))] at ht
    exact ht
  have hvx : v ≠ x := fun e => hv.out (mem_insert.mpr (.inl e))
  have ge := hv.sat r rx
  have hi : T.card ≤ (G.N v ∩ insert x T).card :=
    (low.trans ge).trans card_image_le
  have ct : (insert x T).card = T.card + 1 :=
    card_insert_of_notMem (fun h => H.notB (sub h))
  have strict : (G.N v ∩ insert x T).card < (insert x T).card := by
    apply card_lt_card
    refine ⟨inter_subset_right, fun back => ?_⟩
    have hx := (mem_inter.mp (back (mem_insert_self _ _))).1
    have hy' := (mem_inter.mp (back (mem_insert_of_mem hy))).1
    exact H.one v hx hy'
  have sx : G.sat f (insert x T) v ≤ (G.N v ∩ insert x T).card := card_image_le
  have hit : x ∈ G.N v ∨ y ∈ G.N v := by
    by_cases hx : x ∈ G.N v
    · exact .inl hx
    by_cases hy' : y ∈ G.N v
    · exact .inr hy'
    have lt : (G.N v ∩ insert x T).card < T.card := by
      apply card_lt_card
      constructor
      · intro w hw
        obtain ⟨a,b⟩ := mem_inter.mp hw
        rcases mem_insert.mp b with e|e
        · exact False.elim (hx (e ▸ a))
        · exact e
      · exact fun back => hy' (mem_inter.mp (back hy)).1
    omega
  by_contra out
  exact (H.priority r hr nr v out hvx hit).not_ge (hv.tight rx (by omega) (by
    have hn : G.N r ∩ insert x T ⊆ T := by
      intro w hw
      obtain ⟨m,e⟩ := mem_inter.mp hw
      rcases mem_insert.mp e with rfl|a
      · exact False.elim (H.apart r hr nr m)
      exact a
    exact (card_le_card hn).trans low))

variable [Fintype V] {ρ : V → ℕ} {d : Bool}

theorem march (hf : G.Proper f) (ex : f x ∉ B.image f) (T : Finset V)
    (sub : T ⊆ B) (hy : y ∈ T) {m : ℕ} (r : G.Trace d ρ f (insert x T) m) :
    ∃ n, G.Trace d ρ f (insert x B) n ∧ m + T.card = n + B.card := by
  by_cases eq : B ⊆ T
  · have := Subset.antisymm eq sub; subst T; exact ⟨_,r,rfl⟩
  obtain ⟨u,hu,hut⟩ := not_subset.mp eq
  have ux : u ∉ insert x T := by simp [hut,show u ≠ x from fun e => H.notB (e ▸ hu)]
  obtain ⟨v,n,hv,rest,hm⟩ := r.pop ux
  have vb := H.chooseBlock hf sub hy hu hut hv
  have vt : v ∉ T := fun h => hv.out (mem_insert_of_mem h)
  have nv : v ≠ y := fun e => vt (e.symm ▸ hy)
  have fresh : f v ∉ (insert x T).image f := by
    intro h
    obtain ⟨w,hw,ew⟩ := mem_image.mp h
    rcases mem_insert.mp hw with rfl|a
    · exact ex (mem_image.mpr ⟨_,vb,ew.symm⟩)
    exact vt (G.clique_inj hf H.cl (sub a) vb ew ▸ a)
  have free : f x ∉ G.seen f (insert x T) v := by
    intro h
    obtain ⟨w,hw,ew⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_inter.mp hw
    rcases mem_insert.mp b with rfl|c
    · exact H.apart v vb nv a
    exact ex (mem_image.mpr ⟨_,sub c,ew⟩)
  have pc : G.price f (insert x T) v = 1 :=
    ite_eq_left ⟨fresh,_,mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_insert_self _ _),free⟩⟩
  rw [insert_comm] at rest
  obtain ⟨z,hz,sz⟩ := march hf ex (insert v T) (insert_subset vb sub) (mem_insert_of_mem hy) rest
  rw [card_insert_of_notMem vt] at sz
  exact ⟨_,hz,by omega⟩
termination_by B.card - T.card
decreasing_by have := card_insert_of_notMem vt; have := card_le_card (insert_subset vb sub); omega

theorem block (hf : G.Proper f) (ex : f x ∉ B.image f) {m : ℕ} (r : G.Trace d ρ f ∅ m) :
    ∃ n, G.Trace d ρ f (insert x B) n ∧ m + 1 = n + B.card := by
  have t := r.two H.edge H.first H.second
  rw [pair_comm] at t
  simpa using H.march hf ex {y} (singleton_subset_iff.mpr H.inB) (mem_singleton_self _) t
end Frame

/-- Sufficient conditions for forcing the first four visits after an edge is added.
At the fifth step a designated vertex of the next clique must be selected. -/
structure Switch (G : Graph V) (x y a z : V) (S : Finset V) : Prop where
  xy : y ∈ G.N x
  first : ∀ w, w ≠ x → w ≠ y → G.deg w < G.deg x
  back : G.deg x ≤ G.deg y → ∀ w ∈ G.N y, w ≠ x → G.deg w < G.deg x
  second : ∀ w ∈ G.N x, w ≠ y → G.deg w < G.deg y
  ax : x ∈ G.N a
  ay : y ∈ G.N a
  distinct : z ≠ x
  zx : x ∉ G.N z
  zy : y ∈ G.N z
  za : a ∈ G.N z
  common : ∀ v, x ∈ G.N v → y ∈ G.N v → v = a
  other : ∀ v ∈ G.N a, v ≠ x → v ≠ y → v ≠ z → G.deg v < G.deg z
  apart : ∀ v, v ≠ z → v ≠ x → y ∈ G.N v → a ∉ G.N v
  cl : G.Clique S
  shape : ∀ v ∈ S, y ∈ G.N v ∧ z ∈ G.N v ∧ x ∉ G.N v ∧ a ∉ G.N v
  top : ∀ u ∈ S, ∀ v, v ∉ S → v ≠ x → v ≠ y → v ≠ a → v ≠ z → G.deg v < G.deg u

abbrev begin4 (x y a z : V) : Finset V := {z,a,y,x}

theorem cap_at {s : Finset V} {v : V} {C : Finset V}
    (h : G.N v ∩ s ⊆ C) : G.sat f s v ≤ C.card := card_image_le.trans (card_le_card h)

theorem low_at {s : Finset V} {v : V} {C : Finset V} (h : C ⊆ G.N v ∩ s)
    (inj : Set.InjOn f C) : C.card ≤ G.sat f s v := by
  have b := card_le_card (image_subset_image (f := f) h)
  rwa [card_image_of_injOn inj] at b

theorem price_used {s : Finset V} {v : V} (h : f v ∈ s.image f) : G.price f s v = 0 := by
  simp [price,h]

theorem price_all {s : Finset V} {v : V} (h : s.image f ⊆ G.seen f s v) :
    G.price f s v = 0 := by
  simp [price,sdiff_eq_empty_iff_subset.mpr h]

theorem sat_all {s : Finset V} {v : V} : G.sat f s v ≤ (s.image f).card :=
  card_le_card (image_subset_image inter_subset_right)
end EarlyColors.Graph
