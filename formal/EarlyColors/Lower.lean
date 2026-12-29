module
public import EarlyColors.Guided
public import EarlyColors.First
@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {k : ℕ} {f : V → Fin k} {s : Finset V}

def leftHigh (G : Graph V) (k : ℕ) (s : Finset V) : Finset V :=
  (univ \ s).filter (fun u => k ≤ G.deg u)

theorem high_mem {u : V} :
    u ∈ G.leftHigh k s ↔ u ∉ s ∧ k ≤ G.deg u := by simp [leftHigh]

theorem room {s : Finset V} {f : V → Fin k} (good : G.Partial s f)
    (capacity : (s.image f).card + (G.leftHigh k s).card ≤ k) :
    ∃ g, G.Proper g ∧ ∀ w ∈ s, g w = f w := by
  by_cases done : s = univ
  · subst s
    exact ⟨f,fun u v e => good u (mem_univ _) v (mem_univ _) e,fun _ _ => rfl⟩
  have step : ∃ w, w ∉ s ∧ G.sat f s w < k ∧
      (w ∈ G.leftHigh k s ∨ G.leftHigh k s = ∅) := by
    by_cases live : (G.leftHigh k s).Nonempty
    · obtain ⟨w,wh⟩ := live
      have pos := card_pos.mpr (show (G.leftHigh k s).Nonempty from ⟨w,wh⟩)
      have le : G.sat f s w ≤ (s.image f).card :=
        card_le_card (image_subset_image inter_subset_right)
      exact ⟨w,(high_mem.mp wh).1,by omega,.inl wh⟩
    · have out : ∃ w, w ∉ s := by
        by_contra no
        apply done
        ext u
        simp only [mem_univ,iff_true]
        by_contra h
        exact no ⟨u,h⟩
      obtain ⟨w,ws⟩ := out
      have low : G.deg w < k := by
        by_contra h
        exact live ⟨w,high_mem.mpr ⟨ws,by omega⟩⟩
      have le : G.sat f s w ≤ G.deg w :=
        card_image_le.trans (card_le_card inter_subset_left)
      exact ⟨w,ws,le.trans_lt low,.inr (not_nonempty_iff_eq_empty.mp live)⟩
  obtain ⟨w,ws,sat,reason⟩ := step
  obtain ⟨g,hg,fix⟩ := add_color good ws sat
  have less : G.leftHigh k (insert w s) = (G.leftHigh k s).erase w := by
    ext t
    simp only [high_mem,mem_insert,mem_erase]
    tauto
  have cap : ((insert w s).image g).card + (G.leftHigh k (insert w s)).card ≤ k := by
    rw [less]
    rcases reason with yes | none
    · have e := image_congr fix
      rw [card_erase_of_mem yes,image_insert,e]
      have pos := card_pos.mpr (show (G.leftHigh k s).Nonempty from ⟨w,yes⟩)
      have b := card_insert_le (g w) (s.image f)
      omega
    · rw [none,erase_empty,card_empty,Nat.add_zero]
      exact card_finset_fin_le _
  have add := card_insert_of_notMem ws
  have lim := card_le_univ (insert w s)
  obtain ⟨p,hp,keep⟩ := room hg cap
  exact ⟨p,hp,fun v hv => (keep v (mem_insert_of_mem hv)).trans (fix v hv)⟩
termination_by Fintype.card V - s.card
decreasing_by omega

theorem few_high (hk : 3 ≤ k) (n : Fintype.card V < 2*k) {x : V} (first : G.First x)
    (low : ∀ y ∈ G.N x, G.deg y < k) : G.Flexible k x := by
  intro S v d f link ds _ _ good two
  apply room good
  by_cases big : k ≤ G.deg x
  · have sub : G.leftHigh k (insert v S) ⊆ univ \ insert x (G.N x) := by
      intro z hz
      obtain ⟨out,high⟩ := high_mem.mp hz
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro inc
      rcases mem_insert.mp inc with e|e
      · subst z
        exact out (mem_insert_of_mem link.1)
      exact (low z e).not_ge high
    have b := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
        card_insert_of_notMem (G.loopless x)] at b
    unfold deg at big
    omega
  · have no : G.leftHigh k (insert v S) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      exact big ((high_mem.mp hu).2.trans (first u))
    rw [no,card_empty]; omega

theorem run_from_flexible {ρ : V → ℕ} (hk : 3 ≤ k)
    (conn : G.Connected) (no2 : ¬ ∃ c : V → Fin 2, G.Proper c)
    (inj : Function.Injective ρ) {x : V} (flex : G.Flexible k x)
    {f : V → Fin k} (head : G.Top f ∅ ρ x) :
    ∃ (g : V → Fin k) (m : ℕ), G.Proper g ∧ G.Ranked g ρ ∅ m ∧ m+3 ≤ k := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  have linked : G.Linked {x} x := by
    refine ⟨mem_singleton_self _,fun P p _ u hu => ?_⟩
    exact (mem_singleton.mp hu).symm ▸ p
  have ok : G.Partial {x} (fun _ => a) := by
    intro u hu w hw edge
    rw [mem_singleton.mp hu,mem_singleton.mp hw] at edge
    exact False.elim (G.loopless _ edge)
  have low (w) : G.sat (fun _ => a) {x} w ≤ 1 := by
    rw [sat_single]; split <;> omega
  obtain ⟨g,m,hg,_,r,lim⟩ := guided no2 conn ne inj flex linked ok
    (fun _ _ => .inl rfl) (fun w _ hi => False.elim (by have := low w; omega))
  have t := top_same (g := g) head (by simp)
  have pc : G.price g ∅ x = 0 := by simp [price]
  exact ⟨g,_,hg,.step t.1 t.2 r,by omega⟩

/-- A lower bound even when one fixed order of ranks is hard. -/
theorem order_lower (hk : 3 ≤ k) (conn : G.Connected)
    (no2 : ¬ ∃ c : V → Fin 2, G.Proper c) (hf : G.Proper f)
    {ρ : V → ℕ} (inj : Function.Injective ρ)
    (hard : ∀ g : V → Fin k, G.Proper g → ∀ m, G.Ranked g ρ ∅ m → m+2=k) :
    2*k ≤ Fintype.card V := by
  by_contra short
  have enough : 2 ≤ Fintype.card V := by
    by_contra small
    apply no2
    refine ⟨fun _ => 0,?_⟩
    intro u v e
    have ne : v ≠ u := fun eq => G.loopless _ (eq ▸ e)
    have h := card_le_univ ({v,u} : Finset V)
    simp [ne] at h
    omega
  have someV : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨z,_⟩ := someV
  have empty : (∅ : Finset V) ≠ univ := fun e => notMem_empty z (e.symm ▸ mem_univ z)
  obtain ⟨x,top⟩ := G.choose_rank f ∅ empty inj
  have first : G.First x := fun t =>
    (top.1.2 t (notMem_empty _)).2 (by simp [sat,seen])
  have one : ({x} : Finset V) ≠ univ := by
    intro e
    have h := congrArg Finset.card e
    rw [card_singleton,card_univ] at h
    omega
  obtain ⟨y,next⟩ := G.choose_rank f {x} one inj
  obtain ⟨w,out,u,ux,adj⟩ := conn _ (singleton_nonempty _) one
  have ex := mem_singleton.mp ux
  subst u
  have xy : x ∈ G.N y := by
    by_contra no
    have le := (next.1.2 w out).1
    simp [sat_single,adj,no] at le
  have ybest (t) (ht : t ∈ G.N x) : G.deg t ≤ G.deg y := by
    have neq : t ≠ x := fun e => G.loopless x (e ▸ ht)
    exact (next.1.2 t (by simp [neq])).2 (by simp [sat_single,xy,G.symm _ _ ht])
  have dj : Disjoint (G.N x) (G.N y) := by
    apply disjoint_left.mpr
    intro t tx ty
    obtain ⟨m,tail⟩ := G.ranked_replay f (insert y {x}) inj
    have c3 := G.tight_initial xy ⟨t,tx,ty⟩ hf (erase_ranks tail)
    have c2 := hard f hf _ (.step top.1 top.2 (.step next.1 next.2 tail))
    simp only [insert_empty_eq] at c2
    have p0 : G.price f ∅ x = 0 := by simp [price]
    have p1 : G.price f {x} y = 0 := by simp [price,seen,xy]
    omega
  have sum : G.deg x + G.deg y ≤ Fintype.card V := by
    unfold deg; rw [← card_union_of_disjoint dj]; exact card_le_univ _
  have dy := first y
  have low : ∀ t ∈ G.N x, G.deg t < k := fun t ht => (ybest t ht).trans_lt (by omega)
  obtain ⟨g,m,hg,r,b⟩ := run_from_flexible hk conn no2 inj
    (few_high hk (by omega) first low) top
  have eq := hard g hg m r
  omega
end EarlyColors.Graph
