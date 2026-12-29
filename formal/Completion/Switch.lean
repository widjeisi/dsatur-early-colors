module
public import Completion.Blocks
@[expose] public section
namespace EarlyColors.Graph.Switch
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ} {x y a z : V}
  {S : Finset V} {f : V → Fin k} {ρ : V → ℕ} {d : Bool} {v u : V}
  (H : G.Switch x y a z S)

include H
theorem facts : x ≠ y ∧ a ≠ x ∧ a ≠ y ∧ z ≠ a ∧ z ≠ x ∧ z ≠ y := by
  have ne (u v : V) (e : v ∈ G.N u) : u ≠ v := fun h => G.loopless u (h ▸ e)
  exact ⟨ne _ _ H.xy,ne _ _ H.ax,ne _ _ H.ay,ne _ _ H.za,
    H.distinct,ne _ _ H.zy⟩

theorem third (hf : G.Proper f) (w : G.Win d ρ f {y,x} v) : v = a := by
  have h := H.facts
  have t := w.sat a (by simp [h.2.1,h.2.2.1])
  have b : G.sat f {y,x} a = 2 := by simp [Graph.sat,seen,H.ax,H.ay,hf x y H.xy]
  have e := (b.ge.trans t).trans (show G.sat f {y,x} v ≤ (G.N v ∩ {y,x}).card from card_image_le)
  have incl := eq_of_subset_of_card_le inter_subset_right
    (show ({y,x} : Finset V).card ≤ (G.N v ∩ {y,x}).card by rw [card_pair h.1.symm]; exact e)
  have sub : ({y,x} : Finset V) ⊆ G.N v := inter_eq_right.mp incl
  exact H.common _ (sub (by simp)) (sub (by simp))

theorem fourth (hf : G.Proper f) (w : G.Win d ρ f {a,y,x} v) : v = z := by
  obtain ⟨_,ax,ay,za,zx,zy⟩ := H.facts
  have o : z ∉ ({a,y,x} : Finset V) := by simp [za,zx,zy]
  have b : G.sat f {a,y,x} z = 2 := by simp [Graph.sat,seen,H.za,H.zy,H.zx,(hf a y H.ay).symm]
  have e := w.sat z o
  have c := w.out
  simp only [mem_insert,mem_singleton,not_or] at c
  have both : ¬(x ∈ G.N v ∧ y ∈ G.N v) := fun h => c.1 (H.common v h.1 h.2)
  have t : a ∈ G.N v ∧ G.sat f {a,y,x} v ≤ 2 := by
    have le : G.sat f {a,y,x} v ≤ (G.N v ∩ {a,y,x}).card := card_image_le
    by_cases aa : a ∈ G.N v <;> by_cases xx : x ∈ G.N v <;> by_cases yy : y ∈ G.N v <;>
      simp [aa,xx,yy,ax,ay] at le both ⊢ <;> omega
  by_contra ne
  exact (H.other v (G.symm _ _ t.1) c.2.2 c.2.1 ne).not_ge
    (w.tight o (by omega) (by simp [b,H.za,H.zy,H.zx,ay]))

theorem firstPair [Fintype V] {m : ℕ} (run : G.Trace d ρ f ∅ m) :
    G.Trace d ρ f {y,x} m := by
  obtain ⟨v,n,w,r,eq⟩ := run.pop (notMem_empty x)
  have hi := w.tight (notMem_empty x) (by simp [Graph.sat,seen]) (by simp)
  have em : m = n := by simpa [price] using eq
  rw [em]
  by_cases h : v = x
  · subst v
    obtain ⟨u,t,b,q,j⟩ := r.pop (u:=y) (by simp [H.facts.1.symm])
    have := b.next H.xy H.second
    subst u
    rw [show G.price f (insert x ∅) y = 0 by simp [price,seen,G.symm _ _ H.xy],zero_add] at j
    exact j.symm ▸ q
  have e : v = y := by by_contra ne;exact (H.first _ h ne).not_ge hi
  subst v
  obtain ⟨u,t,b,q,j⟩ := r.pop (u:=x) (by simp [H.facts.1])
  have := b.next (G.symm _ _ H.xy) (H.back hi)
  subst u
  rw [show G.price f (insert y ∅) x = 0 by simp [price,seen,H.xy],zero_add] at j
  rw [pair_comm,j]; exact q

theorem after4 [Fintype V] (hf : G.Proper f) (same : f z = f x) {m : ℕ}
    (run : G.Trace d ρ f ∅ m) : G.Trace d ρ f (begin4 x y a z) m := by
  obtain ⟨_,ax,ay,za,zx,zy⟩ := H.facts
  obtain ⟨v,n,w,r,e⟩ := (H.firstPair run).pop (u := a) (by simp [ax,ay])
  have eq := H.third hf w
  subst v
  obtain ⟨v,t,b,q,j⟩ := r.pop (u := z) (by simp [za,zx,zy])
  have eq := H.fourth hf b
  subst v
  have pa : G.price f {y,x} a = 0 := price_all (by simp [seen,H.ax,H.ay])
  have pz : G.price f {a,y,x} z = 0 := price_used (by simp [same])
  have eq : m = t := by omega
  exact eq.symm ▸ q

theorem separate (hu : u ∈ S) : u ∉ begin4 x y a z := by
  obtain ⟨e,b,n,m⟩ := H.shape u hu
  simp only [begin4,mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl)
  · exact G.loopless _ b
  · exact n H.ax
  · exact G.loopless _ e
  · exact m (G.symm _ _ H.ax)

theorem before (hf : G.Proper f) (same : f z = f x) (hu : u ∈ S)
    (w : G.Win d ρ f (begin4 x y a z) v) :
    v ∈ S ∧ G.deg u ≤ G.deg v ∧
    (G.deg v ≤ G.deg u → ρ v ≤ ρ u → Function.Injective ρ → v = u) := by
  have b := H.shape u hu
  have tu : G.sat f (begin4 x y a z) u = 2 := by
    simp [begin4,Graph.sat,seen,b.1,b.2.1,b.2.2.1,b.2.2.2,(hf z y H.zy).symm]
  have few : (G.N u ∩ begin4 x y a z).card ≤ G.sat f (begin4 x y a z) u := by
    simp [tu,begin4,b.1,b.2.1,b.2.2.1,b.2.2.2,H.facts.2.2.2.2.2]
  have c := w.out
  simp only [begin4,mem_insert,mem_singleton,not_or] at c
  have e := w.sat u (H.separate hu)
  have le : G.sat f (begin4 x y a z) v ≤ 2 := by
    by_cases yv : y ∈ G.N v
    · have av := H.apart v c.1 c.2.2.2 yv
      have inc : G.seen f (begin4 x y a z) v ⊆ {f x,f y} := by
        intro i hi
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
        obtain ⟨ed,eq⟩ := mem_inter.mp hw
        simp only [begin4,mem_insert,mem_singleton] at eq
        rcases eq with rfl|rfl|rfl|rfl <;> simp_all only [mem_insert,mem_singleton,true_or,or_true]
      exact (card_le_card inc).trans (by have := card_insert_le (f x) {f y}; simpa using this)
    have inc : G.seen f (begin4 x y a z) v ⊆ {f x,f a} := by
      intro i hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
      obtain ⟨ed,eq⟩ := mem_inter.mp hw
      simp only [begin4,mem_insert,mem_singleton] at eq
      rcases eq with rfl|rfl|rfl|rfl <;> simp_all only [mem_insert,mem_singleton,true_or,or_true]
    exact (card_le_card inc).trans (by have := card_insert_le (f x) {f a}; simpa using this)
  have tie : G.sat f (begin4 x y a z) u = G.sat f (begin4 x y a z) v := by omega
  have hi := w.tight (H.separate hu) tie few
  exact ⟨by
    by_contra out
    exact (H.top u hu v out c.2.2.2 c.2.2.1 c.2.1 c.1).not_ge hi,hi,
    w.best (H.separate hu) tie few⟩
end EarlyColors.Graph.Switch
