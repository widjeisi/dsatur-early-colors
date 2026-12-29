module
public import Growth

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

/-- Record the actual first vertex of each colour in every later prefix. -/
def Roots (G : Graph V) (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V) :=
  ∀ i, i ∉ s.image f → ∃ r, f r = i ∧ Locked G f (S i) r ∧
    ∀ j, j ∉ s.image f → i ∈ (S j).image f → r ∈ S j

theorem preciseTrace {f : V → Fin k} {s : Finset V} (hf : G.Proper f) (tight : Tight G f s) :
    ∃ (g : V → Fin k) (S : Fin k → Finset V),
      G.Proper g ∧ (∀ u ∈ s, g u = f u) ∧ Trace G g s S ∧ Roots G g s S := by
  by_cases done : s = univ
  · subst s
    have sur : (univ.image f) = univ := eq_of_subset_of_card_le (subset_univ _)
      (by simpa using tight f hf (fun _ _ => rfl) 0 .done)
    exact ⟨f,fun _ => ∅,hf,fun _ _ => rfl,by constructor <;> simp [sur], by simp [Roots,sur]⟩
  obtain ⟨v,pick⟩ := G.choose f s done
  -- Always use an old colour when some proper extension permits it.
  obtain ⟨p,hp,fix,lock⟩ : ∃ p : V → Fin k, G.Proper p ∧ (∀ u ∈ s, p u = f u) ∧
      (p v ∉ s.image f → ∀ q : V → Fin k, G.Proper q →
        (∀ u ∈ s, q u = f u) → q v ∉ s.image f) := by
    by_cases h : ∃ q : V → Fin k, G.Proper q ∧ (∀ u ∈ s, q u = f u) ∧ q v ∈ s.image f
    · obtain ⟨q,hq,e,a⟩ := h
      exact ⟨q,hq,e,fun no => False.elim (no a)⟩
    exact ⟨f,hf,fun _ _ => rfl,fun _ q hq e a => h ⟨q,hq,e,a⟩⟩
  have act (q : V → Fin k) (e : ∀ u ∈ s, q u = f u) : G.Choice q s v := by
    simpa only [Choice,sat,seen_same G e] using pick
  have tight' : Tight G p (insert v s) := by
    intro q hq e m r
    have keep (u) (hu : u ∈ s) := (e u (mem_insert_of_mem hu)).trans (fix u hu)
    have b := tight q hq keep _ (.step (act q keep) r)
    have := G.price_bound q s v
    omega
  have inc := card_insert_of_notMem pick.1
  have bd := card_le_univ (insert v s)
  obtain ⟨g,S,hg,extn,tr,roots⟩ := preciseTrace hp tight'
  have keep (u) (hu : u ∈ s) := (extn u (mem_insert_of_mem hu)).trans (fix u hu)
  have past : s.image g = s.image f := image_congr keep
  have eq := extn v (mem_insert_self v s)
  by_cases newc : g v ∈ s.image g
  · have ee : (insert v s).image g = s.image g := by rw [image_insert,insert_eq_of_mem newc]
    refine ⟨g,S,hg,keep,⟨?_,?_⟩,by simpa only [Roots,ee] using roots⟩
    · intro i hi
      obtain ⟨a,b⟩ := tr.node i (by rwa [ee])
      exact ⟨(subset_insert _ _).trans a,b⟩
    exact fun i hi j hj ne => tr.ordered i (by rwa [ee]) j (by rwa [ee]) ne
  have pay : G.price g s v = 1 := by
    obtain ⟨m,r⟩ := G.replay g (insert v s)
    have b := tight g hg keep _ (.step (act g keep) r)
    have a := G.cost_bound r
    rw [image_insert,card_insert_of_notMem newc] at a
    by_cases h : ((s.image g) \ G.seen g s v).Nonempty
    · simp [price,newc,h]
    simp only [price,h,and_false,ite_false] at b
    omega
  have locked : Locked G g s v := by
    refine ⟨pick.1,newc,?_,?_⟩
    · unfold price at pay
      split at pay
      · rename_i h
        obtain ⟨i,hi⟩ := h.2
        exact ⟨i,mem_sdiff.mp hi⟩
      omega
    intro q hq e
    rw [past]
    exact lock (by rwa [← eq,← past]) q hq (fun u hu => (e u hu).trans (keep u hu))
  let T (i : Fin k) := if i = g v then s else S i
  have tail (i) (hi : i ∉ s.image g) (ne : i ≠ g v) : i ∉ (insert v s).image g := by
    simp [ne,hi]
  have sub (i) (hi : i ∉ s.image g) (ne : i ≠ g v) : s ⊆ S i ∧ g v ∈ (S i).image g := by
    have a := (tr.node i (tail i hi ne)).1
    exact ⟨(subset_insert _ _).trans a,mem_image_of_mem g (a (mem_insert_self v s))⟩
  refine ⟨g,T,hg,keep,⟨?_,?_⟩,?_⟩
  · intro i hi
    by_cases e : i = g v
    · subst i
      simpa [T] using (show s ⊆ s ∧ ∃ u, g u = g v ∧ Locked G g s u from
        ⟨Subset.rfl, v, rfl, locked⟩)
    obtain ⟨a,b⟩ := tr.node i (tail i hi e)
    rw [show T i = S i by simp [T,e]]
    exact ⟨(subset_insert _ _).trans a,b⟩
  · intro i hi j hj ne
    by_cases e : i = g v
    · subst i
      left
      simpa only [T,ite_eq_left rfl,ite_eq_right ne.symm] using sub j hj ne.symm
    by_cases h : j = g v
    · subst j
      right
      simpa only [T,ite_eq_left rfl,ite_eq_right e] using sub i hi e
    simpa only [T,ite_eq_right e,ite_eq_right h] using tr.ordered i (tail i hi e) j (tail j hj h) ne
  intro i hi
  by_cases e : i = g v
  · subst i
    refine ⟨v,rfl,by simpa [T] using locked,?_⟩
    intro j hj h
    have ne : j ≠ g v := by rintro rfl; exact newc (by simpa [T] using h)
    simpa only [T,ite_eq_right ne] using (tr.node j (tail j hj ne)).1 (mem_insert_self v s)
  obtain ⟨r,er,lr,vis⟩ := roots i (tail i hi e)
  refine ⟨r,er,by simpa [T,e] using lr,?_⟩
  intro j hj h
  have ne : j ≠ g v := by rintro rfl; simp [T,hi] at h
  simp only [T,ite_eq_right ne] at h ⊢
  exact vis j (tail j hj ne) h
termination_by Fintype.card V - s.card
decreasing_by omega

theorem assemble (H : G.Hard f) (size : Fintype.card V = 2*k+e) :
    ∃ (g : V → Fin k) (s : Finset V) (S : Fin k → Finset V),
      Book G g s S e ∧ Roots G g s S := by
  have hk := H.hk
  have bd := (prepare H size).1
  obtain ⟨x,_,mx⟩ := exists_max_image univ G.deg
    (show (univ : Finset V).Nonempty from card_pos.mp (by rw [card_univ]; omega))
  have first : G.First x := fun z => mx z (mem_univ _)
  have big := H.large first
  obtain ⟨y,edge,best⟩ := exists_max_image (G.N x) G.deg
    (card_pos.mp (by unfold deg at big; omega))
  have T := H.starts first edge best
  have xy := G.symm x y edge
  have tight : Tight G f {y,x} := by
    intro q hq eq m r
    have b := T.block q hq eq m r
    have pair : (({y,x} : Finset V).image q).card = 2 := by simp [(hq y x xy).symm]
    omega
  obtain ⟨g,S,hg,_,tr,rr⟩ := preciseTrace H.proper tight
  refine ⟨g,{y,x},S,⟨hg,by simp [(hg y x xy).symm],tr,?_,size,bd⟩,rr⟩
  intro i hi j hj ne
  obtain ⟨a,ha,ia⟩ := mem_image.mp hi
  obtain ⟨b,hb,jb⟩ := mem_image.mp hj
  refine ⟨a,ha,b,hb,ia,jb,?_⟩
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | assumption | exact False.elim (ne (ia.symm.trans jb))

end EarlyColors.Graph.Growth


