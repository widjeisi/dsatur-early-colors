module
public import Completion.SmallStart
@[expose] public section
namespace EarlyColors.Compact.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p : Params}

def newPaint (j : Fin p.m) : V p → Fin (p.m+1)
  | a i => (if i = p.first then j else if i = j then p.first else i).succ
  | v => paint v

theorem valid (j : Fin p.m) (hj : j ≠ p.first) : (aug p false).Proper (newPaint j) := by
  have orig : (g p).Proper (newPaint j) := by
    intro v u ed
    have old := proper p v u ed
    change u ∈ nbr v at ed
    cases v <;> cases u <;> try exact old
    all_goals simp [nbr,R,B,A,Z,L,T,y,newPaint,paint] at ed ⊢
    all_goals split_ifs at * <;> grind
  intro u v ed
  rw [more] at ed
  simp only [Bool.false_eq_true,false_and,or_false] at ed
  rcases ed with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact orig _ _ h
  all_goals simp [newPaint,paint,hj,hj.symm]

theorem maximum {f : V p → Fin (p.m+1)} {G : Graph (V p)} (F : G.Frame x (y p) (B p))
    (hf : G.Proper (f : V p → Fin (p.m+1))) (ex : f x ∉ (B p).image f)
    {d : Bool} {ρ : V p → ℕ} {m : ℕ} (h : G.Trace d ρ f ∅ m) : m+2 = p.m+1 := by
  obtain ⟨n,t,c⟩ := F.block hf ex h
  have hi := t.bound
  rw [image_insert,card_insert_of_notMem ex,card_image_of_injOn (G.clique_inj hf F.cl),sizeB] at hi
  rw [sizeB] at c
  omega

theorem cheapSmall (sm : 3 ≤ p.s) (big : p.s < p.m) (d : Bool) (ρ : V p → ℕ)
    (inj : Function.Injective ρ) :
    ∃ f : V p → Fin (p.m+1), (aug p true).Proper f ∧ (aug p true).Trace d ρ f ∅ 0 := by
  have := p.m2
  obtain ⟨v,hv,best⟩ := exists_max_image (R p) ρ
    (show (R p).Nonempty from card_pos.mp (by rw [sizeR];omega))
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_erase.mp hv).2
  have nj : j ≠ p.first := fun z => (mem_erase.mp hv).1 (by rw [z];rfl)
  let f := newPaint j
  have hf := (agree f).mp (valid j nj)
  have sw := switchSmall sm big
  have block := blocked (old hf)
  obtain ⟨m,run⟩ := (aug p true).via d ρ f ∅
  have tr := sw.zeroBlock hf (by rfl) hv (by simp [f,newPaint,paint,a₀]) (by
    intro u h _
    have dr := (degrees p true).2.2.1
    exact ⟨by rw [dr u h,dr _ hv],best u h⟩) inj run
  have inc : insert x (B p) ⊆ atSet x (y p) (a₀ p) (z₀ p) (R p) := by
    intro v h
    rcases mem_insert.mp h with rfl|a
    · simp [atSet,begin4]
    by_cases b : v = y p
    · subst v; simp [atSet,begin4]
    exact mem_union_left _ (mem_erase.mpr ⟨b,a⟩)
  have n := card_le_card (image_subset_image (f:=f) inc)
  rw [image_insert,card_insert_of_notMem block,
    card_image_of_injOn ((g p).clique_inj (old hf) (cliqueB p)),sizeB] at n
  have := tr.bound
  have z : m = 0 := by omega
  exact ⟨_,hf,z ▸ run⟩

theorem small_pair (sm : 3 ≤ p.s) (big : p.s < p.m) :
    DropAt (p.m+1) (2*(p.m+1)+p.s+p.q) := by
  have := p.m2
  let i : Fin p.m := ⟨1,by omega⟩
  refine ⟨V p,inferInstance,inferInstance,aug p false,aug p true,order p,
    ⟨a₀ p,y p,by simp [a₀,y],?_,?_⟩,?_,fun _ _ h => chi_lower (old h),
    ⟨_,valid i (by simp [i,Params.first,Fin.ext_iff])⟩,agree,?_,cheapSmall sm big⟩
  · rw [more];change ¬(a₀ p ∈ nbr (y p) ∨ _);simp [nbr,a₀,y,l₀,R,B,Z]
  · intro u v;rw [more,more];grind only
  · intro s h ne
    obtain ⟨u,hu,v,hv,no⟩ := connected p s h ne
    exact ⟨_,hu,_,mem_union_left _ hv,no⟩
  exact fun _ _ _ hf _ run => maximum (startG sm) hf (blocked (old hf)) run

theorem all_pairs (k : ℕ) (hk : 6 ≤ k) :
    DropAt k (2*k + rootUp (4*(k-1))) := by
  obtain ⟨p,pm,sz⟩ := parameters (k-1) (by omega)
  have h : 3 ≤ p.s := by
    by_contra! h
    have := p.cap.trans (Nat.mul_le_mul (by omega : p.s ≤ 2) (by have := p.qs;omega : p.q ≤ 2))
    omega
  have lt : p.s < p.m := by
    have sq := p.sq
    have lem : rootUp (4*(k-1)) < (k-1)+(k-1)-1 := by
      have l := (rootUp_spec (u := 4*(k-1)) (by omega)).1
      by_contra! b
      have m := Nat.mul_le_mul (by omega : k ≤ rootUp (4*(k-1))-1) (by omega : k-1 ≤ rootUp (4*(k-1))-1)
      have := Nat.mul_le_mul_right (k-1) hk
      omega
    omega
  have r := small_pair h lt
  rw [show p.m+1 = k by omega, Nat.add_assoc,sz] at r
  exact r
end EarlyColors.Compact.V
