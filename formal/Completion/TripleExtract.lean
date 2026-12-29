module
public import Completion.TripleFamily

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 2200000
variable {x y : V} {d a : ℕ} {W : Finset V} {J : V → Finset (Fin k)}

def trim (k n : ℕ) := Nat.sqrt (n^2+remainder n-k)+1

theorem trim_bound {n r : ℕ} (h : k+r*trim k n ≤ n^2+remainder n) : r ≤ trim k n := by
  have lt : n^2+remainder n-k < trim k n*trim k n := Nat.lt_succ_sqrt _
  by_contra! gt
  have := Nat.mul_le_mul_right (trim k n) gt.le
  omega

theorem loss_bound {n r : ℕ} (h : k+r*n ≤ n^2+remainder n) (b : r ≤ n) :
    r ≤ trim k n := by
  by_cases le : n ≤ trim k n
  · exact b.trans le
  have := Nat.mul_le_mul_left r (le_of_not_ge le)
  apply trim_bound
  omega

theorem Allocation.weight {W : Finset V} {J : V → Finset (Fin k)}
    (D : Study G f x y S d a)
    (P : Allocation G f {y,x} S (d+a) (Nat.sqrt (d+a+2)) W J)
    (h : ℕ) :
    k+(W \ wellUsed W J (d+a) h).card*h + (d+a-W.card)*(d+a) ≤
      (d+a)^2+remainder (d+a) := by
  let n := d+a
  let z := Nat.sqrt (n+2)
  have mb : W.card ≤ n+2+z := P.size.trans (Nat.add_le_add_left (sqrt_div n) _)
  have le : W.card + (n-W.card) ≤ n+2+z := by omega
  have u := Nat.mul_le_mul_right n le
  have r := P.shortfall D h
  change k+_+(n-W.card)*n ≤ n^2+remainder n
  change k+_ ≤ n+4+cutoff n z+W.card*(n+1) at r
  unfold cutoff at r
  change k+_+(n-W.card)*n ≤ n^2+(n+1)*(30+12*z)
  zify at mb u r ⊢
  have g : (0:ℤ) ≤ z := by positivity
  have i : (0:ℤ) ≤ n := by positivity
  linarith [mul_nonneg g i]

structure Family (G : Graph V) (f : V → Fin k) (x y : V) (S : Fin k → Finset V)
    (n a : ℕ) (T : Finset V) (J : V → Finset (Fin k)) : Prop where
  count : n+2*(bulk f {y,x} (G.N x)).card ≤
    T.card+2*n+6+Nat.sqrt (n+2)+3*trim k n+a
  upper : T.card ≤ n+2+Nat.sqrt (n+2)
  many : ∀ w ∈ T, n+1 ≤ (J w).card+trim k n+2*(a+1)
  touch : ∀ w ∈ T, w ∈ G.N y ∧ Full G f w ∧ f w ∈ triples f {y,x} (G.N x)
  privateFor : ∀ w ∈ T, ∀ j ∈ J w, PrivateFor G f {y,x} S (f w) w j ∧
    cutoff n (Nat.sqrt (n+2)) < (rest f S j).card
  disjoint : ∀ w v j, j ∈ J w → j ∈ J v → w = v
  injective : Set.InjOn f T

theorem Study.extract (D : Study G f x y S d a) (big : 3*(d+a)+8 < k) (pos : 1 ≤ d)
    (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y) :
    ∃ T J, Family G f x y S (d+a) a T J := by
  let n := d+a
  let h := trim k n
  let z := Nat.sqrt (n+2)
  let b := (bulk f {y,x} (G.N x)).card
  have cn : b ≤ n+2 := D.bulkle
  have zpos : 1 ≤ z := by
    have m := Nat.lt_succ_sqrt (n+2)
    by_contra! l
    have : Nat.sqrt (n+2) = 0 := by change z = 0;omega
    rw [this] at m
    omega
  obtain ⟨W,J,P⟩ := D.book.allocate D.roots z
  let T := picked G f x y W J n h
  have sub : T ⊆ W := fun _ m => (mem_filter.mp (mem_filter.mp m).1).1
  have hu : W.card ≤ n+2+z := P.size.trans (Nat.add_le_add_left (sqrt_div n) _)
  have sz : n+2*b ≤ T.card+2*n+6+z+3*h+a := by
    by_cases small : h < d
    · have load := P.weight D h
      have q : (W \ wellUsed W J n h).card ≤ h := trim_bound (by
        exact (Nat.le_add_right _ _).trans load)
      have lower : n-W.card ≤ h := loss_bound (by
        exact (Nat.add_le_add_right (Nat.le_add_right _ _) _).trans load) (by omega)
      have t : (vacant G x y).card ≤ h+2 := by
        by_cases too : (vacant G x y).card ≤ n
        · exact (loss_bound (k:=k) (by rw [Nat.mul_comm];exact D.holes big best) too).trans (Nat.le_add_right _ _)
        have u := D.holes big best
        have ub : (vacant G x y).card ≤ n+2 := by
          obtain ⟨i,r,m⟩ := D.pair_meets big
          obtain ⟨_,_,g⟩ := D.pair_sums r m best
          omega
        have lo : n ≤ h := loss_bound (by
          have m := Nat.mul_le_mul_left n (show n ≤ (vacant G x y).card by omega)
          change k+n*(vacant G x y).card ≤ n^2+remainder n at u
          omega) le_rfl
        exact by omega
      have residual := P.outside D.book (G.N x)
      have smallD := sqrt_div n
      have lowerT := D.trip_count
      have r := P.picked_size D small
      dsimp [T,z,b,n] at *
      omega
    unfold n at *
    omega
  refine ⟨T,clean G f x J,sz,(card_le_card sub).trans hu,?_,?_,?_,?_,?_⟩
  · intro w m
    have q := (mem_filter.mp (mem_filter.mp m).1).2
    have c := (P.private_pairs D m).1
    change n+1 ≤ _+h+_
    omega
  · intro w m
    have a := (mem_filter.mp m).2
    exact ⟨a.2,P.full _ (sub m),a.1⟩
  · exact fun _ m => (P.private_pairs D m).2
  · intro u v j hu hv
    exact P.sep _ _ j (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
  intro w hw v hv eq
  by_contra ne
  have bd := P.one zpos (mem_filter.mp hw).2.1
  have inc : ({w,v} : Finset V) ⊆ W.filter (fun z => f z = f w) :=
    insert_subset (mem_filter.mpr ⟨sub hw,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨sub hv,eq.symm⟩))
  have r := (card_le_card inc).trans bd
  rw [card_pair ne] at r
  omega
end EarlyColors.Graph.Growth
