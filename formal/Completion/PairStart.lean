module
public import Completion.Paint
@[expose] public section
namespace EarlyColors.Paired.V
open Finset SplitBound Graph
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {p : Par} {e : Bool}

theorem first (v : V p) (ne : v ≠ x) : (g p e).deg v < (g p e).deg x := by
  have := p.room
  have := p.high
  rw [degX]
  cases v <;> try contradiction
  case z i => exact (degZ i).trans_lt (by omega)
  case l i => exact (degL i).trans_lt (by omega)
  all_goals simp only [degY,degO,degLeaf,degA,degW,degR,degD,degT,degC] ; (try split_ifs) <;> omega

theorem second (v : V p) (adj : v ∈ (g p e).N x) (ne : v ≠ y) :
    (g p e).deg v < (g p e).deg y := by
  have := p.room
  have := p.high
  rw [degY]
  change v ∈ nbr e (x : V p) at adj
  cases v <;> simp [nbr,A,D,T,C,L] at adj <;> try contradiction
  case l i => exact (degL i).trans_lt (by split_ifs <;> omega)
  all_goals simp only [degLeaf,degA,degD,degT,degC] ; split_ifs <;> omega

theorem smax (u : V p) (h : u ∈ S p) :
    (g p e).deg u = p.m+4*p.h+1 + (if u = r 0 then 1 else 0) := by
  cases u <;> simp [S,W,R] at h <;> simp [degR,degW]

theorem top (u : V p) (h : u ∈ S p) (v) (out : v ∉ S p) (ne : v ≠ x) :
    (g p e).deg v < (g p e).deg u := by
  have := p.room
  have := p.high
  rw [smax _ h]
  cases v <;> simp [S,W,R] at out <;> try contradiction
  case z i => exact (degZ i).trans_lt (by split_ifs <;> omega)
  case l i => exact (degL i).trans_lt (by split_ifs <;> omega)
  all_goals simp only [degY,degO,degLeaf,degA,degD,degT,degC] ; split_ifs <;> omega

theorem frame (p : Par) : (g p false).Frame x y (front p) := by
  refine ⟨by simp [front,W,R],mem_insert_self _ _,by change y ∈ nbr false (x : V p);simp [nbr],
    is_front p,first,second,?_,?_,?_⟩
  · intro u a b
    change x ∈ nbr false u at a
    change y ∈ nbr false u at b
    cases u <;> simp [nbr,A,D,T,C,L,W,R,Z] at a b <;> split_ifs at * <;> simp_all
  · intro u h ne
    change x ∉ nbr false u
    cases u <;> simp [front,W,R] at h <;> (try contradiction) <;> simp [nbr,W,R,D,T,C,Z]
    split_ifs <;> simp
  intro u h ne v out vx _
  exact top u ((mem_insert.mp h).resolve_left ne) v (fun a => out (mem_insert_of_mem a)) vx

theorem size0 (long : 3*p.h*(2*p.h+3) < p.m) :
    p.m+2*p.h+4 < (g p e).deg (special p) := by
  have := p.high
  have h : 2*p.h+4 ≤ (p.group (z0 p)).card := by
    let j (i : Fin (2*p.h+4)) : Fin p.m :=
      ⟨3*p.h*i.val,lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : i.val ≤ 2*p.h+3)) long⟩
    rw [← card_fin (2*p.h+4)]
    apply card_le_card_of_injOn j
    · intro i _
      simp [Par.group,Fin.ext_iff,j,Par.box,z0,a0]
    intro i _ l _ eq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3*p.h) (congrArg Fin.val eq))
  rw [special,degZeq]; omega

theorem sw (long : 3*p.h*(2*p.h+3) < p.m) :
    (g p true).Switch x y (mark p) (special p) (S p) := by
  have := p.high
  have := p.room
  refine ⟨by change y ∈ nbr true (x : V p);simp [nbr], (fun w h _ => first w h),
    (fun le => False.elim ((first y (by simp : (y : V p) ≠ x) (e:=true)).not_ge le)),second,?_,?_,by simp [special],
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change x ∈ nbr true (mark p);simp [nbr]
  · change y ∈ nbr true (mark p);simp [nbr]
  · change x ∉ nbr true (special p);simp [nbr,W];split_ifs <;> simp [T,C]
  · change y ∈ nbr true (special p);simp [nbr]
  · change mark p ∈ nbr true (special p);exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)))
  · intro v ax ay
    change x ∈ nbr true v at ax
    change y ∈ nbr true v at ay
    cases v <;> simp [mark,nbr,A,D,T,C,L,W,R,Z] at ax ay ⊢ <;> split_ifs at * <;> simp_all
  · intro v h vx vy vz
    apply lt_of_le_of_lt _ (size0 long)
    change v ∈ nbr true (mark p) at h
    cases v <;> simp [nbr,special,A,T,z0] at h vz <;> try contradiction
    all_goals simp only [degA,degT] ; (try split_ifs); omega
  · intro v vz vx vy va
    have ed := (g p true).symm _ _ va
    change v ∈ nbr true (mark p) at ed
    change y ∈ nbr true v at vy
    cases v <;> simp [nbr,special,A,T,z0,W,D,R,C,L,Z] at ed vz vy <;> (try split_ifs at *) <;> simp_all
  · exact fun u hu v hv => is_front p u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
  · intro v h
    change y ∈ nbr true v ∧ special p ∈ nbr true v ∧ x ∉ nbr true v ∧ mark p ∉ nbr true v
    cases v <;> simp [S,W,R] at h <;> simp [special,mark,nbr,Z,W,R,D,exc,T,C] ; split_ifs <;> simp_all
  exact fun u h v hv vx _ _ _ => top _ h v hv vx
end EarlyColors.Paired.V
