module
public import SplitBound.Palette
public import SplitBound.Degrees

@[expose] public section
namespace EarlyColors.SplitBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V
variable {p : Par}

theorem first_frame (p : Par) : (g p).Frame x y (front p) := by
  have := p.room
  have := p.high
  refine ⟨by simp [front,W,R],mem_insert_self _ _,by change y ∈ nbr (x : V p); simp [nbr],
    is_front p,?_,?_,?_,?_,?_⟩
  · intro u ne
    cases u <;> try contradiction
    all_goals simp [degX,degY,degO,degA,degD,degR,degW,degT,degC]
    all_goals first | omega | exact lt_of_le_of_lt (degZ _) (by omega) | exact lt_of_le_of_lt (degL _) (by omega)
  · intro u h ne
    change u ∈ nbr (x : V p) at h
    cases u <;> simp [nbr,A,D,T,C,L] at h <;> (try contradiction) <;> simp [degA,degD,degT,degC,degY] <;>
      first | omega | exact lt_of_le_of_lt (degL _) (by omega)
  · intro u a b
    change x ∈ nbr u at a
    change y ∈ nbr u at b
    cases u <;> simp [nbr,A,D,T,C,W,R,L,Z] at a b <;> split_ifs at * <;> simp_all
  · intro u h ne
    change x ∉ nbr u
    cases u <;> simp [front,W,R] at h <;> (try contradiction) <;> simp [nbr,W,R,D,T,C,Z]
    split_ifs <;> simp
  intro u h ne v out vx _
  have top : (g p).deg u = p.m+4*p.h+1 := by
    cases u <;> simp [front,W,R] at h <;> simp_all [degR,degW]
  rw [top]
  cases v <;> simp [front,W,R] at out <;> try contradiction
  all_goals simp [degO,degA,degD,degT,degC]
  all_goals first | omega | exact lt_of_le_of_lt (degZ _) (by omega) | exact lt_of_le_of_lt (degL _) (by omega)

end V
end EarlyColors.SplitBound
