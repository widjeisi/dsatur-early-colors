module
public import Completion.FPrice
@[expose] public section
namespace EarlyColors.Flex
open Finset Graph
set_option autoImplicit false

theorem pair (p : Par) (long : 2*p.h*(p.h+7) < p.m) :
    DropAt (p.m+1) (2*(p.m+1)+(4*p.h+15)) := by
  have := p.high
  let j : p.T := ⟨0,by omega⟩
  refine ⟨V p,inferInstance,inferInstance,V.g p false,V.g p true,V.order p,
    ⟨V.mark p,V.y,by simp [V.mark],?_,V.one⟩,V.connected p,?_,
    ⟨V.paint j,V.proper j⟩,V.same_palette,fun _ _ _ hf _ run => V.high hf run,V.low long⟩
  · change V.mark p ∉ V.nbr false V.y
    simp [V.nbr,V.mark,V.W,V.R,V.Z]
  · intro c f hf
    rw [← V.base_card p]
    exact (V.g p false).clique_bound hf (V.is_base p)

end EarlyColors.Flex
