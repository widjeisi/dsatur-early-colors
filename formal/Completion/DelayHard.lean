module
public import Completion.DelayFront
@[expose] public section
namespace EarlyColors.Delay
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace V
variable {p : Par} {e : Bool}

variable {f : V p → Fin (p.m+2)} {P I : Finset (V p)} {v : V p} {d : Bool} {ρ : V p → ℕ} {m : ℕ}

def Gstage (I : Finset (V p)) := insert x (Y p ∪ I)
theorem inB (sub : I ⊆ U p) : insert t I ⊆ B p :=
  (insert_subset (mem_insert_self _ _) (sub.trans (subset_insert _ _))).trans (subset_insert _ _)

theorem imageY (hf : (g p e).Proper f) : (Y p).image f = {f t} := by
  ext b
  constructor
  · intro h
    obtain ⟨w,m,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact mem_singleton.mpr (colorY hf _)
  intro h
  rw [mem_singleton.mp h]
  exact mem_image.mpr ⟨y (r0 p),by simp [Y],colorY hf _⟩

theorem yuis (hf : (g p e).Proper f) (sub : I ⊆ U p) :
    ((Y p ∪ I).image f).card = I.card+1 := by
  have no : t ∉ I := fun m => by have := sub m;simp [U] at this
  have eq : (Y p ∪ I).image f = (insert t I).image f := by
    rw [image_union,imageY hf,image_insert,singleton_union]
  rw [eq,card_image_of_injOn (Set.InjOn.mono (Finset.coe_subset.mpr (inB sub))
    ((g p e).clique_inj hf (clB p))),card_insert_of_notMem no]

theorem gsz (hf : (g p e).Proper f) (sub : I ⊆ U p) : ((Gstage I).image f).card = I.card+2 := by
  have no : f x ∉ (Y p ∪ I).image f := by
    rw [image_union,imageY hf,mem_union,mem_singleton]
    refine not_or.mpr ⟨xt hf,?_⟩
    rintro m
    obtain ⟨v,hv,e'⟩ := mem_image.mp m
    exact hf z v (by change v ∈ nbr e z; simp [nbr,sub hv]) (e'.trans (colorZ hf).symm)
  rw [Gstage,image_insert,card_insert_of_notMem no,yuis hf sub]

theorem uinter (sub : I ⊆ U p) (i : Fin p.m) (off : u i ∉ I) :
    (g p false).N (u i) ∩ Gstage I = Y p ∪ I := by
  ext v
  change v ∈ nbr false (u i) ∩ _ ↔ _
  rw [mem_inter,Gstage,mem_insert]
  constructor
  · rintro ⟨m,rfl|r⟩
    · simp [nbr,U,Y,O] at m
    exact r
  intro h
  refine ⟨?_,.inr h⟩
  rcases mem_union.mp h with e|e
  · simp [nbr,e]
  have ne : v ≠ u i := fun h => off (h ▸ e)
  simp [nbr,ne,sub e]

theorem pickU (hf : (g p false).Proper f) (sub : I ⊆ U p) (i : Fin p.m) (off : u i ∉ I)
    (win : (g p false).Win d ρ f (Gstage I) v) : v ∈ U p := by
  have active : u i ∉ Gstage I := by simp [Gstage,Y,off]
  have adj := uinter sub i off
  have sat : (g p false).sat f (Gstage I) (u i) = I.card+1 := by
    rw [Graph.sat,seen,adj,yuis hf sub]
  have hi := win.sat _ active
  have high : I.card+1 ≤ (g p false).sat f (Gstage I) v := sat.symm.le.trans hi
  have deny (m : x ∉ nbr false v) (b : ∀ j, y j ∉ nbr false v) : False := by
    have h : (g p false).N v ∩ Gstage I ⊆ I := by
      intro b hz
      obtain ⟨a,u⟩ := mem_inter.mp hz
      rcases mem_insert.mp u with rfl|r
      · exact False.elim (m a)
      rcases mem_union.mp r with e|e
      · obtain ⟨j,_,rfl⟩ := mem_image.mp e
        exact False.elim (b j a)
      exact e
    exact (Nat.not_succ_le_self _) (high.trans (cap_at h))
  have top (out : ∀ j, u j ∉ nbr false v) :
      I.card = 0 ∧ (g p false).key d (Gstage I) (u i) ≤ (g p false).key d (Gstage I) v := by
    have sub' : (g p false).N v ∩ Gstage I ⊆ (g p false).N v ∩ insert x (Y p) := by
      intro b hz
      obtain ⟨a,h⟩ := mem_inter.mp hz
      refine mem_inter.mpr ⟨a,?_⟩
      rcases mem_insert.mp h with rfl|e
      · exact mem_insert_self _ _
      rcases mem_union.mp e with e|e
      · exact mem_insert_of_mem e
      obtain ⟨j,_,rfl⟩ := mem_image.mp (sub e)
      exact False.elim (out _ a)
    have l : (g p false).sat f (Gstage I) v ≤ 1 :=
      (card_le_card (image_subset_image sub')).trans (satFront hf Subset.rfl v)
    exact ⟨by omega,win.key _ active (by omega)⟩
  have key (eq : I.card = 0) : (g p false).key d (Gstage I) (u i) =
      if d then p.m+4 else p.m+p.r+4 := by
    rw [Graph.key,degU,adj,card_eq_zero.mp eq,union_empty,sizeY]
    split <;> omega
  have big (h : ∀ j, u j ∉ nbr false v) : p.m+4 ≤ (g p false).deg v := by
    obtain ⟨a,b⟩ := top h
    rw [key a,Graph.key] at b
    split_ifs at b <;> omega
  have o := win.out
  cases v with
  | x => exact False.elim (o (mem_insert_self _ _))
  | y j => exact False.elim (o (by simp [Gstage,Y]))
  | u j => simp [U]
  | q => have := big (by simp [nbr,A]); rw [degQ] at this;omega
  | a j => have := big (by simp [nbr,A]);rw [degA] at this;omega
  | leaf j => have := big (by simp [nbr]);rw [degLeaf] at this;omega
  | l j => have := big (by simp [nbr]);rw [degL] at this;omega
  | w j =>
    obtain ⟨eq,b⟩ := top (by simp [nbr,Y])
    have m : (g p false).N (w j) ∩ Gstage I = Y p :=
      inter_eq_left.mpr (by change Y p ⊆ _;exact subset_union_left.trans (subset_insert _ _))
    rw [key eq,Graph.key,degW,m,sizeY] at b
    split_ifs at b <;> omega
  | z => exact False.elim (deny (by simp [nbr,A,U]) (by simp [nbr,A,U]))
  | t => exact False.elim (deny (by simp [nbr,A,U,J]) (by simp [nbr,A,U,J]))
  | o j => exact False.elim (deny (by simp [nbr,U]) (by simp [nbr,U]))

theorem costly {I : Finset (V p)} {m : ℕ} (hf : (g p false).Proper f) (sub : I ⊆ U p)
    (run : (g p false).Trace d ρ f (Gstage I) m) : m + I.card = p.m := by
  by_cases eq : I = U p
  · have := run.bound
    rw [gsz hf sub,eq,sizeU] at this
    rw [eq,sizeU]; omega
  obtain ⟨b,mb,off⟩ := not_subset.mp (show ¬U p ⊆ I from fun c => eq (Subset.antisymm sub c))
  obtain ⟨i,_,rfl⟩ := mem_image.mp mb
  obtain ⟨v,n,w,t',h⟩ := run.pop (u:=u i) (by simp [Gstage,Y,off])
  have vU := pickU hf sub i off w
  obtain ⟨j,_,rfl⟩ := mem_image.mp vU
  have jn : u j ∉ I := fun e => w.out (by simp [Gstage,e])
  have next : insert (u j) I ⊆ U p := insert_subset vU sub
  have st : Gstage (insert (u j) I) = insert (u j) (Gstage I) := by
    ext; simp [Gstage];tauto
  rw [←st] at t'
  have cost : (g p false).price f (Gstage I) (u j) = 1 := by
    have fresh : f (u j) ∉ (Gstage I).image f := by
      intro old
      have sz := gsz hf next
      rw [st,image_insert,insert_eq_of_mem old,card_insert_of_notMem jn,gsz hf sub] at sz
      omega
    have l : ((Gstage I).image f \ (g p false).seen f (Gstage I) (u j)).Nonempty := by
      by_contra no
      have sz := card_le_card (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp no))
      rw [gsz hf sub,seen,uinter sub j jn,yuis hf sub] at sz
      omega
    simp [price,fresh,l]
  have ih := costly hf next t'
  rw [card_insert_of_notMem jn] at ih
  omega
termination_by p.m - I.card
decreasing_by
  have m := card_le_card next
  rw [sizeU,card_insert_of_notMem jn] at m
  rw [card_insert_of_notMem jn];omega

theorem maximal (hf : (g p false).Proper f) (run : (g p false).Trace d ρ f ∅ m) :
    m+2 = p.m+2 := by
  obtain ⟨r,b⟩ := start run
  have h := (front hf (empty_subset _) (by simp) r b).1
  have s : (g p false).Trace d ρ f (Gstage ∅) m := by simpa [Gstage] using h
  simpa using (costly hf (empty_subset _) s)

end V
end EarlyColors.Delay
