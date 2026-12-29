module
public import Completion.Small
@[expose] public section
namespace EarlyColors.Compact.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p : Params}

theorem leftx (e : Bool) : (aug p e).N x = (g p).N x := by
  ext; rw [more]; simp [a₀,l₀,y]

theorem outside (e : Bool) {v : V p} (n : v ∉ B p) (xv : v ≠ x) (av : e = true → v ≠ a₀ p)
    (q : 2 ≤ p.q) : (aug p e).deg v ≤ p.m+p.q := by
  obtain ⟨_,_,_,da,dl,dt,dz⟩ := degrees p e
  cases v with
  | x => contradiction
  | b i => simp [B] at n
  | t i => rw [dt];omega
  | z i => exact dz _
  | l i => exact (dl _).trans (by omega)
  | a i => rw [da];simp [a₀] at av;split_ifs <;> first | omega | simp_all

theorem frontmax (e : Bool) (q : 2 ≤ p.q) (v : V p) (vx : v ≠ x) (vy : v ≠ y p) :
    (aug p e).deg v < (aug p e).deg x := by
  obtain ⟨dx,_,dr,da,_⟩ := degrees p e
  rw [dx]
  by_cases b : v ∈ B p
  · rw [dr _ (mem_erase.mpr ⟨vy,b⟩)];omega
  by_cases a' : v = a₀ p
  · subst v;rw [a₀,da];split_ifs <;> omega
  exact (outside e b vx (fun _ => a') q).trans_lt (by omega)

theorem secondNew (e : Bool) (sm : 3 ≤ p.s)
    (v : V p) (hv : v ∈ (aug p e).N x) (ne : v ≠ y p) :
    (aug p e).deg v < (aug p e).deg (y p) := by
  obtain ⟨_,dy,_,da,dl,dt,_⟩ := degrees p e
  rw [dy]
  rw [leftx] at hv
  change v ∈ nbr (x : V p) at hv
  cases v <;> simp [nbr,A,L,T,y] at hv ne
  case b => contradiction
  case l i => exact (dl _).trans_lt (by split_ifs <;> omega)
  case t i => rw [dt];split_ifs <;> omega
  case a i => rw [da];split_ifs <;> omega

theorem startG (sm : 3 ≤ p.s) : (aug p false).Frame x (y p) (B p) := by
  have sq := p.sq
  have q : 2 ≤ p.q := by omega
  have P := priority p
  obtain ⟨dx,dy,dr,_⟩ := degrees p false
  refine ⟨P.notB,P.inB,by rw [leftx];exact P.edge,
    fun u hu v hv ne => (more _ _).mpr (.inl (P.cl u hu v hv ne)),?_,secondNew _ sm,?_,?_,?_⟩
  · intro v vx
    by_cases ne : v = y p
    · subst v;rw [dx,dy];simp;omega
    exact frontmax _ q _ vx ne
  · intro u hx hy
    rw [more] at hx hy
    simp [a₀,l₀,y] at hx hy
    exact P.one u hx hy
  · intro v hv ne
    rw [more]
    simp [a₀,l₀,y];exact P.apart v hv ne
  intro u h ne v out vx _
  rw [dr u (mem_erase.mpr ⟨ne,h⟩)]
  exact Nat.lt_succ_of_le (outside false out vx (by simp) q)

theorem boostZ (big : p.s < p.m) : p.m+2 ≤ (aug p true).deg (z₀ p) := by
  let i : Fin p.m := ⟨p.s,big⟩
  have h : p.first ≠ i := by
    have := p.s2;intro h;have eq := congrArg Fin.val h;simp [Params.first,i] at eq;omega
  have inc : ({a p.first,a i} : Finset (V p)) ⊆ (p.group (p.box p.first)).image a := by
    apply insert_subset
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    exact singleton_subset_iff.mpr (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,by
      apply Fin.ext;simp [i,Params.box,Params.first]⟩))
  have b := card_le_card inc
  rw [card_pair (by simp [h])] at b
  rw [moreDeg]
  have h' : (g p).deg (z₀ p) = p.m+((p.group (p.box p.first)).image (a (p:=p))).card := by
    change (nbr (z₀ p)).card = _
    rw [z₀,nbr,card_union_of_disjoint (by simp [disjoint_left,B]),sizeB]
  rw [h'];omega

theorem switchSmall (sm : 3 ≤ p.s) (big : p.s < p.m) :
    (aug p true).Switch x (y p) (a₀ p) (z₀ p) (R p) := by
  have sq := p.sq
  have q : 2 ≤ p.q := by omega
  have P := priority p
  obtain ⟨dx,dy,dr,da,dl,dt,dz⟩ := degrees p true
  refine ⟨by rw [leftx];exact P.edge,frontmax _ q,?_,secondNew _ sm,?_,?_,by simp [z₀],
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro _ v edge vx
    exact frontmax _ q _ vx (by intro h;subst v;exact (aug p true).loopless _ (by assumption))
  · rw [more];exact .inl ((g p).symm _ _ (xA p (by simp [A,a₀])))
  · rw [more];simp
  · rw [more];change ¬(x ∈ nbr (z₀ p) ∨ _);simp [z₀,nbr,B,a₀,l₀,y]
  · rw [more];left;change y p ∈ nbr (z₀ p);simp [nbr,B,y]
  · rw [more];left;change a₀ p ∈ nbr (z₀ p)
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  · intro u ax ay
    rw [more] at ax ay
    have ed : x ∈ (g p).N u := by simpa [a₀,l₀,y] using ax
    have no := P.one u ed
    simp [a₀,l₀,y] at ay;exact ay.resolve_left no
  · intro v h vx vy vz
    apply lt_of_lt_of_le _ (boostZ big)
    rw [more] at h
    change v ∈ nbr (a₀ p) ∨ _ at h
    simp [a₀,l₀,y,nbr,z₀,vx] at h vz vy
    cases v <;> simp [A] at h vz vy vx <;> try contradiction
    case a i => rw [da];simp_all
    case l i => exact (dl _).trans_lt (by omega)
  · intro v vz vx vy va
    have a' := (aug p true).symm _ _ va
    rw [more] at a' vy
    change v ∈ nbr (a₀ p) ∨ _ at a'
    change y p ∈ nbr v ∨ _ at vy
    cases v <;> simp [a₀,l₀,y,nbr,z₀,A,B,R,Z] at a' vy vz vx <;> split_ifs at * <;> simp_all
  · exact fun u hu v hv ne => (more _ _).mpr (.inl (P.cl u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 ne))
  · intro v hv
    obtain ⟨n,h⟩ := mem_erase.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have ne : i ≠ p.first := fun z => n (by rw [z];rfl)
    simp only [more]
    change (y p ∈ nbr (b i) ∨ _) ∧ (z₀ p ∈ nbr (b i) ∨ _) ∧ ¬(x ∈ nbr (b i) ∨ _) ∧ ¬(a₀ p ∈ nbr (b i) ∨ _)
    simp [nbr,ne,ne.symm,B,L,Z,a₀,y,z₀,l₀]
  intro u hu v no vx vy va _
  have notB : v ∉ B p := fun h => no (mem_erase.mpr ⟨vy,h⟩)
  rw [dr u hu]
  exact Nat.lt_succ_of_le (outside true notB vx (fun _ => va) q)
end EarlyColors.Compact.V
