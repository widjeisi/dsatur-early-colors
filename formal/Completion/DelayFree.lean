module
public import Completion.DelayHard
@[expose] public section
namespace EarlyColors.Delay
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace V
variable {p : Par} {e : Bool}

variable {f : V p → Fin (p.m+2)} {P I : Finset (V p)} {v : V p} {d : Bool} {ρ : V p → ℕ} {m : ℕ}

theorem pickT (hf : (g p true).Proper f) (h : (g p true).Win d ρ f (insert x (Y p)) v) :
    v = t := by
  have low := p.low
  have off : t ∉ insert x (Y p) := by simp [Y]
  have eq : (g p true).N t ∩ insert x (Y p) = {x} := by
    ext b
    change b ∈ nbr true t ∩ _ ↔ _
    cases b <;> simp [nbr,A,U,Y,J]
  have st : (g p true).sat f (insert x (Y p)) t = 1 := by simp [sat,seen,eq]
  have a := le_antisymm (h.sat _ off) ((satFront hf Subset.rfl v).trans_eq st.symm)
  have b := h.tight off a (by simp [st,eq])
  have n := h.out
  cases v with
  | t => rfl
  | x => exact False.elim (n (by simp))
  | y _ => exact False.elim (n (by simp [Y]))
  | q => rw [degT,degQ] at b; simp at b;omega
  | a i => rw [degT,degA] at b;simp at b;omega
  | l i => rw [degT,degL] at b;simp at b
  | w _ => rw [degT,degW] at b;simp at b;omega
  | z => rw [degT,degZ] at b;simp at b;omega
  | u _ => rw [degT,degU] at b;simp at b;omega
  | o _ => rw [degT,degO] at b;simp at b;omega
  | leaf _ => rw [degT,degLeaf] at b;simp at b

def Hstage (P I : Finset (V p)) := insert t (insert x (P ∪ I))

theorem clH (p : Par) : (g p true).Clique (insert t (insert x (A p))) := by
  intro b hb v hv ne
  change v ∈ nbr true b
  simp only [mem_insert,A,mem_image] at hb hv
  rcases hb with rfl|rfl|⟨i,_,rfl⟩ <;> rcases hv with rfl|rfl|⟨j,_,rfl⟩ <;>
    simp_all [nbr,A,eq_comm]

theorem Hpalette (hf : (g p true).Proper f) (sub : P ⊆ Y p) (I : Finset (V p)) :
    (Hstage P I).image f = (insert t (insert x I)).image f := by
  apply Subset.antisymm
  · intro c h
    obtain ⟨b,m,rfl⟩ := mem_image.mp h
    rcases mem_insert.mp m with rfl|m
    · exact mem_image_of_mem _ (mem_insert_self _ _)
    rcases mem_insert.mp m with rfl|m
    · exact mem_image_of_mem _ (mem_insert_of_mem (mem_insert_self _ _))
    rcases mem_union.mp m with m|m
    · obtain ⟨j,_,rfl⟩ := mem_image.mp (sub m)
      exact mem_image.mpr ⟨t,mem_insert_self _ _,(colorY hf _).symm⟩
    exact mem_image_of_mem _ (mem_insert_of_mem (mem_insert_of_mem m))
  exact image_subset_image (insert_subset_insert _ (insert_subset_insert _ subset_union_right))

theorem Hmove (hf : (g p true).Proper f) (sub : P ⊆ Y p) (aI : I ⊆ A p)
    (i : Fin p.m) (off : a i ∉ I) (h : (g p true).Win d ρ f (Hstage P I) v) :
    v ∈ A p ∧ (g p true).price f (Hstage P I) v = 0 := by
  let K := insert t (insert x I)
  have ks : K ⊆ Hstage P I := insert_subset_insert _ (insert_subset_insert _ subset_union_right)
  have o : a i ∉ Hstage P I := by
    have n : a i ∉ P := fun m => by have := sub m; simp [Y] at this
    simp [Hstage,n,off]
  have edge : K ⊆ (g p true).N (a i) := by
    intro b m
    have ne : a i ≠ b := fun e => o (e.symm ▸ ks m)
    exact clH p (a i) (by simp [A]) b (insert_subset_insert _ (insert_subset_insert _ aI) m) ne
  have see : (Hstage P I).image f ⊆ (g p true).seen f (Hstage P I) v := by
    have max : (Hstage P I).image f ⊆ (g p true).seen f (Hstage P I) (a i) := by
      rw [Hpalette hf sub]
      exact image_subset_image (subset_inter edge ks)
    exact (eq_of_subset_of_card_le
      (show (g p true).seen f (Hstage P I) v ⊆ (Hstage P I).image f from
        image_subset_image inter_subset_right)
      ((card_le_card max).trans (h.sat _ o))).symm.subset
  refine ⟨?_,price_all see⟩
  have unique (b : V p) (m : b ∈ Hstage P I) (c : V p) (mc : c ∈ K) (eq : f b = f c) :
      b = c ∨ (b ∈ Y p ∧ c = t) := by
    have inj : Set.InjOn f K := Set.InjOn.mono
      (coe_subset.mpr (insert_subset_insert _ (insert_subset_insert _ aI))) ((g p true).clique_inj hf (clH p))
    by_cases inK : b ∈ K
    · exact .inl (inj inK mc eq)
    have bp : b ∈ P := by
      simp only [Hstage,K,mem_insert,mem_union] at m inK
      tauto
    have my := sub bp
    obtain ⟨j,_,rfl⟩ := mem_image.mp my
    exact .inr ⟨my,inj mc (show t ∈ K from mem_insert_self _ _) (eq.symm.trans (colorY hf _))⟩
  obtain ⟨b,hb,eb⟩ := mem_image.mp (see (mem_image_of_mem f (ks (show x ∈ K by simp [K]))))
  obtain ⟨r,hr,er⟩ := mem_image.mp (see (mem_image_of_mem f (ks (mem_insert_self t _))))
  obtain ⟨adj,m⟩ := mem_inter.mp hb
  obtain ⟨adj',m'⟩ := mem_inter.mp hr
  have bx : b = x := (unique b m x (by simp [K]) eb).resolve_right (by simp)
  subst b
  have vt := unique r m' t (mem_insert_self _ _) er
  have hit : v ∈ nbr true x := (g p true).symm _ _ adj
  have on : v ∈ nbr true r := (g p true).symm _ _ adj'
  rcases vt with rfl|⟨mem,_⟩
  · cases v <;> simp [nbr,A,Y,U,L,J] at hit on ⊢
  obtain ⟨j,_,rfl⟩ := mem_image.mp mem
  cases v <;> simp [nbr,A,Y,U,L,W] at hit on ⊢

theorem free {I : Finset (V p)} {m : ℕ}
    (hf : (g p true).Proper f) (sub : P ⊆ Y p) (aI : I ⊆ A p)
    (run : (g p true).Trace d ρ f (Hstage P I) m) : m = 0 := by
  by_cases done : I = A p
  · subst I
    have h := run.bound
    rw [Hpalette hf sub,card_image_of_injOn ((g p true).clique_inj hf (clH p)),
      card_insert_of_notMem (by simp [A]),card_insert_of_notMem (by simp [A]),sizeA] at h
    omega
  obtain ⟨b,mb,off⟩ := not_subset.mp (show ¬ A p ⊆ I from fun c => done (Subset.antisymm aI c))
  obtain ⟨i,_,rfl⟩ := mem_image.mp mb
  have op : a i ∉ P := fun m => by have := sub m; simp [Y] at this
  obtain ⟨v,n,w,r,h⟩ := run.pop (u:=a i) (by simp [Hstage,off,op])
  obtain ⟨mem,zero⟩ := Hmove hf sub aI i off w
  have o : v ∉ I := fun z' => w.out (by simp [Hstage,z'])
  have next := insert_subset mem aI
  have eq : insert v (Hstage P I) = Hstage P (insert v I) := by
    ext; simp [Hstage];tauto
  rw [eq] at r
  have ih := free hf sub next r
  omega
termination_by p.m - I.card
decreasing_by
  have j := card_le_card next
  rw [sizeA,card_insert_of_notMem o] at j
  rw [card_insert_of_notMem o];omega

end V
end EarlyColors.Delay
