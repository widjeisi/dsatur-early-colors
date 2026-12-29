import Completion.FLimits

/- Оценки для §§ 6 и 8. Из каталога formal после lake build Completion
   запустите lake env lean ShortBounds.lean.
   В файле использованы определения оригинальной статьи и уже доказанные леммы. -/
noncomputable section
namespace EarlyColors.Review
open Graph Filter Topology Paper Real Compact
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- Существование всех трёх минимумов в нужном диапазоне даёт одна пара из 6.1. -/
theorem chain (k : ℕ) (hk : 432 ≤ k) :
    √(k:ℝ) - 33*√(√(k:ℝ)) ≤ (m k:ℝ) - 2*k ∧
    m k ≤ M₀ k ∧ M₀ k ≤ M k ∧ M k ≤ 2*k + Nat.sqrt (8*k/3) + 21 := by
  obtain ⟨h,_,_,pair,up⟩ := Flex.universal k (by omega)
  have both := least_spec (P := DropAt k) ⟨_,pair⟩
  have orig : single false k (M k) := by
    obtain ⟨V,i,j,G,H,n,o,c,l,f,e,t,u⟩ := both.1
    exact ⟨V,i,j,G,H,n,o,c,l,f,e,t false,u false⟩
  have one := least_spec (P := single false k) ⟨_,orig⟩
  have graph := least_spec (P := Attained k) ⟨_,drop_attained pair⟩
  have att : Attained k (m k) := graph.1
  have ge := necessary (by omega : 3 ≤ k) att
  have lower := Paper.error (s := m k - 2*k) (by omega : 3 ≤ k)
    (by rw [Nat.add_sub_of_le ge]; exact att)
  rw [Nat.cast_sub ge] at lower
  push_cast at lower
  have bound : M k ≤ 2*k + (4*h+15) := both.2 _ pair
  refine ⟨by linarith,graph.2 _ ?_,one.2 _ orig,by omega⟩
  obtain ⟨V,i,j,G,_,n,_,c,l,⟨f,hf⟩,_,t,_⟩ := one.1
  refine ⟨V,i,j,G,n,c,l,⟨f,hf,G.replay _ _⟩,?_⟩
  intro u good r walk
  obtain ⟨ρ,rt,_⟩ := static_iff.mp walk
  exact t ρ u good _ rt.trace

def Estimates (g : ℕ → ℕ) : Prop :=
  1 ≤ liminf (normExcess g) atTop ∧
  liminf (normExcess g) atTop ≤ limsup (normExcess g) atTop ∧
  limsup (normExcess g) atTop ≤ Flex.coeff

/-- Предельные оценки для любой промежуточной функции. -/
theorem squeeze {g : ℕ → ℕ} (hg : ∀ k, 432 ≤ k → m k ≤ g k ∧ g k ≤ M k) :
    Estimates g := by
  have low : Tendsto (fun n : ℕ => (1:ℝ)-33/√(√(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((Real.tendsto_sqrt_atTop.comp sqrtInf).const_div_atTop 33)
  refine Paper.limits low (above Flex.coeff 21) ((eventually_ge_atTop 432).mono ?_)
  intro k hk
  obtain ⟨l,_,_,hi⟩ := chain k hk
  have a : (m k:ℝ) ≤ g k := by exact_mod_cast (hg _ hk).1
  have b : (g k:ℝ) ≤ 2*k + (Nat.sqrt (8*k/3):ℝ) + 21 := by
    exact_mod_cast ((hg k hk).2.trans hi)
  have pos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have sp := Real.sqrt_pos.mpr pos
  have qpos := Real.sqrt_pos.mpr sp
  unfold normExcess
  constructor
  · rw [le_div_iff₀ sp,sub_mul,one_mul,show (33:ℝ) / √(√(k:ℝ)) * √(k:ℝ) = 33*√(√(k:ℝ)) from by
      rw [div_mul_eq_mul_div,div_eq_iff qpos.ne']
      nlinarith [Real.sq_sqrt sp.le]]
    linarith
  rw [div_le_iff₀ sp,add_mul,div_mul_cancel₀ _ sp.ne']
  linarith [Flex.rootFloor k]

theorem three : Estimates m ∧ Estimates M₀ ∧ Estimates M := by
  have step (k : ℕ) (h : 432 ≤ k) : m k ≤ M₀ k ∧ M₀ k ≤ M k :=
    ⟨(chain k h).2.1,(chain k h).2.2.1⟩
  have le (k : ℕ) (h : 432 ≤ k) := (step k h).1.trans (step k h).2
  exact ⟨squeeze (fun k h => ⟨le_rfl, le k h⟩), squeeze step,
    squeeze (fun k h => ⟨le k h,le_rfl⟩)⟩

#print axioms chain
#print axioms three
end EarlyColors.Review
end

namespace EarlyColors.Review
open Graph Paper Compact
set_option autoImplicit false

/-- Достаточно двух диапазонов с общей границей 52². -/
theorem small_range (k : ℕ) (lo : 432 ≤ k) (hi : k ≤ 2704) :
    rootUp (4*(k-1)) ≤ Nat.sqrt (3*k) + 15 := by
  let a := rootUp (4*(k-1))
  have asq : (a-1)*(a-1) < 4*(k-1) := (rootUp_spec (by omega : 0 < 4*(k-1))).1
  have au : a ≤ 104 := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show 104 ≤ a-1 by omega)
    omega
  by_cases small : a ≤ 15
  · change a ≤ _
    omega
  have asq' : (a-15)*(a-15) ≤ 3*k := by
    have pos : 0 ≤ (a-9:ℤ) * (105-a:ℤ) :=
      mul_nonneg (by omega) (by omega)
    have eq : (a-1:ℕ)+1 = a := by omega
    have eq' : (a-15:ℕ)+15 = a := by omega
    have eq'' : k-1+1=k := by omega
    zify at asq eq eq' eq'' ⊢
    nlinarith
  have := Nat.le_sqrt.mpr asq'
  change a ≤ _
  omega

theorem large_range (k : ℕ) (lo : 2704 ≤ k) :
    Nat.sqrt (8*k/3) + 5 ≤ Nat.sqrt (3*k) := by
  let a := Nat.sqrt (8*k/3)
  have ha : 84 ≤ a := Nat.le_sqrt.mpr (by omega)
  have sq : a*a ≤ 8*k/3 := Nat.sqrt_le _
  have b : 3*(a*a) ≤ 8*k := by omega
  apply Nat.le_sqrt.mpr
  change (a+5)*(a+5) ≤ 3*k
  nlinarith

/-- Вторая часть теоремы B из предложений 2.2 и 6.1. Сохраняются оба правила
сравнения степеней и неравенство для всех k ≥ 432. -/
theorem edge_bound (k : ℕ) (hk : 432 ≤ k) :
    ∃ n, DropAt k n ∧ n ≤ 2*k + Nat.sqrt (3*k) + 16 := by
  by_cases h : k ≤ 2704
  · refine ⟨_,Compact.V.all_pairs k (by omega),?_⟩
    have := small_range k hk h
    omega
  obtain ⟨_,_,_,pair,up⟩ := Flex.universal k (by omega)
  refine ⟨_,pair,?_⟩
  have := large_range k (by omega)
  omega

#print axioms edge_bound
end EarlyColors.Review

/- Верхняя оценка A. Для больших k достаточно построения 6.1 с двумя изменениями.
   Оставляем один выделенный лист и h+14 других вершин в L.
   Число соседей p₁ в L уменьшается на один до h−7, как у p₂.
   В этой части рассматривается только первый граф, поэтому порядок внутри S
   не фиксирован. Остальные определения и доказательства адаптированы из
   Completion/F*.lean. Используется отдельное пространство имён Trim. -/

-- FIndex
section
namespace EarlyColors.Trim
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

/- m = k-1. The constraints leave at least ten vertices in W. -/
structure Par where
  m : ℕ
  h : ℕ
  high : 9 ≤ h
  room : h+10 ≤ m
  cap : m ≤ 2*h*(3*h-3)

namespace Par
variable (p : Par)
abbrev Z := Fin (2*p.h)
abbrev L := Fin (p.h+14)
abbrev T := Fin (p.h-8)
abbrev W := Fin (p.m-(p.h-2))
def box (i : Fin p.m) : p.Z :=
  ⟨i.val % (2*p.h), Nat.mod_lt _ (by have := p.high; omega)⟩
def group (j : p.Z) := univ.filter (fun i => p.box i = j)

theorem cap_group (j : p.Z) : (p.group j).card ≤ 3*p.h-3 := by
  rw [← card_range (3*p.h-3)]
  apply card_le_card_of_injOn (fun i : Fin p.m => i.val / (2*p.h))
  · intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by have := p.high; omega)).mpr
      (by rw [Nat.mul_comm]; exact i.isLt.trans_le p.cap))
  · intro i hi l hl e
    have eq : i.val % (2*p.h) = l.val % (2*p.h) :=
      congrArg Fin.val (((mem_filter.mp hi).2).trans ((mem_filter.mp hl).2).symm)
    have ha := Nat.mod_add_div i.val (2*p.h)
    have hb := Nat.mod_add_div l.val (2*p.h)
    change i.val / (2*p.h) = l.val / (2*p.h) at e
    rw [eq,e] at ha
    exact Fin.ext (ha.symm.trans hb)

def cut {n : ℕ} (a : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < a

@[simp] theorem in_cut {n a : ℕ} {i : Fin n} : i ∈ cut a ↔ i.val < a := by simp [cut]

theorem cut_size {n a : ℕ} (h : a ≤ n) : (cut (n := n) a).card = a := by
  have eq : (cut (n := n) a).image Fin.val = range a := by
    ext x
    simp only [mem_image,in_cut,mem_range]
    exact ⟨fun ⟨i,hi,eq⟩ => eq ▸ hi,fun hx => ⟨⟨x,by omega⟩,hx,rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective,eq,card_range]

def useMain : Finset p.Z := cut (p.h+1)

def block (i : Fin 6) : Finset p.Z :=
  if i.val < 2 then ∅ else if i.val < 4 then cut (p.h+1) else univ \ cut (p.h+1)
def skip (j : p.Z) := univ.filter (fun i => j ∈ p.block i)
@[simp] theorem sizeMain : p.useMain.card = p.h+1 := cut_size (by have := p.high; omega)
@[simp] theorem sizeSkip (j : p.Z) : (p.skip j).card = 2 := by
  by_cases a : j.val < p.h+1
  · have eq : p.skip j = cut 4 \ cut 2 := by
      ext i
      simp [skip,block]
      split_ifs <;> simp [a] <;> omega
    rw [eq,card_sdiff_of_subset (by intro i h; simp at *; omega),
      cut_size (by decide),cut_size (by decide)]
  have eq : p.skip j = univ \ cut 4 := by
    ext i
    simp [skip,block]
    split_ifs <;> simp [a] <;> omega
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,cut_size (by decide)]
end Par
end EarlyColors.Trim
end

-- FPairGraph
section
namespace EarlyColors.Trim
open Finset
set_option autoImplicit false
set_option maxHeartbeats 6500000

def a0 (p : Par) : Fin p.m := ⟨0,by have := p.room;omega⟩
def z0 (p : Par) := p.box (a0 p)
theorem zval (p : Par) : (z0 p).val = 0 := by simp [z0,Par.box,a0]
theorem main0 (p : Par) : z0 p ∈ p.useMain := by simp [Par.useMain,zval]
def exc (p : Par) (i : Fin 6) := (p.block i).erase (z0 p)
def skip (p : Par) (j : p.Z) := univ.filter (fun i => j ∈ exc p i)
def boost (p : Par) (i : Fin 6) : Finset p.L :=
  Par.cut (if i.val < 2 then p.h-7 else if i.val < 4 then p.h+1 else p.h)
theorem skip_eq (p : Par) (j : p.Z) : skip p j = if j = z0 p then ∅ else p.skip j := by
  ext i
  simp [skip,exc,Par.skip]
  split <;> simp_all
theorem ex_size (p : Par) (i : Fin 6) : (exc p i).card =
    if i.val < 2 then 0 else if i.val < 4 then p.h else p.h-1 := by
  have := p.high
  unfold exc Par.block
  split
  · simp
  split
  · rw [card_erase_of_mem (by simp [zval]),Par.cut_size (by omega)]
    omega
  rw [erase_eq_of_notMem (by simp [zval]),card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,Par.cut_size (by omega)]
  omega
theorem boost_size (p : Par) (i : Fin 6) : (boost p i).card =
    if i.val < 2 then p.h-7 else if i.val < 4 then p.h+1 else p.h := by
  apply Par.cut_size
  split_ifs <;> omega
/- c indexes the second clique on the complementary palette. -/
inductive V (p : Par) where
  | x | y | o | leaf
  | a (i : Fin p.m)
  | w (i : p.W)
  | r (i : Fin 6)
  | d (i : Fin 6)
  | t (i : p.T)
  | c (i : p.T)
  | z (i : p.Z)
  | l (i : p.L)
deriving DecidableEq

namespace V
variable {p : Par}

def A (p : Par) : Finset (V p) := univ.image a
def W (p : Par) : Finset (V p) := univ.image w
def R (p : Par) : Finset (V p) := univ.image r
def D (p : Par) : Finset (V p) := univ.image d
def T (p : Par) : Finset (V p) := univ.image t
def C (p : Par) : Finset (V p) := univ.image c
def Z (p : Par) : Finset (V p) := univ.image z
def L (p : Par) : Finset (V p) := univ.image l

instance (p : Par) : Fintype (V p) where
  elems := insert x (insert y (insert o (insert leaf (A p ∪ W p ∪ R p ∪ D p ∪ T p ∪ C p ∪ Z p ∪ L p))))
  complete := by intro v; cases v <;> simp [A,W,R,D,T,C,Z,L]

@[simp] theorem sizeA (p : Par) : (A p).card = p.m := by
  rw [A,card_image_of_injective _ (fun _ _ h => a.inj h),card_fin]
@[simp] theorem sizeW (p : Par) : (W p).card = p.m-(p.h-2) := by
  rw [W,card_image_of_injective _ (fun _ _ h => w.inj h),card_fin]
@[simp] theorem sizeR (p : Par) : (R p).card = 6 := by
  rw [R,card_image_of_injective _ (fun _ _ h => r.inj h),card_fin]
@[simp] theorem sizeD (p : Par) : (D p).card = 6 := by
  rw [D,card_image_of_injective _ (fun _ _ h => d.inj h),card_fin]
@[simp] theorem sizeT (p : Par) : (T p).card = p.h-8 := by
  rw [T,card_image_of_injective _ (fun _ _ h => t.inj h),card_fin]
@[simp] theorem sizeC (p : Par) : (C p).card = p.h-8 := by
  rw [C,card_image_of_injective _ (fun _ _ h => c.inj h),card_fin]
@[simp] theorem sizeZ (p : Par) : (Z p).card = 2*p.h := by
  rw [Z,card_image_of_injective _ (fun _ _ h => z.inj h),card_fin]
@[simp] theorem sizeL (p : Par) : (L p).card = p.h+14 := by
  rw [L,card_image_of_injective _ (fun _ _ h => l.inj h),card_fin]

theorem order (p : Par) : Fintype.card (V p) = 2*(p.m+1)+ (4*p.h+14) := by
  change (insert x (insert y (insert o (insert leaf (A p ∪ W p ∪ R p ∪ D p ∪ T p ∪ C p ∪ Z p ∪ L p))))).card = _
  repeat rw [card_insert_of_notMem (by simp [A,W,R,D,T,C,Z,L])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,W,R,D,T,C,Z,L])]
  simp only [sizeA,sizeW,sizeR,sizeD,sizeT,sizeC,sizeZ,sizeL]
  have := p.room
  have := p.high
  omega

def nbr (e : Bool) : V p → Finset (V p)
  | x => insert leaf (insert y (A p ∪ T p ∪ C p ∪ L p))
  | leaf => {x}
  | y => insert x (W p ∪ R p ∪ Z p ∪ (if e then {a (a0 p)} else ∅))
  | o => W p ∪ R p ∪ D p ∪ T p ∪ C p
  | a i => insert x (insert (z (p.box i)) ((A p).erase (a i))) ∪ (if i = a0 p then T p ∪ (if e then {y} else ∅) else ∅)
  | w i => insert y (insert o ((W p).erase (w i) ∪ R p ∪ D p ∪ T p ∪ C p ∪ Z p))
  | r i => insert y (insert o (W p ∪ (R p).erase (r i) ∪ (D p).erase (d i) ∪
      (if i = 0 then ∅ else T p) ∪ (if i = 1 then ∅ else C p) ∪
      (univ \ exc p i).image z ∪ (boost p i).image l))
  | d i => insert o (W p ∪ (R p).erase (r i) ∪ (D p).erase (d i) ∪
      T p ∪ C p ∪ (exc p i).image z)
  | t i => insert (a (a0 p)) (insert x (insert o (W p ∪ (R p).erase (r 0) ∪ D p ∪
      (T p).erase (t i) ∪ p.useMain.image z)))
  | c i => insert x (insert o (W p ∪ (R p).erase (r 1) ∪ D p ∪
      (C p).erase (c i) ∪ (univ \ p.useMain).image z))
  | z j => insert y (W p ∪ (univ \ skip p j).image r ∪ (skip p j).image d ∪
      (if j ∈ p.useMain then T p else C p) ∪ (p.group j).image a)
  | l j => insert x ((univ.filter fun i => j ∈ boost p i).image r)

variable {e : Bool}
theorem simple (v : V p) : v ∉ nbr e v := by
  cases v <;> simp [nbr,A,W,R,D,T,C,Z,L] <;> split_ifs <;> simp

theorem undirected (v u : V p) : u ∈ nbr e v → v ∈ nbr e u := by
  cases v <;> cases u <;>
    simp [nbr,A,W,R,D,T,C,Z,L,Par.group,skip,eq_comm] <;>
    split_ifs <;> simp_all

def g (p : Par) (e : Bool) : Graph (V p) := ⟨nbr e,simple,undirected⟩

end V
end EarlyColors.Trim
end

-- FPairColors
section
namespace EarlyColors.Trim
open Finset
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace V
variable {p : Par} {e : Bool}

def base (p : Par) := insert o (W p ∪ D p ∪ T p)
def front (p : Par) := insert y (W p ∪ R p)
def allB (p : Par) := insert x (W p ∪ R p ∪ T p)

theorem base_card (p : Par) : (base p).card = p.m+1 := by
  unfold base
  rw [card_insert_of_notMem (by simp [W,D,T])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,D,T])]
  have := p.room
  have := p.high
  simp
  omega

theorem all_card (p : Par) : (allB p).card = p.m+1 := by
  unfold allB
  rw [card_insert_of_notMem (by simp [W,R,T])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,T])]
  have := p.room
  have := p.high
  simp
  omega

theorem is_base (p : Par) : (g p e).Clique (base p) := by
  intro u hu v hv ne
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at hu hv
  change v ∈ nbr e u
  rcases hu with rfl|((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩) <;>
    rcases hv with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩) <;>
    simp_all [nbr,W,R,D,T,C,eq_comm]

theorem is_front (p : Par) : (g p e).Clique (front p) := by
  intro u hu v hv ne
  simp only [front,mem_insert,mem_union,W,R,mem_image] at hu hv
  change v ∈ nbr e u
  rcases hu with rfl|(⟨i,_,rfl⟩|⟨i,_,rfl⟩) <;>
    rcases hv with rfl|(⟨j,_,rfl⟩|⟨j,_,rfl⟩) <;>
    simp_all [nbr,W,R,D,eq_comm]

theorem connected (p : Par) (s : Finset (V p)) (hs : s.Nonempty) (ss : s ≠ univ) :
    ∃ u ∈ s, ∃ v ∈ (g p e).N u, v ∉ s := by
  by_contra no
  have closed (u v : V p) (hu : u ∈ s) (e : v ∈ nbr e u) : v ∈ s :=
    by by_contra hv; exact no ⟨u,hu,v,e,hv⟩
  have ry : r 0 ∈ nbr e (y : V p) := by simp [nbr,W,R,Z]
  have ro : r 0 ∈ nbr e (o : V p) := by simp [nbr,W,R,D,T,C]
  have root (u : V p) : u = x ∨ u = o ∨ u ∈ D p ∨ u ∈ nbr e x ∨ u ∈ nbr e y := by
    cases u <;> simp [nbr,A,D,T,C,L,W,R,Z]
  obtain ⟨u,hu⟩ := hs
  have hx : (x : V p) ∈ s := by
    rcases root u with rfl|rfl|a|a|a
    · exact hu
    · exact closed y x (closed (r 0) y (closed o _ hu ro) (undirected _ _ ry))
        (by simp [nbr])
    · have od : u ∈ nbr e o := by simp [nbr,a]
      exact closed y x (closed (r 0) y (closed o _ (closed _ o hu (undirected _ _ od)) ro)
        (undirected _ _ ry)) (by simp [nbr])
    · exact closed _ _ hu (undirected _ _ a)
    exact closed y x (closed _ _ hu (undirected _ _ a)) (by simp [nbr])
  have hy := closed x y hx (by simp [nbr])
  apply ss
  exact eq_univ_of_forall (fun v => by
    rcases root v with rfl|rfl|a|a|a
    · exact hx
    · exact closed (r 0) o (closed y _ hy ry) (undirected _ _ ro)
    · have od : v ∈ nbr e o := by simp [nbr,a]
      exact closed _ _ (closed (r 0) o (closed y _ hy ry) (undirected _ _ ro)) od
    · exact closed x _ hx a
    exact closed y _ hy a)



variable {f : V p → Fin (p.m+1)} (hf : (g p e).Proper f)
include hf

/-- It suffices to see the colours of all other vertices of the fixed
k-clique. These colours can be supplied by copies. -/
theorem forced {u b : V p} (cover : ∀ a ∈ base p, a ≠ b →
    ∃ v ∈ nbr e u, f v = f a) : f u = f b := by
  have eq : (base p).image f = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn ((g p e).clique_inj hf (is_base (e := e) p)),base_card,card_fin])
  obtain ⟨a,ma,ea⟩ := mem_image.mp (eq.symm ▸ mem_univ (f u) : f u ∈ (base p).image f)
  by_cases e : a = b
  · exact ea.symm.trans (congrArg f e)
  obtain ⟨v,hv,ev⟩ := cover _ ma e
  exact False.elim (hf _ _ hv (ev.trans ea))

/-- The two cliques use the same complementary set of colours. -/
theorem palette (i : p.T) : ∃ j : p.T, f (c j) = f (t i) := by
  let B := insert o (W p ∪ D p ∪ C p)
  have cl : (g p e).Clique B := by
    intro u hu v hv ne
    simp only [B,mem_insert,mem_union,W,D,C,mem_image] at hu hv
    change v ∈ nbr e u
    rcases hu with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩) <;>
      rcases hv with rfl|((⟨k,_,rfl⟩|⟨k,_,rfl⟩)|⟨k,_,rfl⟩) <;>
      simp_all [nbr,W,R,D,C,eq_comm]
  have size : B.card = p.m+1 := by
    unfold B
    rw [card_insert_of_notMem (by simp [W,D,C])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,D,C])]
    have := p.room
    have := p.high
    simp
    omega
  have all : B.image f = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn ((g p e).clique_inj hf cl),size,card_fin])
  obtain ⟨v,hv,eq⟩ := mem_image.mp (show f (t i) ∈ B.image f by rw [all];simp)
  by_cases hc : v ∈ C p
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact ⟨j,eq⟩
  have ed : v ∈ nbr e (t i) := by
    simp only [B,mem_insert,mem_union] at hv
    simp only [nbr,mem_insert,mem_union]
    tauto
  exact False.elim (hf _ _ ed eq)

theorem sameR (i : Fin 6) : f (r i) = f (d i) := by
  apply forced hf
  intro b mem ne
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at mem
  rcases mem with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)
  · exact ⟨o,by simp [nbr],rfl⟩
  · exact ⟨w j,by simp [nbr,W],rfl⟩
  · exact ⟨d j,by simp at ne; simp [nbr,D,ne],rfl⟩
  by_cases h : i = 0
  · subst i; obtain ⟨l,hl⟩ := palette hf j; exact ⟨c l,by simp [nbr,C],hl⟩
  exact ⟨t j,by simp [nbr,T,h],rfl⟩

theorem sameZ (i : p.Z) : f (z i) = f o := by
  apply forced hf
  intro b mem ne
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at mem
  rcases mem with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)
  · exact False.elim (ne rfl)
  · exact ⟨w j,by simp [nbr,W],rfl⟩
  · by_cases h : j ∈ skip p i
    · exact ⟨d j,by simp [nbr,h],rfl⟩
    exact ⟨r j,by simp [nbr,h],sameR hf j⟩
  by_cases h : i ∈ p.useMain
  · exact ⟨t j,by simp [nbr,T,h],rfl⟩
  obtain ⟨l,hl⟩ := palette hf j
  exact ⟨c l,by simp [nbr,C,h],hl⟩

theorem sameX : f x = f o := by
  have cl : (g p e).Clique (A p) := by
    intro b hb w he ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    change w ∈ nbr e (a i)
    simp [nbr,he,ne.symm]
  have sub : A p ⊆ (g p e).N x := by change A p ⊆ nbr e x; intro v hv; simp [nbr,hv]
  symm
  apply Graph.missing hf cl (by simp) sub
  intro bad
  obtain ⟨v,m,eq⟩ := mem_image.mp bad
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have ed : z (p.box i) ∈ nbr e (a i) := by simp [nbr]
  exact hf _ _ ed ((sameZ hf _).trans eq.symm)

def mirror : V p → V p
  | x => o
  | r i => d i
  | v => v

theorem onB : Set.InjOn f (allB p) := by
  have rep (u : V p) (hu : u ∈ allB p) : mirror u ∈ base p ∧ f u = f (mirror u) := by
    cases u <;> simp [allB,W,R,T] at hu <;> simp [base,W,D,T,mirror,sameX hf,sameR hf]
  intro u hu v hv eq
  have a := rep _ hu
  have b := rep _ hv
  have z := (g p e).clique_inj hf (is_base (e := e) p) a.1 b.1 (a.2.symm.trans (eq.trans b.2))
  change u ∈ allB p at hu
  change v ∈ allB p at hv
  cases u <;> cases v <;> simp [allB,W,R,T] at hu hv <;> simp [mirror] at z ⊢ <;> assumption

theorem x_blocked : f x ∉ (front p).image f := by
  intro h
  obtain ⟨v,hv,eq⟩ := mem_image.mp h
  rcases mem_insert.mp hv with rfl|a
  · exact hf x y (by change y ∈ nbr e (x : V p); simp [nbr]) eq
  have mb : v ∈ allB p := mem_insert_of_mem (mem_union_left _ a)
  have e := onB hf mb (mem_insert_self _ _) eq
  subst v
  simp [W,R] at a

end V
end EarlyColors.Trim
end

-- FPairDegrees
section
namespace EarlyColors.Trim
open Finset
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace V
variable {p : Par} {e : Bool}

/- All degree comparisons use the initial graph. -/
theorem degX : (g p e).deg x = p.m + 3*p.h := by
  have := p.high
  have := p.room
  change (nbr e (x : V p)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [A,T,C,L])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,T,C,L])]
  simp at *
  omega


theorem degLeaf : (g p e).deg leaf = 1 := card_singleton _
theorem degY : (g p e).deg y = p.m + p.h + 9 + (if e then 1 else 0) := by
  have := p.high
  have := p.room
  change (nbr e (y : V p)).card = _
  cases e <;> simp [nbr]
  all_goals
    repeat rw [card_insert_of_notMem (by simp [W,R,Z])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,Z])]
    simp
    omega

theorem degA (i : Fin p.m) : (g p e).deg (a i) = p.m + 1 + (if i = a0 p then p.h-8+(if e then 1 else 0) else 0) := by
  have := p.high
  have := p.room
  change (nbr e (a i)).card = _
  by_cases h : i = a0 p <;> cases e <;> simp [nbr,h]
  all_goals
    repeat rw [card_insert_of_notMem (by simp [A,T])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,A,T])]
    repeat rw [card_erase_of_mem (by simp [A])]
    simp
    omega

theorem degO : (g p e).deg o = p.m + p.h - 2 := by
  have := p.high
  have := p.room
  change (nbr e (o : V p)).card = _
  simp only [nbr]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
  simp at *
  omega

theorem degW (i : p.W) : (g p e).deg (w i) = p.m + 3*p.h - 1 := by
  have := p.high
  have := p.room
  change (nbr e (w i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C,Z])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C,Z])]
  repeat rw [card_erase_of_mem (by simp [W])]
  simp at *
  omega

theorem degD (i : Fin 6) : (g p e).deg (d i) = p.m + p.h - 3 + (if i.val < 2 then 0 else if i.val < 4 then p.h else p.h-1) := by
  have := p.high
  have := p.room
  change (nbr e (d i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
  repeat rw [card_erase_of_mem (by simp [R,D])]
  rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
  simp [ex_size]
  omega

theorem degT (i : p.T) : (g p e).deg (t i) = p.m + p.h + 8 := by
  have := p.high
  have := p.room
  change (nbr e (t i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,T])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T])]
  repeat rw [card_erase_of_mem (by simp [R,T])]
  rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
  simp at *
  omega

theorem degC (i : p.T) : (g p e).deg (c i) = p.m + p.h + 5 := by
  have := p.high
  have := p.room
  change (nbr e (c i)).card = _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp [W,R,D,C])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,C])]
  repeat rw [card_erase_of_mem (by simp [R,C])]
  rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
  repeat rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  simp at *
  omega

theorem degR (i : Fin 6) : (g p e).deg (r i) = p.m + 3*p.h - 1 := by
  have := p.high
  have := p.room
  change (nbr e (r i)).card = _
  simp only [nbr]
  split_ifs <;> try simp only [union_empty]
  all_goals
    repeat rw [card_insert_of_notMem (by simp [W,R,D,T,C])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,D,T,C])]
    repeat rw [card_erase_of_mem (by simp [R,D])]
    rw [card_image_of_injective _ (fun _ _ h => z.inj h)]
    rw [card_image_of_injective _ (fun _ _ h => l.inj h)]
    repeat rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [boost_size,ex_size] at *
    split_ifs at * <;> simp_all only [Fin.ext_iff] <;> omega

theorem degZeq (i : p.Z) : (g p e).deg (z i) = p.m + 1 + (p.group i).card := by
  have := p.high
  have := p.room
  change (nbr e (z i)).card = _
  simp only [nbr]
  split_ifs
  all_goals
    repeat rw [card_insert_of_notMem (by simp [W,T,C])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,T,C])]
    have le := card_le_univ (skip p i)
    rw [card_image_of_injective _ (fun _ _ h => a.inj h)]
    rw [card_image_of_injective _ (fun _ _ h => d.inj h)]
    rw [card_image_of_injective _ (fun _ _ h => r.inj h)]
    repeat rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp at *
    omega

theorem degZ (i : p.Z) : (g p e).deg (z i) ≤ p.m + 3*p.h - 2 := by
  rw [degZeq]
  have := p.cap_group i
  have := p.high
  omega

theorem degL (i : p.L) : (g p e).deg (l i) ≤ 7 := by
  have := p.high
  have := p.room
  change (nbr e (l i)).card ≤ _
  simp only [nbr]
  repeat rw [card_insert_of_notMem (by simp)]
  have := card_le_univ (univ.filter (fun j => i ∈ boost p j))
  rw [card_image_of_injective _ (fun _ _ h => r.inj h)]
  simp at *
  omega

end V
end EarlyColors.Trim
end

-- FPaint
section
namespace EarlyColors.Trim.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {p : Par} {e : Bool}

abbrev mark (p : Par) : V p := a (a0 p)
abbrev special (p : Par) : V p := z (z0 p)
abbrev S (p : Par) := W p ∪ R p

def paint (j : p.T) : V p → Fin (p.m+1)
  | x | z _ | o => 0
  | a i => ⟨if i.val < p.h-2 then p.m-(p.h-2)+i.val+1 else i.val-(p.h-2)+1,by
      have := p.room; split <;> omega⟩
  | w i => ⟨i.val + 1,by have := i.isLt; change _ < p.m-(p.h-2) at this; omega⟩
  | r i | d i => ⟨p.m-(p.h-2)+i.val+1,by have := p.room; have := p.high; omega⟩
  | t i | c i => ⟨p.m-(p.h-2)+6+i.val+1,by have := p.room; have := i.isLt; change _ < p.h-8 at this; omega⟩
  | y | l _ | leaf => ⟨p.m-(p.h-2)+6+j.val+1,by have := p.room; have := j.isLt; change _ < p.h-8 at this; omega⟩

theorem proper (j : p.T) : (g p e).Proper (paint j) := by
  intro u v ed eq
  have := p.room
  have := p.high
  have color := congrArg Fin.val eq
  clear eq
  change v ∈ nbr e u at ed
  cases u <;> cases v <;>
    simp [nbr,A,W,R,D,T,C,Z,L] at ed <;>
    (try split_ifs at ed) <;> (try simp at ed) <;>
    simp [paint] at color <;> (try split_ifs at color) <;>
    (try omega)
  all_goals try exact ed (Fin.ext color)
  all_goals have hz : (a0 p).val = 0 := rfl; omega


end EarlyColors.Trim.V
end

-- FGuard
section
namespace EarlyColors.Trim.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {p : Par} {e : Bool}
variable {f : V p → Fin (p.m+1)} {s : Finset (V p)} {u : V p}

def ready (p : Par) := insert x (W p ∪ R p)

theorem cap (f : V p → Fin (p.m+1)) (u : V p) (D : Finset (V p)) (sub : D ⊆ s)
    (miss : ∀ w ∈ D, w ∉ nbr e u) : (g p e).sat f s u + D.card ≤ s.card := by
  have b : ((g p e).N u ∩ s) ⊆ s \ D := by
    intro w h
    obtain ⟨e,m⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨m,fun hw => miss w hw e⟩
  have le : (g p e).sat f s u ≤ (s \ D).card := card_image_le.trans (card_le_card b)
  rw [card_sdiff_of_subset sub] at le
  have := card_le_card sub
  omega

theorem limitZ (f : V p → Fin (p.m+1)) (sub : ready p ⊆ s) (j : p.Z) (ne : j ≠ z0 p) :
    (g p e).sat f (insert y s) (z j) + 2 ≤ s.card := by
  let E := insert x ((p.skip j).image (r : Fin 6 → V p))
  have sz : E.card = 3 := by
    unfold E
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (fun _ _ h => r.inj h)]
    simp
  have inc : E ⊆ insert y s := by
    intro w hw
    apply mem_insert_of_mem
    apply sub
    rcases mem_insert.mp hw with rfl|a
    · exact mem_insert_self _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    simp [ready,R]
  have no (v) (hv : v ∈ E) : v ∉ nbr e (z j) := by
    rcases mem_insert.mp hv with rfl|a
    · simp [nbr,W]; split_ifs <;> simp [T,C]
    obtain ⟨i,h,rfl⟩ := mem_image.mp a
    simp [nbr,W,h,skip_eq,ne]; split_ifs <;> simp [T,C]
  have := cap f (z j) E inc no
  have := card_insert_le y s
  omega


def stage (e : Bool) (s : Finset (V p)) :=
  insert y (insert (special p) (if e then insert (mark p) s else s))

theorem mem_stage {w : V p} : w ∈ stage e s ↔
    w = y ∨ w = special p ∨ (e = true ∧ w = mark p) ∨ w ∈ s := by
  cases e <;> simp [stage]
theorem left_in : s ⊆ stage e s := fun _ h => mem_stage.mpr (.inr (.inr (.inr h)))
theorem yout (i : s ⊆ allB p) : y ∉ s := fun h => by simpa [allB,W,R,T] using i h
theorem t_off (i : p.T) (off : t i ∉ s) : t i ∉ stage e s := by simp [mem_stage,special,mark,off]

theorem guard (hf : (g p e).Proper f) (sub : ready p ⊆ s) (inside : s ⊆ allB p)
    (out : u ∉ stage e s) (nt : u ∉ T p) :
    ((g p e).sat f (stage e s) u + 2 ≤ s.card) ∨
    ((g p e).sat f (stage e s) u + 1 ≤ s.card ∧ (g p e).deg u + 2 ≤ p.m+p.h+8) := by
  have data := out
  rw [mem_stage] at data
  simp only [not_or] at data
  have no : u ∉ ready p := fun h => data.2.2.2 (sub h)
  have := p.room
  have := p.high
  by_cases nz : u ∈ Z p
  · obtain ⟨i,_,rfl⟩ := mem_image.mp nz
    have ne : i ≠ z0 p := fun eq => data.2.1 (by rw [eq])
    have inc : (g p e).N (z i) ∩ stage e s ⊆ (g p e).N (z i) ∩ insert y s := by
      intro v h
      obtain ⟨a,b⟩ := mem_inter.mp h
      refine mem_inter.mpr ⟨a,?_⟩
      rcases mem_stage.mp b with rfl|rfl|⟨_,rfl⟩|c
      · simp
      · change special p ∈ nbr e (z i) at a
        simp [nbr,special,W] at a; split_ifs at a <;> simp [T,C] at a
      · change mark p ∈ nbr e (z i) at a
        simp [mark,nbr,Par.group,show p.box (a0 p) ≠ i from Ne.symm ne,W] at a
        split_ifs at a <;> simp [T,C] at a
      exact mem_insert_of_mem c
    exact .inl ((Nat.add_le_add_right (card_le_card (image_subset_image (f:=f) inc)) 2).trans
      (limitZ (e:=e) f sub i ne))
  by_cases na : u ∈ A p
  · obtain ⟨i,_,rfl⟩ := mem_image.mp na
    have inc : (g p e).seen f (stage e s) (a i) ⊆ {f x,f (mark p)} ∪ (T p ∩ s).image f := by
      intro c hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      obtain ⟨a',b⟩ := mem_inter.mp hv
      change v ∈ nbr e (a i) at a'
      rcases mem_stage.mp b with rfl|rfl|⟨_,rfl⟩|h
      · simp [nbr,A,T] at a'
        split_ifs at a' <;> simp_all [mark]
      · simp [special,sameX hf,sameZ hf]
      · simp
      have m := inside h
      have noA : v ∉ A p := by cases v <;> simp [allB,W,R,T,A] at m ⊢
      have noz : v ≠ z (p.box i) := by rintro rfl; simp [allB,W,R,T] at m
      have noy : v ≠ y := by rintro rfl; exact yout inside h
      by_cases vv : v = x
      · subst v; simp
      apply mem_union_right
      exact mem_image_of_mem _ (mem_inter.mpr ⟨by
        simp [nbr,noA,noz,vv] at a'
        split_ifs at a' <;> simp_all,h⟩)
    have le := (card_le_card inc).trans (card_union_le _ _)
    have h₁ := card_insert_le (f x) {f (mark p)}
    have h₂ : ((T p ∩ s).image f).card ≤ (T p ∩ s).card := card_image_le
    have inc2 : ready p ∪ (T p ∩ s) ⊆ s := union_subset sub inter_subset_right
    have h₃ := card_le_card inc2
    rw [card_union_of_disjoint (by simp [disjoint_left,ready,W,R,T]),ready,
      card_insert_of_notMem (by simp [W,R]),card_union_of_disjoint (by simp [disjoint_left,W,R]),sizeR] at h₃
    simp only [card_singleton] at h₁
    left;unfold Graph.sat;omega
  by_cases nd : u ∈ D p
  · obtain ⟨i,_,rfl⟩ := mem_image.mp nd
    have inc : (g p e).N (d i) ∩ stage e s ⊆ s \ {x,r i} := by
      intro v h
      obtain ⟨a,b⟩ := mem_inter.mp h
      change v ∈ nbr e (d i) at a
      rcases mem_stage.mp b with rfl|rfl|⟨_,rfl⟩|c
      · simp [nbr,W,R,D,T,C] at a
      · simp [special,nbr,W,R,D,T,C,exc] at a
      · simp [mark,nbr,W,R,D,T,C] at a
      apply mem_sdiff.mpr
      refine ⟨c,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl) <;> simp [nbr,W,R,D,T,C] at a
    have b := cap_at (f:=f) inc
    have sub2 : ({x,r i} : Finset (V p)) ⊆ s := by
      apply Subset.trans _ sub
      simp [insert_subset_iff,ready,R]
    have le := card_le_card sub2
    rw [card_sdiff_of_subset sub2] at b
    simp at le b
    left; omega
  right
  have prop : (g p e).deg u + 2 ≤ p.m+p.h+8 ∧ y ∉ nbr e u ∧ special p ∉ nbr e u ∧
      mark p ∉ nbr e u ∧ ∃ v ∈ ready p, v ∉ nbr e u := by
    have ny := data.1
    cases u <;> simp [ready,W,R,T,Z,A,D] at no nt nz na nd <;> try contradiction
    · exact ⟨by rw [degO];omega,by simp [nbr,W,R,D,T,C],by simp [special,nbr,W,R,D,T,C],
        by simp [mark,nbr,W,R,D,T,C],x,by simp [ready],by simp [nbr,W,R,D,T,C]⟩
    · exact ⟨by rw [degLeaf];omega,by simp [nbr],by simp [special,nbr],by simp [mark,nbr],
        r 0,by simp [ready,R],by simp [nbr]⟩
    · exact ⟨by rw [degC];omega,by simp [nbr,W,R,D,C],by simp [special,nbr,W,R,D,C,main0],
        by simp [mark,nbr,W,R,D,C],r 1,by simp [ready,R],by simp [nbr,W,R,D,C]⟩
    exact ⟨by apply Nat.le_trans (Nat.add_le_add_right (degL _) 2);omega,by simp [nbr],by simp [special,nbr],
      by simp [mark,nbr],w ⟨0,by omega⟩,by simp [ready,W],by simp [nbr]⟩
  obtain ⟨deg,ny,ns,nm,v,hv,miss⟩ := prop
  have inc : (g p e).N u ∩ stage e s ⊆ s.erase v := by
    intro w h
    obtain ⟨a,b⟩ := mem_inter.mp h
    change w ∈ nbr e u at a
    refine mem_erase.mpr ⟨fun eq => miss (eq ▸ a),?_⟩
    rcases mem_stage.mp b with rfl|rfl|⟨_,rfl⟩|c <;> first | contradiction | assumption
  have b := cap_at (f:=f) inc
  have := card_erase_add_one (sub hv)
  exact ⟨by omega,deg⟩
end EarlyColors.Trim.V
end

-- FLate
section
namespace EarlyColors.Trim.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {p : Par} {e : Bool}

variable {s : Finset (V p)} {f : V p → Fin (p.m+1)} {u : V p}
  {b : Bool} {ρ : V p → ℕ}

theorem sbase (p : Par) : ready p ⊆ allB p := by
  intro u h
  rcases mem_insert.mp h with rfl|a
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_union_left _ a)

theorem rsub (sub : ready p ⊆ s) : (r 0 : V p) ∈ s := sub (by simp [ready,R])

theorem nearT (inside : s ⊆ allB p) (j : p.T) (off : t j ∉ s) :
    (g p e).N (t j) ∩ stage e s =
    insert (special p) (if e then insert (mark p) (s.erase (r 0)) else s.erase (r 0)) := by
  have main := main0 p
  have ed : special p ∈ nbr e (t j) := by simp [nbr,main]
  have no : y ∉ nbr e (t j) := by simp [nbr,W,R,D,T]
  have yes : mark p ∈ nbr e (t j) := by simp [mark,nbr]
  have minus : r 0 ∉ nbr e (t j) := by simp [nbr,W,R,D,T]
  have ok (v : V p) (h : v ∈ s) (ne : v ≠ r 0) : v ∈ nbr e (t j) := by
    have vi : v ≠ t j := fun z => off (z ▸ h)
    have m := inside h
    simp only [allB,mem_insert,mem_union] at m
    simp only [nbr,mem_insert,mem_union,mem_erase]
    grind only
  ext v
  change v ∈ nbr e (t j) ∩ _ ↔ _
  rw [mem_inter,mem_stage]
  cases e <;> simp only [mem_insert,mem_erase,Bool.false_eq_true,ite_true,ite_false] <;> grind

def basis (e : Bool) (s : Finset (V p)) := if e then s else s.erase (r 0)

theorem seenT (good : (g p e).Proper f) (color : e = true → f (mark p) = f (r 0))
    (sub : ready p ⊆ s) (inside : s ⊆ allB p) (j : p.T) (off : t j ∉ s) :
    (g p e).seen f (stage e s) (t j) = (basis e s).image f := by
  have eq : f (special p) = f x := (sameZ good _).trans (sameX good).symm
  have xh : x ∈ s.erase (r 0) := mem_erase.mpr ⟨by simp,sub (mem_insert_self _ _)⟩
  have m := mem_image_of_mem f xh
  rw [Graph.seen,nearT inside j off]
  cases e
  · simp [basis,eq,m]
  have h := color rfl
  change (insert (special p) (insert (mark p) (s.erase (r 0)))).image f = s.image f
  rw [image_insert,image_insert,eq,h,← image_insert,insert_erase (rsub sub),insert_eq_of_mem
    (mem_image_of_mem _ (mem_erase.mp xh).2)]

theorem countT (sub : ready p ⊆ s) (inside : s ⊆ allB p) (j : p.T) (off : t j ∉ s) :
    ((g p e).N (t j) ∩ stage e s).card = (basis e s).card+1 := by
  have ns : special p ∉ s := fun h => by simpa [special,allB,W,R,T] using inside h
  have na : mark p ∉ s := fun h => by simpa [mark,allB,W,R,T] using inside h
  rw [nearT inside j off]
  cases e
  · simp [basis,card_insert_of_notMem,ns]
  change (insert (special p) (insert (mark p) (s.erase (r 0)))).card = s.card+1
  rw [card_insert_of_notMem (by simp [mark,special] at *;exact ns),
    card_insert_of_notMem (by simp [na]),card_erase_add_one (rsub sub)]

theorem pick (good : (g p e).Proper f) (color : e = true → f (mark p) = f (r 0))
    (sub : ready p ⊆ s) (inside : s ⊆ allB p) (j : p.T) (off : t j ∉ s)
    (w : (g p e).Win b ρ f (stage e s) u) : u ∈ T p := by
  have bs : basis e s ⊆ s := by cases e <;> simp [basis,erase_subset]
  have size : (g p e).sat f (stage e s) (t j) = (basis e s).card := by
    rw [Graph.sat,seenT good color sub inside j off,card_image_of_injOn]
    exact fun _ a _ b => onB good (inside (bs a)) (inside (bs b))
  have le : s.card ≤ (basis e s).card+1 := by
    cases e
    · exact (card_erase_add_one (rsub sub)).ge
    exact Nat.le_succ _
  have bound := w.sat _ (t_off j off)
  by_contra nt
  rcases guard good sub inside w.out nt with l|⟨l,d⟩
  · omega
  have m := w.margin (t_off j off) (by omega) (c:=1) ((countT sub inside j off).trans_le (by rw [size]))
  rw [degT] at m;omega

theorem special_first {m : ℕ} (good : (g p false).Proper f)
    (run : (g p false).Trace b ρ f (insert x (front p)) m) :
    (g p false).Trace b ρ f (stage false (ready p)) m := by
  have off : special p ∉ insert x (front p) := by simp [special,front,W,R]
  obtain ⟨v,n,w,next,eq⟩ := run.pop off
  have high : (front p).card ≤ (g p false).sat f (insert x (front p)) (special p) := by
    apply low_at _ ((g p false).clique_inj good (is_front p))
    intro v hv
    refine mem_inter.mpr ⟨?_,mem_insert_of_mem hv⟩
    change v ∈ nbr false (special p)
    rcases mem_insert.mp hv with rfl|h
    · simp [nbr]
    rcases mem_union.mp h with h|h
    · simp [nbr,h]
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp [nbr,skip_eq]
  have sel : v = special p := by
    by_contra ne
    have lt := high.trans (w.sat _ off)
    have size : (front p).card = (ready p).card := by
      unfold front ready
      rw [card_insert_of_notMem (by simp [W,R]),card_insert_of_notMem (by simp [W,R])]
    have out : v ∉ stage false (ready p) := by
      have := w.out
      simp only [mem_stage,ready,front,mem_insert] at this ⊢
      grind only
    have inc : insert x (front p) ⊆ stage false (ready p) := by
      intro a ha; simp only [mem_stage,ready,front,mem_insert] at ha ⊢;grind only
    have low : (ready p).card ≤ (g p false).sat f (stage false (ready p)) v :=
      size.ge.trans (lt.trans (card_le_card (image_subset_image
        (inter_subset_inter (Subset.refl _) inc))))
    by_cases nt : v ∈ T p
    · obtain ⟨j,_,rfl⟩ := mem_image.mp nt
      have nf : t j ∉ ready p := fun h => out (left_in h)
      have := card_erase_add_one (rsub (s:=ready p) Subset.rfl)
      unfold Graph.sat at low
      rw [seenT good (by simp) Subset.rfl (sbase p) j nf] at low
      have h := low.trans card_image_le
      simp [basis] at h;omega
    have := guard good Subset.rfl (sbase p) out nt
    omega
  subst v
  have pc : (g p false).price f (insert x (front p)) (special p) = 0 :=
    price_used (by rw [show f (special p) = f x from (sameZ good _).trans (sameX good).symm];simp)
  rw [pc,zero_add] at eq
  have s : stage false (ready p) = insert (special p) (insert x (front p)) := by
    ext; simp [mem_stage,ready,front];grind only
  rw [s,eq];exact next
end EarlyColors.Trim.V
end

-- FPairStart
section
namespace EarlyColors.Trim.V
open Finset Graph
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
  cases v <;> simp [nbr,A,T,C,L] at adj <;> try contradiction
  case l i => exact (degL i).trans_lt (by split_ifs <;> omega)
  all_goals simp only [degLeaf,degA,degT,degC] ; split_ifs <;> omega

theorem smax (u : V p) (h : u ∈ S p) :
    (g p e).deg u = p.m+3*p.h-1 := by
  cases u <;> simp [S,W,R] at h <;> simp [degR,degW]

theorem top (u : V p) (h : u ∈ S p) (v) (out : v ∉ S p) (ne : v ≠ x) :
    (g p e).deg v < (g p e).deg u := by
  have := p.room
  have := p.high
  rw [smax _ h]
  cases v <;> simp [S,W,R] at out <;> try contradiction
  case z i => exact (degZ i).trans_lt (by omega)
  case l i => exact (degL i).trans_lt (by omega)
  all_goals simp only [degY,degO,degLeaf,degA,degD,degT,degC] ; (try split_ifs) <;> omega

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


end EarlyColors.Trim.V
end

-- FPrice
section
namespace EarlyColors.Trim.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {p : Par} {e : Bool}

variable {f : V p → Fin (p.m+1)} {b : Bool} {ρ : V p → ℕ} {m : ℕ}

theorem distinctColors (hf : (g p e).Proper f) {s : Finset (V p)} (full : allB p ⊆ s) :
    p.m+1 ≤ (s.image f).card := by
  have n := card_le_card (image_subset_image (f:=f) full)
  rwa [card_image_of_injOn (onB hf),all_card] at n

theorem maximal {m : ℕ} (hf : (g p false).Proper f) (s : Finset (V p)) (sub : ready p ⊆ s)
    (inside : s ⊆ allB p) (tr : (g p false).Trace b ρ f (stage false s) m) :
    p.m+1 ≤ m + ((stage false s).image f).card := by
  by_cases full : T p ⊆ s
  · have h : allB p ⊆ s := by
      intro v hv
      rcases mem_insert.mp hv with rfl|a
      · exact sub (mem_insert_self _ _)
      rcases mem_union.mp a with c|c
      · exact sub (mem_insert_of_mem c)
      exact full c
    exact (distinctColors hf (h.trans left_in)).trans (Nat.le_add_left _ _)
  obtain ⟨u,hu,off⟩ := not_subset.mp full
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨v,n,w,next,eq⟩ := tr.pop (t_off i off)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (pick hf (by simp) sub inside i off w)
  have no : t j ∉ s := fun h => w.out (left_in h)
  have free : f (r 0) ∉ (g p false).seen f (stage false s) (t j) := by
    rw [seenT hf (by simp) sub inside j no]
    intro bad
    obtain ⟨u,hu,e⟩ := mem_image.mp bad
    obtain ⟨ne,h⟩ := mem_erase.mp hu
    exact ne (onB hf (inside h) (inside (rsub sub)) e)
  have a := (show ((stage false s).image f \ (g p false).seen f (stage false s) (t j)).Nonempty from
    ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem _ (left_in (rsub sub)),free⟩⟩)
  have same : stage false (insert (t j) s) = insert (t j) (stage false s) := by
    ext; simp only [mem_stage,mem_insert];grind only
  have inc : insert (t j) s ⊆ allB p :=
    insert_subset (by simp [allB,T]) inside
  rw [←same] at next
  have ih := maximal hf (insert (t j) s) (sub.trans (subset_insert _ _)) inc next
  rw [same,image_insert] at ih
  by_cases h : f (t j) ∈ (stage false s).image f
  · rw [insert_eq_of_mem h] at ih
    simp [price,h] at eq
    omega
  rw [card_insert_of_notMem h] at ih
  simp [price,h,a] at eq
  omega
termination_by (allB p).card - s.card
decreasing_by have := card_insert_of_notMem no; have := card_le_card inc; omega

theorem high (hf : (g p false).Proper f) (run : (g p false).Trace b ρ f ∅ m) :
    m+2 = p.m+1 := by
  have F := frame p
  obtain ⟨t,r,eq⟩ := F.block hf (x_blocked hf) run
  have a := maximal hf _ Subset.rfl (sbase p) (special_first hf r)
  have h : (stage false (ready p)).image f = (insert x (front p)).image f := by
    have e : f (special p) = f x := (sameZ hf _).trans (sameX hf).symm
    ext i
    simp [stage,ready,front,e];grind only
  have z : ((insert x (front p)).image f).card = (front p).card+1 := by
    rw [image_insert,card_insert_of_notMem (x_blocked hf),card_image_of_injOn ((g p false).clique_inj hf F.cl)]
  rw [h,z] at a
  have c := r.bound
  rw [z] at c
  omega


end EarlyColors.Trim.V
end

namespace EarlyColors.Trim
open Finset Graph Compact
set_option autoImplicit false

theorem attained (p : Par) : Attained (p.m+1) (2*(p.m+1)+(4*p.h+14)) := by
  have := p.high
  let j : p.T := ⟨0,by omega⟩
  refine ⟨V p,inferInstance,inferInstance,V.g p false,V.order p,V.connected p,?_,
    ⟨V.paint j,V.proper j,(V.g p false).replay _ _⟩,?_⟩
  · intro c f hf
    rw [← V.base_card p]
    exact (V.g p false).clique_bound hf (V.is_base p)
  intro f hf r walk
  obtain ⟨ρ,rt,_⟩ := static_iff.mp walk
  exact V.high hf rt.trace

theorem improve (k : ℕ) (hk : 338 ≤ k) :
    ∃ n, Attained k n ∧ n ≤ 2*k + Nat.sqrt (8*k/3) + 20 := by
  obtain ⟨p,eq,_,_,_,up⟩ := Flex.parameters k hk
  let a : Par := ⟨p.m,p.h,p.high,p.room,p.cap⟩
  have ex : Attained (p.m+1) (2*(p.m+1)+(4*p.h+14)) := attained a
  rw [eq] at ex
  exact ⟨_,ex,by omega⟩
end EarlyColors.Trim

namespace EarlyColors.Review
open Paper Compact Real
set_option autoImplicit false

/-- Теорема A с целой частью. -/
theorem bound_A (k : ℕ) (hk : 432 ≤ k) :
    √(k:ℝ) - 33*√(√(k:ℝ)) ≤ (m k:ℝ) - 2*k ∧
    m k ≤ 2*k + Nat.sqrt (3*k) + 15 := by
  refine ⟨(chain k hk).1,?_⟩
  by_cases h : k ≤ 2704
  · have ex := upper k (by omega)
    have ub : m k ≤ _ := (least_spec (P:=Attained k) ⟨_,ex⟩).2 _ ex
    have := small_range k hk h
    omega
  obtain ⟨n,ex,size⟩ := Trim.improve k (by omega)
  have ub : m k ≤ n := (least_spec (P:=Attained k) ⟨_,ex⟩).2 _ ex
  have := large_range k (by omega)
  omega

#print axioms Trim.improve
#print axioms bound_A
end EarlyColors.Review

namespace EarlyColors.Review
open Paper Compact
set_option autoImplicit false

/-- Односторонняя оценка m(k) из модифицированного G. -/
theorem upper20 (k : ℕ) (hk : 338 ≤ k) :
    m k ≤ 2*k + Nat.sqrt (8*k/3) + 20 := by
  obtain ⟨n,ex,size⟩ := Trim.improve k hk
  exact ((least_spec (P := Attained k) ⟨n,ex⟩).2 n ex).trans size

#print axioms upper20
end EarlyColors.Review

namespace EarlyColors.Review
open Paper Compact Real
set_option autoImplicit false

/-- Разность минимумов при полном наборе представителей и без этого условия. -/
theorem gap26 (k : ℕ) (hk : 338 ≤ k) :
    (2-Flex.coeff)*√(k:ℝ)-26 ≤ (mR k:ℝ)-m k := by
  have up : (m k:ℝ) ≤ 2*k+(Nat.sqrt (8*k/3):ℝ)+20 := by
    exact_mod_cast upper20 k hk
  have le := Real.sqrt_le_sqrt (by linarith : (k:ℝ) ≤ (k:ℝ)+1)
  linarith [(full_bounds k (by omega)).1, Flex.rootFloor k]

#print axioms gap26
end EarlyColors.Review
