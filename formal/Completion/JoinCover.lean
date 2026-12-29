module
public import Completion.JoinRotate

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}
variable {A : Finset (Fin k)} {W L B : Fin k → V}
open CoreClique
open scoped Classical
variable {C : Finset (Fin k)} {P Q : Fin k → V} {l b c : Fin k}
  {U : Finset V} {R : V → V}

def Defect (G : Graph V) (f : V → Fin k) (R : V → V) (C : Finset (Fin k))
    (Q : Fin k → V) (x y w : V) (b : Fin k) :=
  PairAt f x y b ∧ (¬ Touch G f (R w) b ∨ (b ∈ C ∧ Q b ∉ G.N (R w)))

def CanFree (G : Graph V) (f : V → Fin k) (w : V) (t : Fin k) :=
  ∀ A : Finset (Fin k), A.card ≤ 5 → t ∉ A → f w ∉ A →
    ∃ Z : Finset (Fin k), Z.card ≤ 5 ∧ Disjoint A Z ∧ Escape G f w Z ∧
      ∀ i ∈ Z, i ≠ f w → (cls f i).card = 2

theorem CanFree.adj (p : CanFree G f w t) (h : CanFree G f v j)
    (chi : ∀ c, ∀ p : V → Fin c, G.Proper p → k ≤ c)
    (ne : f v ≠ f w) (sz : (cls f (f v)).card = 3)
    (jp : (cls f j).card = 2) (ws : (cls f (f w)).card = 3) (nt : t ≠ j) : v ∈ G.N w := by
  have a : f w ≠ j := fun e => by rw [e,jp] at ws; contradiction
  obtain ⟨Z,l,m,c,s⟩ := p {j} (by simp) (by simp [nt]) (by simp [a])
  have jn : j ∉ Z := disjoint_left.mp m (mem_singleton_self _)
  have vn : f v ∉ Z := fun u => by have := s _ u ne;omega
  obtain ⟨W,_,d,g,_⟩ := h Z l jn vn
  exact c.conflict chi g d

omit [Fintype V] in
theorem match_cover {I : Type} [DecidableEq I] [Nonempty I] (B : Finset V) (bad : V → I → Prop)
    (force : ∀ w ∈ B, ∀ v ∈ B, w ≠ v → ∀ i j, bad w i → bad v j → i ≠ j → v ∈ G.N w) :
    ∃ (M : Finset V) (K : Finset I), M ⊆ B ∧ K.card ≤ M.card ∧ G.Clique M ∧
      ∀ w ∈ B \ M, ∀ i, bad w i → i ∈ K := by
  classical
  let shapes := B.powerset.filter (fun (M : Finset V) => ∃ p : V → I, Set.InjOn p M ∧ ∀ w ∈ M, bad w (p w))
  have pop : shapes.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => Classical.choice inferInstance,
      ?_,by simp⟩⟩
    intro w m;exact (notMem_empty _ m).elim
  obtain ⟨M,m,max⟩ := exists_max_image shapes card pop
  obtain ⟨sub,p,inj,h⟩ := mem_filter.mp m
  have mb := mem_powerset.mp sub
  refine ⟨M,M.image p,mb,card_image_le,?_,?_⟩
  · intro w hw v hv n
    exact force w (mb hw) v (mb hv) n _ _ (h w hw) (h v hv)
      (fun e => n (inj hw hv e))
  intro w mw i b
  obtain ⟨u,o⟩ := mem_sdiff.mp mw
  by_contra off
  have better : insert w M ∈ shapes := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset u mb),fun z => if z = w then i else p z,?_,?_⟩
    · intro v hv r hr
      have av := mem_insert.mp hv
      have ar := mem_insert.mp hr
      have nv : v ∈ M → p v ≠ i := fun t e => off (mem_image.mpr ⟨v,t,e⟩)
      have nr : r ∈ M → p r ≠ i := fun t e => off (mem_image.mpr ⟨r,t,e⟩)
      have ur : v ∈ M → r ∈ M → p v = p r → v = r := fun a b => inj a b
      dsimp only
      grind
    intro v hv
    by_cases e : v = w
    · simpa [e] using b
    simpa [e] using h _ ((mem_insert.mp hv).resolve_left e)
  have := max _ better
  rw [card_insert_of_notMem o] at this
  omega

theorem Family.cover (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
    (enough : Rich T J (d+a) a) (chi : ∀ c, ∀ p : V → Fin c, G.Proper p → k ≤ c)
    (sub : U ⊆ T) (move : ∀ w ∈ U, ∀ t, Defect G f R C Q x y w t → CanFree G f w t) :
    ∃ (M : Finset V) (K : Finset (Fin k)), M ⊆ U ∧ K.card ≤ M.card ∧
      M.card ≤ radius G f x y T ∧
      ∀ w ∈ U \ M, ∀ i, Defect G f R C Q x y w i → i ∈ K := by
  have : Nonempty (Fin k) := ⟨f x⟩
  have force (w) (m : w ∈ U) (v) (n : v ∈ U) (ne : w ≠ v)
      (i j) (r : Defect G f R C Q x y w i) (s : Defect G f R C Q x y v j) (b : i ≠ j) :=
    (move w m i r).adj (move v n j s) chi
      (fun h => ne (F.injective (sub m) (sub n) h.symm)) (F.size (sub n)) s.1.2 (F.size (sub m)) b
  obtain ⟨M,K,u,z,cl,ok⟩ := match_cover U _ force
  refine ⟨M,K,u,z,?_,ok⟩
  have lb (w) (m : w ∈ M) : M.card ≤ (G.N w ∩ M).card + 1 := by
    have p : M.erase w ⊆ G.N w ∩ M := by
      intro v h
      obtain ⟨ne,hv⟩ := mem_erase.mp h
      exact mem_inter.mpr ⟨cl w m v hv ne.symm,hv⟩
    have := card_le_card p
    rw [card_erase_of_mem m] at this
    omega
  have s := sum_le_sum lb
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_const,smul_eq_mul,mul_one] at s
  have b := F.sparse D enough (u.trans sub)
  have lt : pairErrors G f x y T + tripleErrors G f T <
      radius G f x y T * radius G f x y T := Nat.lt_succ_sqrt _
  by_contra! h
  nlinarith [Nat.zero_le (pairErrors G f x y T)]
end EarlyColors.Graph.Growth
