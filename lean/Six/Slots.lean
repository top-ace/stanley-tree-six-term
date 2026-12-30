module
public import Six.DifferentialRank

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin
open Module

/-! Cokernel basis after passing to the semigroup. In positive second
degree retain precisely the odd first exponents. -/
abbrev Slot (m : ℕ) := Option (Σ i : Fin (m/2), Fin (i.val+1))

def loc (m : ℕ) : Slot m → Triple
  | none => (m+1,0,0)
  | some ⟨i,j⟩ => (2*j.val+1,i.val+1-j.val,m+1-(2*i.val+3))

theorem loc_inj (m : ℕ) : Function.Injective (loc m) := by
  rintro (_|⟨i,j⟩) (_|⟨i',j'⟩) e
  · rfl
  · simp [loc] at e; omega
  · simp [loc] at e; omega
  simp only [loc,Prod.mk.injEq] at e
  have h : i = i' := Fin.ext (by omega)
  subst i'
  have h' : j = j' := Fin.ext (by omega)
  rw [h']

theorem slot_card (m : ℕ) : Fintype.card (Slot m) = 1 + (m/2+1).choose 2 := by
  rw [Fintype.card_option,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1),Nat.add_comm _ 1,Nat.choose_two_right,
    ← Finset.sum_range_id,Finset.sum_range_succ' (fun i => i)]
  simp

def survivor (m : ℕ) (i : Slot m) : Table :=
  AddMonoidAlgebra.basis Triple Z2 (loc m i)
def survivorSpan (m : ℕ) := Submodule.span Z2 (Set.range (survivor m))

theorem survivor_rank (m : ℕ) :
    finrank Z2 (survivorSpan m) = 1 + (m/2+1).choose 2 :=
  (finrank_span_eq_card ((AddMonoidAlgebra.basis Triple Z2).linearIndependent.comp
    (loc m) (loc_inj m))).trans (slot_card m)

theorem survivor_none (m : ℕ) : survivor m none = t (m+1) 0 0 :=
  AddMonoidAlgebra.basis_apply _ _

theorem survivor_some (m : ℕ) (i : Fin (m/2)) (j : Fin (i.val+1)) :
    survivor m (some ⟨i,j⟩) = t (2*j.val+1) (i.val+1-j.val) (m+1-(2*i.val+3)) :=
  AddMonoidAlgebra.basis_apply _ _

theorem odd_survives {m a b c : ℕ} (ha : a%2=1) (hb : b ≠ 0)
    (hw : a+2*b+c=m+1) : t a b c ∈ survivorSpan m := by
  let i : Fin (m/2) := ⟨a/2+b-1,by omega⟩
  let j : Fin (i.val+1) := ⟨a/2,by simp [i];omega⟩
  refine Submodule.subset_span ⟨some ⟨i,j⟩,?_⟩
  rw [survivor_some]
  dsimp only [j,i]
  congr 1 <;> omega

def reducedT : Table →ₗ[Z2] Table :=
  LinearMap.id - sem.toLinearMap.comp (D.comp correction)
def residual : A →ₗ[Z2] Table := reducedT.comp sem.toLinearMap

theorem residual_apply (x : A) :
    residual x = sem x - sem (D (correction (sem x))) := rfl

@[simp] theorem residual_D (x : A) : residual (D x) = 0 :=
  sub_eq_zero.mpr (sem_correction x)

def quotientResidual : Res →ₗ[Z2] Table :=
  DA.liftQ residual (by rintro _ ⟨x,rfl⟩; exact residual_D x)

theorem quotientResidual_mk (x : A) : quotientResidual (DA.mkQ x) = residual x := rfl

theorem reducedT_formula (a b c : ℕ) :
    reducedT (t a b c) = t a b c - sem (D (prior a b c)) := by
  change _ - sem (D (correction (t a b c))) = _
  rw [correction_t,LinearMap.id_apply]

theorem reducedT_odd {a b c : ℕ} (ha : a%2=1) : reducedT (t a b c) = t a b c := by
  rw [reducedT_formula,prior,ite_eq_right (by omega : ¬(a%2=0 ∧ b ≠ 0))]
  simp

theorem reducedT_pure (a : ℕ) : reducedT (t a 0 0) = t a 0 0 := by
  simp [reducedT_formula,prior]

theorem reducedT_even {a b c : ℕ} (ha : a%2=0) :
    reducedT (t a (b+1) c) = if b%2=1 then t (a+1) b (c+1) else 0 := by
  rw [reducedT_formula,prior,ite_eq_left (by omega : a%2=0 ∧ b+1 ≠ 0)]
  split
  · have : b=0 := by omega
    subst b
    rw [sem_D_liftT _ _ _ (by unfold valid;omega),diffT]
    simp [ha, Nat.sub_add_cancel (by omega : 1 ≤ c)]
  rw [Nat.add_sub_cancel,sem_D_liftT _ _ _ (by unfold valid;omega),diffT,
    ite_eq_left (by omega : (a+1)%2=1),Nat.add_sub_cancel]
  split
  · rw [← sub_sub,sub_self,zero_sub]; exact neg_eq_of_add_eq_zero_right (add_same _)
  rw [add_zero,sub_self]

theorem reducedT_mem {m a b c : ℕ} (hv : valid b c) (hw : a+2*b+c=m+1) :
    reducedT (t a b c) ∈ survivorSpan m := by
  cases b with
  | zero =>
    rw [hv rfl,show a=m+1 by unfold valid at hv;omega,reducedT_pure]
    exact Submodule.subset_span ⟨none,survivor_none m⟩
  | succ b =>
    by_cases ha : a%2=1
    · rw [reducedT_odd ha]; exact odd_survives ha (Nat.succ_ne_zero _) hw
    rw [reducedT_even (by omega : a%2=0)]
    split
    · exact odd_survives (by omega) (by omega) (by omega)
    exact Submodule.zero_mem _

end Bin
end Six
