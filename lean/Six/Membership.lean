module
public import Six.Detection

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin

theorem trace_ideal_ker {x : A} (hx : x ∈ I) : trace (σ x) = 0 ↔ x ∈ DA := by
  refine ⟨fun h => ?_,trace_intersection hx⟩
  have hv : π Z2 (raw Z2 x) ∈ J Z2 := (Submodule.Quotient.mk_eq_zero _).mp h
  have he := LinearMap.mem_ker.mp (J_obs hv)
  rw [obs_π,rho_raw,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  exact he

/-- J inside K, with the order retained in both terms. -/
def inK (n : ℕ) := (Jord ℤ n).comap (Kord ℤ n).subtype
abbrev LatticeQuot (n : ℕ) := (Kord ℤ n) ⧸ inK n

def integralMap (m : ℕ) : Kord ℤ (m+1) →ₗ[ℤ] defect m :=
  (((obs.restrictScalars ℤ).comp (reduce Z2)).comp (Kord ℤ (m+1)).subtype).codRestrict
    ((defect m).restrictScalars ℤ) (fun v => (defect_image m _).mpr ⟨v,v.property,rfl⟩)

theorem integralMap_val (m : ℕ) (v : Kord ℤ (m+1)) :
    (integralMap m v).val = obs (reduce Z2 v.val) := rfl

theorem integralMap_surj (m : ℕ) : Function.Surjective (integralMap m) := by
  rintro ⟨x,hx⟩
  obtain ⟨v,hv,rfl⟩ := (defect_image m x).mp hx
  exact ⟨⟨v,hv⟩,rfl⟩

theorem integralMap_ker (m : ℕ) : inK (m+1) = LinearMap.ker (integralMap m) := by
  ext v
  change v.val ∈ Jord ℤ (m+1) ↔ integralMap m v = 0
  rw [integral_test_order v.property.1, and_iff_right (show U ℤ v.val = 0 from v.property.2),
    ← integralMap_val]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Integral classes, as an abelian group, identify with the actual
weight-m image of the Hankel ideal in the vector-space quotient. -/
def defectEquiv (m : ℕ) : LatticeQuot (m+1) ≃ₗ[ℤ] defect m :=
  (Submodule.quotEquivOfEq _ _ (integralMap_ker m)).trans
    (LinearMap.quotKerEquivOfSurjective _ (integralMap_surj m))

/-- The arbitrary rooting need only be valid on the support. -/
def reading (v : Forest ℤ) (f : Tree → RTree) : A :=
  ∑ x ∈ v.support, (v x : Z2) • value bud (f x)

def validRoots (v : Forest ℤ) (f : Tree → RTree) : Prop :=
  ∀ x ∈ v.support, forgetT (f x) = x

theorem reading_obs {v : Forest ℤ} {f : Tree → RTree} (hf : validRoots v f) :
    DA.mkQ (reading v f) = obs (reduce Z2 v) := by
  have h : v = ∑ x ∈ v.support, v x • basisT ℤ x := by
    simpa [Finsupp.sum,basisT,Finsupp.smul_single] using (Finsupp.sum_single v).symm
  unfold reading
  conv_rhs => rw [h]
  rw [map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_smul,map_smul,reduce_basis,map_zsmul, Int.cast_smul_eq_zsmul,← obs_root,hf x hx]

theorem reading_independent {v : Forest ℤ} {f g : Tree → RTree}
    (hf : validRoots v f) (hg : validRoots v g) : reading v f - reading v g ∈ DA := by
  rw [← Submodule.Quotient.eq,← Submodule.mkQ_apply,← Submodule.mkQ_apply,
    reading_obs hf,reading_obs hg]

theorem order_in_support {k : Type} [CommRing k] {v : Forest k} {n : ℕ}
    (hv : v ∈ grade k n) {x : Tree} (hx : x ∈ v.support) : x.order = n := by
  obtain ⟨w,rfl⟩ := hv
  by_contra hn
  apply Finsupp.mem_support_iff.mp hx
  exact Finsupp.mapDomain_of_notMem_range (f := Subtype.val) w x (by rintro ⟨a,rfl⟩; exact hn a.property)

theorem reading_weight {m : ℕ} {v : Forest ℤ} (hv : v ∈ grade ℤ (m+1))
    {f : Tree → RTree} (hf : validRoots v f) : reading v f ∈ W Z2 m := by
  apply Submodule.sum_mem
  intro x hx
  apply Submodule.smul_mem
  have e := order_in_support hv hx
  rw [← hf x hx,order_forgetT,order_eq] at e
  have h := rho_weight_tree (f x)
  rw [rho_rt,Nat.add_right_cancel e] at h
  exact h

/-- Corollary 4.3, with n written m+2 so that the derivative starts
in exactly degree m. -/
theorem membership {m : ℕ} {v : Forest ℤ} (hv : v ∈ grade ℤ (m+2))
    {f : Tree → RTree} (hf : validRoots v f) :
    v ∈ Jord ℤ (m+2) ↔ U ℤ v = 0 ∧ ∃ a ∈ W Z2 m, D a = reading v f := by
  rw [integral_test_order hv,← reading_obs hf,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    ← mem_derivPart (reading_weight hv hf)]
  rfl

end Bin
end Six
