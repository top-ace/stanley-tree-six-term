module
public import Six.Image
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

open Module
open Image
variable {k : Type} [CommRing k] {n : ℕ}

def cutImage (k : Type) [CommRing k] (n : ℕ) := (grade k n).map (U k)
def inWeight (k : Type) [CommRing k] (n : ℕ) := (cutImage k n).comap (W k n).subtype

theorem image_le : cutImage k n ≤ W k n := by
  rintro _ ⟨v,hv,rfl⟩
  exact w_U hv

theorem image_ker (hn : n ≠ 0) :
    inWeight k n = LinearMap.ker ((constraints k n).domRestrict (W k n)) := by
  ext p
  exact (image_iff hn p.property).symm

/-- The integral image has free cokernel, with the same presentation
over every commutative ring. -/
def imageQuot (k : Type) [CommRing k] (n : ℕ) (hn : n ≠ 0) :
    ((W k n) ⧸ inWeight k n) ≃ₗ[k] (Fin (n-1) → k) :=
  (Submodule.quotEquivOfEq _ _ (image_ker hn)).trans
    (LinearMap.quotKerEquivOfSurjective _ (constraints_surj _ _))

theorem image_saturated {p : Mark ℤ} (hp : p ∈ W ℤ n) (hn : n ≠ 0)
    {c : ℤ} (hc : c ≠ 0) (h : c • p ∈ cutImage ℤ n) : p ∈ cutImage ℤ n := by
  have e := (image_iff hn ((W ℤ n).smul_mem c hp)).mpr h
  rw [map_smul] at e
  apply (image_iff hn hp).mp
  exact (smul_eq_zero.mp e).resolve_left hc

def treeCount (n : ℕ) : ℕ := Nat.card (Types n)

instance grade_finite (k : Type) [CommRing k] (n : ℕ) : Module.Finite k (grade k n) := by
  unfold grade
  exact Module.Finite.range _

instance Kord_finite (k : Type) [CommRing k] [IsNoetherianRing k] (n : ℕ) :
    Module.Finite k (Kord k n) := by
  have := isNoetherian_of_isNoetherianRing_of_finite k (grade k n)
  exact Module.Finite.of_injective (Submodule.inclusion (show Kord k n ≤ grade k n from inf_le_left))
    (Submodule.inclusion_injective _)

theorem rank_grade (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) :
    finrank k (grade k n) = treeCount n := by
  rw [grade,LinearMap.finrank_range_of_inj (inc_inj k n)]
  exact finrank_eq_nat_card_basis Finsupp.basisSingleOne

theorem cut_rank (k : Type) [CommRing k] [IsDomain k] (n : ℕ) (hn : n ≠ 0) :
    finrank k (cutImage k n) + (n-1) = partitionNo n := by
  have e := (inWeight k n).finrank_quotient_add_finrank
  rw [(imageQuot k n hn).finrank_eq,finrank_pi,Fintype.card_fin,rank_W,
    inWeight,(Submodule.comapSubtypeEquivOfLe image_le).finrank_eq] at e
  rw [add_comm]; exact e

theorem rank_Kord (k : Type) [CommRing k] [IsDomain k] (n : ℕ) :
    finrank k (cutImage k n) + finrank k (Kord k n) = treeCount n := by
  have h := LinearMap.finrank_range_add_finrank_ker (K := k) (V := grade k n) (V₂ := Mark k)
    ((U k).domRestrict (grade k n))
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective (grade k n).subtype (grade k n).subtype_injective _).finrank_eq,
    Submodule.map_comap_eq, Submodule.range_subtype,rank_grade] at h
  exact h

theorem rank_K_int (n : ℕ) (hn : 1 ≤ n) :
    finrank ℤ (Kord ℤ n) + partitionNo n = treeCount n + (n-1) := by
  have h := cut_rank ℤ n (by omega)
  have e := rank_Kord ℤ n
  omega

end Six
