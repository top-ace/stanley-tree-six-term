module
public import Six.Pair
public import Six.RerootKernel
public import Six.Chromatic

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

variable {k : Type} [CommRing k]

theorem G_zero_mem {x : Root k} (hx : G k x = 0) : π k x ∈ both k := by
  apply ctx_π
  rw [← q_zero,← Pair.read_G,hx,map_zero]

theorem ker_le_both : LinearMap.ker (U k) ≤ both k := by
  intro v hv
  obtain ⟨a,rfl,ha⟩ := lift_cut_zero (LinearMap.mem_ker.mp hv)
  exact G_zero_mem ha

/-- Presentation over any commutative ring, allowing mixtures of orders. -/
theorem presentation (k : Type) [CommRing k] :
    LinearMap.ker (U k) = J k ⊔ L k :=
  le_antisymm ker_le_both both_ker

theorem twice_ker {x : Forest k} (hx : U k x = 0) : x+x ∈ J k :=
  twice_both (ker_le_both (LinearMap.mem_ker.mpr hx))

theorem presentation_unit (h2 : IsUnit (2 : k)) :
    LinearMap.ker (U k) = J k := by
  refine le_antisymm (fun x hx => ?_) J_ker
  have ht : (2 : k) • x ∈ J k := by rw [two_smul]; exact twice_ker hx
  obtain ⟨a,ha⟩ := h2
  rw [← ha] at ht
  simpa only [← mul_smul,Units.inv_mul,one_smul] using (J k).smul_mem (a⁻¹ : kˣ).val ht

theorem presentation_field {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    LinearMap.ker (U K) = J K := presentation_unit (isUnit_iff_ne_zero.mpr h2)

theorem chrom_presentation : LinearMap.ker chrom = J ℚ :=
  chrom_ker.trans (presentation_field (by norm_num))

end Six
