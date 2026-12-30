module
public import Six.SquareKernel

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

open Module

theorem rank_on {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (P : Submodule k V) [Module.Finite k P]
    (f : V →ₗ[k] W) :
    finrank k (P.map f) + finrank k (P ⊓ LinearMap.ker f : Submodule k V) = finrank k P := by
  have h := (f.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective P.subtype P.subtype_injective _).finrank_eq,
    Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

namespace Bin
open MvPolynomial

def halfP (n : ℕ) : ℕ := if n%2=0 then partitionNo (n/2) else 0

theorem ker_layer (m : ℕ) : W Z2 m ⊓ LinearMap.ker D =
    if m%2 = 0 then (W Z2 (m/2)).map sq else ⊥ := by
  apply le_antisymm
  · rintro p ⟨hw,hp⟩
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    obtain ⟨z,hz⟩ := even_exp (LinearMap.mem_ker.mp hp) hd
    have he : mass d = m := hw (Finsupp.mem_support_iff.mp hd)
    rw [hz,map_add] at he
    rw [ite_eq_left (by omega : m%2=0)]
    exact ⟨monomial z (p.coeff d), by rw [show m/2 = mass z by omega]; exact w_mon _ _,
      by rw [sq_mono,hz]⟩
  split
  · rename_i hm
    rintro p ⟨a,ha,rfl⟩
    refine ⟨?_, D_square _⟩
    change a*a ∈ W Z2 m
    rw [show m = m/2+m/2 by omega]
    exact w_mul ha ha
  exact bot_le

theorem rank_ker_layer (m : ℕ) :
    finrank Z2 (W Z2 m ⊓ LinearMap.ker D : Submodule Z2 A) = halfP m := by
  rw [ker_layer,halfP]
  by_cases he : m%2=0
  · rw [ite_eq_left he,ite_eq_left he,← (Submodule.equivMapOfInjective sq sq_inj _).finrank_eq,rank_W]
  rw [ite_eq_right he,ite_eq_right he,finrank_bot]

theorem rank_deriv (m : ℕ) : finrank Z2 (derivPart m) + halfP m = partitionNo m := by
  rw [derivPart,← rank_ker_layer,rank_on,rank_W]

def resPart (w : ℕ) := (W Z2 w).map DA.mkQ
instance (w : ℕ) : Module.Finite Z2 (resPart w) := Module.Finite.map _ _

theorem res_ker (m : ℕ) : W Z2 (m+1) ⊓ LinearMap.ker DA.mkQ = derivPart m := by
  rw [Submodule.ker_mkQ]
  apply le_antisymm
  · rintro v ⟨h,g⟩
    exact (mem_derivPart h).mpr g
  rintro v ⟨x,h,rfl⟩
  exact ⟨D_weight h,⟨_,rfl⟩⟩

theorem rank_res (m : ℕ) :
    finrank Z2 (resPart (m+1)) + partitionNo m = partitionNo (m+1) + halfP m := by
  have e := rank_on (W Z2 (m+1)) DA.mkQ
  rw [res_ker,rank_W] at e
  rw [resPart,← rank_deriv m,← add_assoc,e]

theorem defect_le_res (m : ℕ) : defect m ≤ resPart m :=
  Submodule.map_mono inf_le_right

instance (m : ℕ) : Module.Finite Z2 (defect m) :=
  Module.Finite.of_injective (Submodule.inclusion (defect_le_res m))
    (Submodule.inclusion_injective _)

end Bin
end Six
