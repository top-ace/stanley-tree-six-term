module
public import Six.Review.Theorems
public import Six.UniversalIndex

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

open Module

theorem public_change (k : Type) [CommRing k] (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((@HasQuotient.Quotient (↥(kernel k n)) _ (Submodule.hasQuotient (R:=k))
      ((rows k n).comap (kernel k n).subtype)) ≃ₗ[k]
      (Fin (signedD n).toNat → (k ⧸ Ideal.span ({(2:k)} : Set k)))) := by
  rw [signed_eq n hn,Int.toNat_natCast]
  let e := (vec k).ofSubmodules _ _ (kernel_eq k n)
  have m : (Change.inside k n).map e.toLinearMap =
      (rows k n).comap (kernel k n).subtype := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    change x.val ∈ Jord k n ↔ vec k x.val ∈ rows k n
    rw [← rows_eq,mem_vec]
  exact ⟨(Submodule.Quotient.equiv (R:=k) _ _ e m).symm.trans (Change.universal hn k)⟩

end Six.Review
