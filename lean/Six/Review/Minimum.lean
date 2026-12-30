module
public import Six.Review.WordReview

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

open Six.Bin Six.Change Module

/-- Even allowing arbitrary extra vectors and requiring only containment
cannot reduce the number of vectors needed to cover the integral kernel. -/
theorem public_minrows (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (x : Fin r → Vec ℤ)
    (h : kernel ℤ n ≤ rows ℤ n ⊔ Submodule.span ℤ (Set.range x)) :
    (signedD n).toNat ≤ r := by
  let F : Vec ℤ →ₗ[ℤ] (Index n → Z2) := (bits hn).comp (vec ℤ).symm.toLinearMap
  have ev (v : Forest ℤ) : F (vec ℤ v) = bits hn v := by
    change bits hn ((vec ℤ).symm (vec ℤ v)) = _
    rw [LinearEquiv.symm_apply_apply]
  let V := Submodule.span Z2 (Set.range (F ∘ x))
  have e : V = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨v,hv,rfl⟩ := Spine.codes_surjective hn a
    rw [← ev]
    obtain ⟨j,hj,t,ht,htot⟩ := Submodule.mem_sup.mp
      (h (show vec ℤ v ∈ kernel ℤ n by rw [← kernel_eq,mem_vec];exact hv))
    have hz : F j = 0 := by
      obtain ⟨y,rfl⟩ := (vec ℤ).surjective j
      rw [← rows_eq,mem_vec] at hj
      rw [ev]; exact (kernel_bits hn ⟨y,Jord_le hj⟩).mpr hj
    rw [← htot,map_add,hz,zero_add]
    clear htot
    induction ht using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h;exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero];exact V.zero_mem
    | add _ _ _ _ p q => rw [map_add];exact V.add_mem p q
    | smul z _ _ p => rw [map_smul];exact V.toAddSubgroup.zsmul_mem p z
  have b : finrank Z2 V ≤ Fintype.card (Fin r) := finrank_range_le_card (F ∘ x)
  rw [e,finrank_top,finrank_pi,Fintype.card_fin,Fintype.card_fin] at b
  rw [signed_eq n hn,Int.toNat_natCast]
  exact b

end Six.Review
