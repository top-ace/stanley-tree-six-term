module
public import Six.Review.Bridge

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

open Module

theorem mainPresentation (k : Type) [CommRing k] (n : ℕ) :
    (∀ v ∈ kernel k n, v+v ∈ rows k n) ∧ rows k n ≤ kernel k n ∧
    kernel k n = rows k n ⊔ more k n ∧ (IsUnit (2 : k) → kernel k n = rows k n) :=
  ⟨twice k n,by rw [presentation];exact le_sup_left,presentation k n,suffices_unit k n⟩

theorem fieldPresentation (k : Type) [Field k] (n : ℕ) :
    kernel k n = rows k n ⊔ more k n ∧ ((2:k) ≠ 0 → kernel k n = rows k n) :=
  ⟨presentation k n,fun h => suffices_unit k n (isUnit_iff_ne_zero.mpr h)⟩

theorem integral_eq (v : Vec ℤ) :
    csf (Finsupp.mapRange (fun r : ℤ => (r : ℚ)) (Int.cast_zero) v) = 0 ↔ cuts ℤ v = 0 := by
  obtain ⟨x,rfl⟩ := (vec ℤ).surjective v
  have he : Finsupp.mapRange (fun r : ℤ => (r : ℚ)) Int.cast_zero (vec ℤ x) =
      vec ℚ (reduce ℚ x) := by
    let g : Vec ℤ →ₗ[ℤ] Vec ℚ :=
      (Finsupp.mapRange.addMonoidHom (Int.castRingHom ℚ).toAddMonoidHom).toIntLinearMap
    change g (vec ℤ x) = _
    induction x using treeVec_ind with
    | basis t =>
      rw [vec_basis,reduce_basis,vec_basis]
      simp [g]
    | add _ _ h l => simp only [map_add,h,l]
    | smul r _ h => rw [map_smul,map_smul,h,map_smul,map_zsmul]
  rw [he,csf_vec,cuts_vec,integral_chrom_zero_iff]

theorem ordinary (n : ℕ) :
    space ℚ n ⊓ LinearMap.ker csf = rows ℚ n ∧
    (∀ v : Vec ℚ, csf v = 0 ↔ cuts ℚ v = 0) ∧
    (∀ v : Vec ℤ, csf (Finsupp.mapRange (fun r : ℤ => (r : ℚ)) Int.cast_zero v) = 0 ↔
      cuts ℤ v = 0) := by
  refine ⟨csf_rows _,?_,integral_eq⟩
  intro v; obtain ⟨x,rfl⟩ := (vec ℚ).surjective v
  rw [csf_vec,cuts_vec,chrom_zero_iff]

theorem criterion (n : ℕ) (hn : 2 ≤ n) :
    (∃ b, rules b) ∧ (∃ f : Label → Key, ∀ t, name (f t) = some t) ∧
    ∀ v ∈ space ℤ n, ∀ b f, rules b → roots v f →
      (v ∈ rows ℤ n ↔ cuts ℤ v = 0 ∧
        ∃ p : Poly, MvPolynomial.IsWeightedHomogeneous Nat.succ p (n-2) ∧
          derivative p = binary v b f) ∧
      ∀ c g, rules c → roots v g →
        ∃ p : Poly, MvPolynomial.IsWeightedHomogeneous Nat.succ p (n-2) ∧
          derivative p = binary v b f - binary v c g :=
  ⟨⟨evaluator,evaluator_ok⟩,all_roots,fun _ hv _ _ hb hf =>
    ⟨binary_test hn hv hb hf,fun _ _ hc hg => binary_independent hn hv hb hf hc hg⟩⟩

theorem imageRank (k : Type) [CommRing k] [IsDomain k] (n : ℕ) (hn : 1 ≤ n) :
    finrank k ((space k n).map (cuts k)) + (n-1) = Nat.card (Nat.Partition n) := by
  have e : (space k n).map (cuts k) = cutImage k n := by
    rw [← vec_space,← Submodule.map_comp]
    have h : (cuts k).comp (vec k).toLinearMap = U k := LinearMap.ext cuts_vec
    rw [h];rfl
  rw [e];exact cut_rank _ _ (by omega)

end Six.Review
