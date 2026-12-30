module
public import Six.Review.Rows
public import Six.Corollaries

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

open Six.Bin Module

def countP (m : ℕ) := Nat.card (Nat.Partition m)
def signedD (n : ℕ) : ℤ :=
  if n = 1 then 0 else (countP (n-1) : ℤ) - countP (n-2) +
    (if (n-2)%2 = 0 then (countP ((n-2)/2) : ℤ) else 0) -
    1 - ((n/2).choose 2 : ℤ)

theorem signed_eq (n : ℕ) (hn : 1 ≤ n) : signedD n = d n := by
  by_cases he : n=1
  · subst n; simp [signedD,d_one]
  rw [signedD,ite_eq_right he]
  exact (index_formula n (by omega)).symm

def subSix (n : ℕ) := (rows ℤ n).comap (kernel ℤ n).subtype
abbrev Coker (n : ℕ) := (kernel ℤ n) ⧸ subSix n

def eK (n : ℕ) := (vec ℤ).ofSubmodules _ _ (kernel_eq ℤ n)
def eJ (n : ℕ) := (vec ℤ).ofSubmodules _ _ (rows_eq ℤ n)

theorem eK_val {n : ℕ} (x : Kord ℤ n) : (eK n x).val = vec ℤ x.val := rfl
theorem eJ_val {n : ℕ} (x : Jord ℤ n) : (eJ n x).val = vec ℤ x.val := rfl

theorem eK_inK (n : ℕ) : (inK n).map (eK n).toLinearMap = subSix n := by
  ext y
  obtain ⟨x,rfl⟩ := (eK n).surjective y
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  change x.val ∈ Jord ℤ n ↔ (eK n x).val ∈ rows ℤ n
  rw [eK_val,← rows_eq,mem_vec]

def quotE (n : ℕ) : LatticeQuot n ≃ₗ[ℤ] Coker n :=
  Submodule.Quotient.equiv _ _ (eK n) (eK_inK n)

theorem public_index (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ signedD n ∧ Nonempty (Coker n ≃+ (Fin (signedD n).toNat → ZMod 2)) ∧
    Nat.card (Coker n) = 2 ^ (signedD n).toNat ∧ (signedD n = 0 ↔ n ≤ 9) ∧
    signedD 1 = 0 ∧ signedD 10 = 2 ∧ (10 ≤ n → 0 < signedD n) := by
  rw [signed_eq n hn,Int.toNat_natCast,signed_eq 1 (by decide),signed_eq 10 (by decide),
    d_one,d_ten]
  refine ⟨by omega,⟨(quotE n).symm.toAddEquiv.trans (elementary n hn)⟩,?_,?_,
    by decide,by decide,fun h => ?_⟩
  · rw [Nat.card_congr (quotE n).symm.toEquiv,index_card n hn]
  · simpa using d_vanish_iff n hn
  exact_mod_cast d_pos n h

theorem ambient_retraction (n : ℕ) :
    ∃ p : Vec ℤ →ₗ[ℤ] kernel ℤ n, ∀ x : kernel ℤ n, p x.val = x := by
  obtain ⟨e,he⟩ := split_grade n
  let side : Forest ℤ →ₗ[ℤ] grade ℤ n :=
    (project ℤ n).codRestrict _ (fun v => ⟨_,rfl⟩)
  let re := (LinearMap.fst ℤ (Kord ℤ n) (cutImage ℤ n)).comp e.symm.toLinearMap
  refine ⟨(eK n).toLinearMap.comp (re.comp (side.comp (vec ℤ).symm.toLinearMap)),?_⟩
  intro v
  obtain ⟨x,rfl⟩ := (eK n).surjective v
  change eK n (re (side ((vec ℤ).symm ((eK n x).val)))) = _
  have h : side x.val = kin n x := Subtype.ext (grade_iff.mp x.property.1)
  rw [eK_val,LinearEquiv.symm_apply_apply,h,← he]
  change eK n (e.symm (e (x,0))).1 = _
  rw [LinearEquiv.symm_apply_apply]

theorem r_saturated (n : ℕ) (v : Vec ℤ) (hv : v ∈ space ℤ n) :
    v ∈ kernel ℤ n ↔ ∃ c : ℤ, c ≠ 0 ∧ c • v ∈ rows ℤ n := by
  obtain ⟨x,rfl⟩ := (vec ℤ).surjective v
  rw [← kernel_eq,mem_vec,← saturation (mem_space.mp hv),← rows_eq]
  simp only [← map_smul (vec ℤ),mem_vec]

theorem public_smith (n : ℕ) (hn : 1 ≤ n) :
    (∃ p : Vec ℤ →ₗ[ℤ] kernel ℤ n, ∀ x : kernel ℤ n, p x.val = x) ∧
    (∀ v ∈ space ℤ n, v ∈ kernel ℤ n ↔ ∃ c : ℤ, c ≠ 0 ∧ c • v ∈ rows ℤ n) ∧
    ∃ (r : ℕ) (b : Basis (Fin r) ℤ (kernel ℤ n)) (c : Basis (Fin r) ℤ (rows ℤ n))
      (a : Fin r → ℤ),
      r + countP n = Nat.card (Level n) + (n-1) ∧
      (∀ i, (c i).val = a i • (b i).val) ∧
      (∀ i, (a i).natAbs = 1 ∨ (a i).natAbs = 2) ∧
      (Finset.univ.filter (fun i => (a i).natAbs = 1)).card = r - (signedD n).toNat ∧
      (Finset.univ.filter (fun i => (a i).natAbs = 2)).card = (signedD n).toNat := by
  obtain ⟨_,b,c,a,_,he,hr,hv,h1,h2⟩ := smith_factors n hn
  let e := (Submodule.comapSubtypeEquivOfLe (Jord_le (k := ℤ) (n := n))).trans (eJ n)
  rw [signed_eq n hn,Int.toNat_natCast]
  refine ⟨ambient_retraction n,r_saturated n,rk n,b.map (eK n),c.map e,a,?_,?_,hv,h1,h2⟩
  · rw [← Nat.card_congr (levels n)]; exact hr
  intro i
  change vec ℤ (c i).val.val = a i • vec ℤ (b i).val
  rw [he,Submodule.coe_smul_of_tower,map_smul]

end Six.Review
