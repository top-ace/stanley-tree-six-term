module
public import Six.Corollaries

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Base change without a flatness hypothesis. Extend coordinates on the binary
defect to all tree vectors by composing with the rooted reading. -/
namespace Change
open Bin

abbrev Two (k : Type) [CommRing k] := k ⧸ Ideal.span ({(2:k)} : Set k)

def modTwo (k : Type) [CommRing k] : k →ₐ[k] Two k := Ideal.Quotient.mkₐ k _

theorem two_zero (k : Type) [CommRing k] : (2 : Two k) = 0 := by
  rw [← map_ofNat (modTwo k) 2]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def bit (k : Type) [CommRing k] : Z2 →+ Two k :=
  ZMod.lift 2 ⟨Int.castAddHom _,by simp [two_zero]⟩

@[simp] theorem bit_one (k : Type) [CommRing k] : bit k 1 = 1 := by
  have e : ((1 : ℤ) : Z2) = 1 := Int.cast_one
  rw [← e, bit,ZMod.lift_coe]
  exact Int.cast_one

variable {n : ℕ} (hn : 1 ≤ n)
abbrev Index (n : ℕ) := Fin (d n)

theorem split_defect (m : ℕ) : ∃ g : Res →ₗ[Z2] defect m,
    g.comp (defect m).subtype = LinearMap.id :=
  (defect m).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (defect m).subtype_injective)

/-- Extend coordinates on the defect subspace to linear tests on the
polynomial quotient. This single choice works for all coefficient rings. -/
def probe (n : ℕ) : Res →ₗ[Z2] Index n → Z2 :=
  (Module.finBasis Z2 (defect (n-1))).equivFun.toLinearMap.comp (split_defect (n-1)).choose

theorem probe_val (m : ℕ) (x : defect m) :
    probe (m+1) x.val = (Module.finBasis Z2 (defect m)).equivFun x := by
  have e : (split_defect m).choose x.val = x :=
    LinearMap.congr_fun (split_defect m).choose_spec x
  change (Module.finBasis Z2 (defect m)).equivFun ((split_defect m).choose x.val) = _
  rw [e]

def bits (_hn : 1 ≤ n) : Forest ℤ →ₗ[ℤ] Index n → Z2 :=
  ((probe n).comp obs).restrictScalars ℤ |>.comp (reduce Z2)

theorem bits_apply (x : Kord ℤ n) :
    bits hn x.val = elementary n hn ((inK n).mkQ x) := by
  cases n with
  | zero => omega
  | succ m =>
    change probe (m+1) (integralMap m x).val = _
    rw [probe_val]
    rfl


theorem kernel_bits (x : Kord ℤ n) :
    bits hn x.val = 0 ↔ x.val ∈ Jord ℤ n := by
  rw [bits_apply, (elementary n hn).map_eq_zero_iff,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  rfl

theorem basis_lifts (i : Index n) :
    ∃ x : Kord ℤ n, bits hn x.val = Pi.single i 1 := by
  obtain ⟨x,hx⟩ := (elementary n hn).surjective (Pi.single i 1)
  obtain ⟨v,rfl⟩ := (inK n).mkQ_surjective x
  exact ⟨v,(bits_apply hn v).trans hx⟩

def gen (i : Index n) : Kord ℤ n := (basis_lifts hn i).choose
theorem bits_gen (i : Index n) : bits hn (gen hn i).val = Pi.single i 1 :=
  (basis_lifts hn i).choose_spec

theorem integer_span (x : Kord ℤ n) :
    ∃ a : Index n → ℤ, x.val - ∑ i, a i • (gen hn i).val ∈ Jord ℤ n := by
  choose a ha using fun i => ZMod.intCast_surjective (bits hn x.val i)
  let y : Kord ℤ n := ∑ i, a i • gen hn i
  have hy : y.val = ∑ i, a i • (gen hn i).val := by
    change (Kord ℤ n).subtype _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  refine ⟨a,?_⟩
  rw [← hy]
  apply (kernel_bits hn (x-y)).mp
  change bits hn (x.val-y.val) = 0
  rw [hy,map_sub,sub_eq_zero,map_sum]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [map_smul,bits_gen,Pi.smul_apply,Pi.single_eq_same,
      ← Int.cast_smul_eq_zsmul Z2,smul_eq_mul,mul_one,ha]
  intro i _ h
  rw [map_smul,bits_gen,Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm h),smul_zero]

variable (k : Type) [CommRing k]

def residues : Forest k →ₗ[k] Index n → Two k :=
  onTree k fun t i => bit k (bits hn (basisT ℤ t) i)

theorem residues_reduce (x : Forest ℤ) (i : Index n) :
    residues hn k (reduce k x) i = bit k (bits hn x i) := by
  induction x using treeVec_ind with
  | basis a => rw [reduce_basis,residues,onTree_basis]
  | add _ _ h g => rw [map_add,map_add,Pi.add_apply,map_add,Pi.add_apply,map_add,h,g]
  | smul a _ h => rw [map_smul,map_zsmul,Pi.smul_apply,map_smul,Pi.smul_apply,map_zsmul,h]

theorem residues_gen (i : Index n) :
    residues hn k (reduce k (gen hn i).val) = Pi.single i 1 := by
  funext j
  rw [residues_reduce,bits_gen,Pi.single_apply,Pi.single_apply]
  split <;> simp

theorem residues_linear (a : Index n → k) :
    residues hn k (∑ i, a i • reduce k (gen hn i).val) = fun i => modTwo k (a i) := by
  rw [map_sum]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [map_smul,residues_gen,Pi.smul_apply,Pi.single_eq_same,Algebra.smul_def,mul_one]; rfl
  intro i _ h
  rw [map_smul,residues_gen,Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm h),smul_zero]

end Change
end Six
