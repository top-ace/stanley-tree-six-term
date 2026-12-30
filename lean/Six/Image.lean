module
public import Six.Lengths
public import Six.DifferentialRank

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Image
open Polynomial Module
variable {k : Type} [CommRing k] {n : ℕ}

abbrev Row (n : ℕ) := Fin (n-1)
def tester (k : Type) [CommRing k] (n : ℕ) : Mark k →ₗ[k] Row n → k :=
  LinearMap.pi fun i => (Polynomial.lcoeff k (i.val+2)).comp (lengths k).toLinearMap

theorem tester_val (a : Mark k) (i : Row n) :
    tester k n a i = (lengths k a).coeff (i.val+2) := rfl

def missing (k : Type) [CommRing k] {n : ℕ} (i : Row n) : Mark k :=
  mark k 0 ^ (i.val+1) * mark k (n-(i.val+2))

def sectionMap (k : Type) [CommRing k] (n : ℕ) : (Row n → k) →ₗ[k] Mark k :=
  ∑ i : Row n, (LinearMap.proj (φ := fun _ : Row n => k) i).smulRight (missing k (n := n) i)

theorem section_apply (f : Row n → k) :
    sectionMap k n f = ∑ i : Row n, f i • missing k (n := n) i := by
  rw [sectionMap,LinearMap.sum_apply]; rfl

theorem missing_weight (i : Row n) : missing k (n := n) i ∈ W k n := by
  have e := i.isLt
  unfold missing
  convert w_mul (w_pow (w_var (k := k) 0) (i.val+1)) (w_var (n-(i.val+2))) using 2
  omega

theorem w_section (f : Row n → k) : sectionMap k n f ∈ W k n := by
  rw [section_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (missing_weight _)

theorem tester_missing (i j : Row n) :
    tester k n (missing k (n := n) i) j = if j=i then 1 else 0 := by
  rw [tester_val,missing,map_mul,map_pow,lengths_mark,lengths_mark,← pow_succ,
    Polynomial.coeff_X_pow]
  simp [Fin.ext_iff]

theorem section_right (f : Row n → k) : tester k n (sectionMap k n f) = f := by
  ext j
  rw [section_apply,map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [tester_missing]
  intro i _ h
  rw [map_smul,Pi.smul_apply,tester_missing,ite_eq_right (Ne.symm h),smul_zero]

theorem tester_Y (v : Forest k) (n : ℕ) : tester k n (Y k v) = 0 := by
  induction v using treeVec_ind with
  | basis t =>
    ext i
    rw [tester_val,lengths_Y_basis,coeff_X]
    simp
  | add _ _ h g => rw [map_add,map_add,h,g,add_zero]
  | smul r _ h => rw [map_smul,map_smul,h,smul_zero]

theorem mon_form (hn : n ≠ 0) (m : Exps) (hm : mass m = n) :
    MvPolynomial.monomial m 1 - sectionMap k n (tester k n (MvPolynomial.monomial m 1))
      ∈ yImage k := by
  obtain ⟨i,l,he,hl,hr⟩ := normal_mon (k := k) (m := m) (by omega)
  cases l with
  | zero =>
    have ht : tester k n (MvPolynomial.monomial m 1) = 0 := by
      ext j; rw [tester_val,hl,coeff_X_pow]; simp
    have hu := hr 1
    rw [one_mul,pow_zero,one_mul] at hu
    rw [ht,map_zero,sub_zero]
    simpa using (yImage k).add_mem hu (mark_image i)
  | succ l =>
    let j : Row n := ⟨l,by omega⟩
    have ht (a : Row n) : tester k n (MvPolynomial.monomial m 1) a =
        if a=j then 1 else 0 := by
      rw [tester_val,hl,coeff_X_pow]
      simp [j, Fin.ext_iff]
    rw [section_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [ht,ite_eq_left rfl,one_smul,missing,show n-(j.val+2)=i by dsimp [j];omega]
      simpa only [one_mul] using hr 1
    intro a _ ha
    rw [ht,ite_eq_right ha,zero_smul]

theorem normal_form (hn : n ≠ 0) {p : Mark k} (hp : p ∈ W k n) :
    p - sectionMap k n (tester k n p) ∈ yImage k := by
  refine w_ind (P := fun a => a-sectionMap k n (tester k n a) ∈ yImage k) hp (by simp) ?_ ?_
  · intro a b _ _ ha hb
    rw [map_add,map_add,add_sub_add_comm]; exact Submodule.add_mem _ ha hb
  intro m r h
  rw [mon_smul,map_smul,map_smul,← smul_sub]
  exact Submodule.smul_mem _ r (mon_form hn m h)

def constraints (k : Type) [CommRing k] (n : ℕ) : Mark k →ₗ[k] Row n → k :=
  (tester k n).comp (closedShift k).toLinearMap

theorem constraints_val (a : Mark k) :
    constraints k n a = tester k n (closedShift k a) := rfl

theorem constraints_surj (k : Type) [CommRing k] (n : ℕ) :
    Function.Surjective ((constraints k n).domRestrict (W k n)) := by
  intro f
  refine ⟨⟨_,closedShift_inv_w (w_section f)⟩,?_⟩
  change tester k n (closedShift k ((closedShift k).symm _)) = _
  rw [AlgEquiv.apply_symm_apply,section_right]

theorem image_iff (hn : n ≠ 0) {p : Mark k} (hp : p ∈ W k n) :
    constraints k n p = 0 ↔ p ∈ (grade k n).map (U k) := by
  constructor
  · intro h
    have he := normal_form hn (closedShift_w hp)
    rw [← constraints_val,h,map_zero,sub_zero] at he
    obtain ⟨x,hx⟩ := he
    refine ⟨project k n x,⟨_,rfl⟩,?_⟩
    apply (closedShift k).injective
    rw [← Y_def,Y_project,hx,layer_eq (closedShift_w hp),ite_eq_left rfl]
  rintro ⟨a,_,rfl⟩
  exact tester_Y _ _

end Image
end Six
