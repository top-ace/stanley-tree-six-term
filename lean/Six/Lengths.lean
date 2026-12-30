module
public import Six.CutGrade
public import Six.RerootKernel

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! A coefficient-ring splitting of the closed cut image. In the translated
variables, the sum of the coefficients in each length at least two is zero. -/
open Polynomial
variable {k : Type} [CommRing k]

def lengths (k : Type) [CommRing k] : Mark k →ₐ[k] k[X] :=
  MvPolynomial.aeval fun _ => X

def shadow (k : Type) [CommRing k] : OpenCut k →ₐ[k] k[X] :=
  eval₂AlgHom (lengths k) 1 (fun _ => Commute.all ..)

@[simp] theorem lengths_mark (i : ℕ) : lengths k (mark k i) = X := MvPolynomial.aeval_X _ _
@[simp] theorem shadow_C (a : Mark k) : shadow k (C a) = lengths k a := by
  rw [shadow,eval₂AlgHom_apply,eval₂_C]; rfl

@[simp] theorem shadow_X : shadow k X = 1 := by rw [shadow,eval₂AlgHom_apply,eval₂_X]

theorem lengths_close (f : OpenCut k) : lengths k (close k f) = X * shadow k f := by
  induction f using Polynomial.induction_on' with
  | add _ _ h g => rw [map_add,map_add,map_add,h,g,mul_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,close_C_mul_X,map_mul,lengths_mark,map_mul,shadow_C,
      map_pow,shadow_X,one_pow,mul_one]

theorem shadow_h (a : Root k) : shadow k (G k (h k a)) = 0 := by
  rw [G_h,map_sub,map_mul,shadow_C,shadow_C,lengths_close,lengths_mark,sub_self]

theorem shadow_tree (a : RTree) : shadow k (G k (rt k a)) = 1 := by
  induction a using branches_induction with
  | one => simp
  | step a b h g =>
    rw [map_mul,← M_rt,M_def,map_mul,map_mul,h,one_mul,map_add,map_add,shadow_h,
      zero_add,map_mul,map_mul,G_s,shadow_X,g,one_mul]

theorem lengths_Y_basis (x : Tree) : lengths k (Y k (basisT k x)) = X := by
  obtain ⟨a,rfl⟩ := forgetT_surj x
  rw [← π_rt,Y_π,lengths_close,shadow_tree,mul_one]

def yImage (k : Type) [CommRing k] := LinearMap.range (Y k)

theorem mark_image (i : ℕ) : mark k i ∈ yImage k := by
  refine ⟨π k (s k ^ i),?_⟩
  rw [Y_π,map_pow,G_s,close_X_pow]

/-- Any coefficient multiple is allowed here. It is obtained before
closing, because the factor z_i is itself killed by closure. -/
theorem pair_image (i j : ℕ) (a : Mark k) :
    a * (mark k i * mark k j - mark k 0 * mark k (i+j)) ∈ yImage k := by
  have hz : close k (C a * z k i) = 0 := by
    rw [close_mul_C,z,map_sub,close_C,close_mul_C,close_X_pow,sub_self,mul_zero]
  obtain ⟨b,_,he⟩ := (close_kernel _).mp hz
  refine ⟨π k (b*s k^j),?_⟩
  rw [Y_π,map_mul,he,map_pow,G_s,mul_assoc,close_mul_C,z,sub_mul,map_sub,close_mul_C,
    mul_assoc (C (mark k 0)),← pow_add,close_mul_C,close_X_pow,close_X_pow]

theorem normal_mon {m : Exps} (hm : mass m ≠ 0) :
    ∃ i l, mass m = i+l+1 ∧
      lengths k (MvPolynomial.monomial m 1) = X ^ (l+1) ∧
      ∀ a : Mark k, a * (MvPolynomial.monomial m 1 - mark k 0 ^ l * mark k i) ∈ yImage k := by
  induction m using exp_ind with
  | zero => simp at hm
  | step m j ih =>
    rw [map_add,mass_unit,mon_step,map_mul,lengths_mark]
    by_cases h : mass m = 0
    · have e : m = 0 := by ext i; by_contra hne; have : i+1 ≤ mass m := Finsupp.le_weight_of_ne_zero' Nat.succ hne; omega
      subst m
      exact ⟨j,0,by simp,by simp,by simp⟩
    obtain ⟨i,l,hw,hl,he⟩ := ih h
    refine ⟨i+j,l+1,by omega,by rw [hl,pow_succ _ (l+1)],fun a => ?_⟩
    convert (yImage k).add_mem (he (a * mark k j)) (pair_image i j (a * mark k 0 ^ l)) using 1
    ring

end Six
