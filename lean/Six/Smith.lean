module
public import Six.Rank
public import Six.Positive
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.LinearAlgebra.PID

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin
open Module

instance cutImageFinite (k : Type) [CommRing k] (n : ℕ) :
    Module.Finite k (cutImage k n) := Module.Finite.map _ _

theorem saturation {n : ℕ} {v : Forest ℤ} (hv : v ∈ grade ℤ n) :
    (∃ r : ℤ, r ≠ 0 ∧ r • v ∈ Jord ℤ n) ↔ v ∈ Kord ℤ n := by
  constructor
  · rintro ⟨a,ha,h⟩
    have e := LinearMap.mem_ker.mp (Jord_le h).2
    rw [map_smul] at e
    exact ⟨hv,(smul_eq_zero.mp e).resolve_left ha⟩
  intro h
  exact ⟨2,by decide, by rw [two_smul]; exact twice_order h⟩

def ontoCuts (n : ℕ) : grade ℤ n →ₗ[ℤ] cutImage ℤ n :=
  ((U ℤ).domRestrict (grade ℤ n)).codRestrict _ (fun v => ⟨v.val,v.property,rfl⟩)

theorem cuts_onto (n : ℕ) : Function.Surjective (ontoCuts n) := by
  rintro ⟨_,v,hv,rfl⟩
  exact ⟨⟨v,hv⟩,rfl⟩

def kin (n : ℕ) : Kord ℤ n →ₗ[ℤ] grade ℤ n :=
  Submodule.inclusion inf_le_left

/-- An ambient splitting, so the nonzero invariant factors in K and
in the entire free tree module coincide. -/
theorem split_grade (n : ℕ) :
    ∃ e : (Kord ℤ n × cutImage ℤ n) ≃ₗ[ℤ] grade ℤ n,
      ∀ x, e (x,0) = kin n x := by
  obtain ⟨l,hl⟩ := LinearMap.exists_rightInverse_of_surjective (ontoCuts n)
    (LinearMap.range_eq_top.mpr (cuts_onto n))
  have el (x) : ontoCuts n (l x) = x := LinearMap.congr_fun hl x
  let f := (kin n).coprod l
  have hf (x : Kord ℤ n × cutImage ℤ n) : f x = kin n x.1 + l x.2 := rfl
  have eval (x) : ontoCuts n (f x) = x.2 := by
    rw [hf,map_add,el,show ontoCuts n (kin n x.1) = 0 by
      apply Subtype.ext; exact x.1.property.2,zero_add]
  have hi : Function.Injective f := by
    intro a b h
    have e := (eval a).symm.trans ((congrArg (ontoCuts n) h).trans (eval b))
    rw [hf,hf,e] at h
    exact Prod.ext (Submodule.inclusion_injective _ (add_right_cancel h)) e
  have hs : Function.Surjective f := by
    intro v
    let w := v-l (ontoCuts n v)
    have hw : ontoCuts n w = 0 := by rw [show w = _ from rfl,map_sub,el,sub_self]
    refine ⟨(⟨w.val,w.property,congrArg Subtype.val hw⟩,ontoCuts n v),?_⟩
    change w + l (ontoCuts n v) = v
    exact sub_add_cancel _ _
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hs⟩,fun x => by
    change kin n x + l 0 = _; rw [map_zero,add_zero]⟩

theorem twice_class (n : ℕ) (x : LatticeQuot n) : x+x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change (inK n).mkQ v + (inK n).mkQ v = 0
    rw [← map_add, Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact twice_order v.property

theorem equal_rank (n : ℕ) : finrank ℤ (inK n) = finrank ℤ (Kord ℤ n) := by
  have ht : Module.IsTorsion ℤ (LatticeQuot n) := by
    intro x
    exact ⟨⟨2,mem_nonZeroDivisors_iff_ne_zero.mpr (by decide)⟩, by
      change (2 : ℤ) • x = 0; rw [two_smul,twice_class]⟩
  have e := (inK n).finrank_quotient_add_finrank
  rw [ht.finrank_eq_zero,zero_add] at e
  exact e

def rk (n : ℕ) := finrank ℤ (Kord ℤ n)

def diag (n : ℕ) : Fin (rk n) → ℤ :=
  Submodule.smithNormalFormCoeffs (Module.finBasis ℤ (Kord ℤ n)) (equal_rank n)

def smithEquiv (n : ℕ) : LatticeQuot n ≃+ ((i : Fin (rk n)) → ZMod (diag n i).natAbs) :=
  Submodule.quotientEquivPiZMod (inK n) _ (equal_rank n)

theorem diag_dvd (n : ℕ) (i : Fin (rk n)) : (diag n i).natAbs ∣ 2 := by
  obtain ⟨x,hx⟩ := (smithEquiv n).surjective (fun _ => 1)
  have e := congrArg (smithEquiv n) (twice_class n x)
  rw [map_add,hx,map_zero] at e
  have ee := congrFun e i
  apply (ZMod.natCast_eq_zero_iff 2 _).mp
  rw [Nat.cast_two,← one_add_one_eq_two]
  exact ee

theorem diag_cases (n : ℕ) (i : Fin (rk n)) :
    (diag n i).natAbs = 1 ∨ (diag n i).natAbs = 2 :=
  (Nat.dvd_prime Nat.prime_two).mp (diag_dvd n i)

theorem count_twos (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun i => (diag n i).natAbs = 2)).card = d n := by
  have e := (Nat.card_congr (smithEquiv n).toEquiv).symm.trans (index_card n hn)
  rw [Nat.card_pi] at e
  simp only [Nat.card_zmod] at e
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  change 2 ^ _ = 2 ^ _
  rw [← e]
  symm
  calc
    _ = ∏ i : Fin (rk n), if (diag n i).natAbs = 2 then 2 else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      split <;> have := diag_cases n i <;> omega
    _ = _ := by rw [Finset.prod_ite]; simp

theorem count_ones (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun i => (diag n i).natAbs = 1)).card = rk n - d n := by
  have e := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => (diag n i).natAbs = 2)
  have he : (fun i => ¬ (diag n i).natAbs = 2) = (fun i => (diag n i).natAbs = 1) := by
    funext i
    apply propext
    have := diag_cases n i
    omega
  simp only [he,count_twos n hn,Finset.card_univ,Fintype.card_fin] at e
  omega

end Bin
end Six
