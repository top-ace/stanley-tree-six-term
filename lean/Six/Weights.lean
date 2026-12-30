module
public import Six.TheoremOne
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.MvPolynomial.Derivation

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! The formal part of size i+1 is indexed by i. All weighted dimensions
use genuine Nat.Partition and its positive parts, including the empty partition. -/
open MvPolynomial
abbrev Exps := ℕ →₀ ℕ
def mass : Exps →+ ℕ := Finsupp.weight Nat.succ
abbrev unitExp (i : ℕ) : Exps := Finsupp.single i 1
abbrev Parts (n : ℕ) := {m : Exps // mass m = n}

theorem weight_bag (m : Exps) : (m.toMultiset.map Nat.succ).sum = mass m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,Multiset.map_add,Multiset.sum_add,ha,hb,map_add]
  | single i j =>
    rw [Finsupp.toMultiset_single,Multiset.map_nsmul,Multiset.sum_nsmul,mass,
      Finsupp.weight_single]; simp

def toPart {n : ℕ} (m : Parts n) : Nat.Partition n where
  parts := m.val.toMultiset.map Nat.succ
  parts_pos := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
    omega
  parts_sum := (weight_bag m.val).trans m.property

theorem pred_succ_parts {n : ℕ} (p : Nat.Partition n) :
    (p.parts.map Nat.pred).map Nat.succ = p.parts := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id p.parts]
  exact Multiset.map_congr rfl fun i hi => Nat.succ_pred_eq_of_pos (p.parts_pos hi)

def ofPart {n : ℕ} (p : Nat.Partition n) : Parts n :=
  ⟨(p.parts.map Nat.pred).toFinsupp,by
    rw [← weight_bag,Multiset.toFinsupp_toMultiset,pred_succ_parts,p.parts_sum]⟩

def partsEquiv (n : ℕ) : Parts n ≃ Nat.Partition n where
  toFun := toPart
  invFun := ofPart
  left_inv := by
    rintro ⟨m,h⟩
    apply Subtype.ext
    change ((m.toMultiset.map Nat.succ).map Nat.pred).toFinsupp = m
    rw [Multiset.map_map,show Nat.pred ∘ Nat.succ = id from rfl,
      Multiset.map_id,Finsupp.toMultiset_toFinsupp]
  right_inv p := by
    apply Nat.Partition.ext
    change ((p.parts.map Nat.pred).toFinsupp).toMultiset.map Nat.succ = p.parts
    rw [Multiset.toFinsupp_toMultiset,pred_succ_parts]

instance (n : ℕ) : Finite (Parts n) := Finite.of_equiv _ (partsEquiv n).symm

def partitionNo (n : ℕ) : ℕ := Nat.card (Nat.Partition n)

theorem parts_card (n : ℕ) : Nat.card (Parts n) = partitionNo n :=
  Nat.card_congr (partsEquiv n)

@[simp] theorem mass_single (i j : ℕ) : mass (Finsupp.single i j) = j * (i+1) := by
  rw [mass,Finsupp.weight_single,smul_eq_mul]

@[simp] theorem mass_unit (i : ℕ) : mass (unitExp i) = i+1 := by simp [unitExp]

@[elab_as_elim] theorem exp_ind {P : Exps → Prop} (m : Exps) (zero : P 0)
    (step : ∀ m i, P m → P (m + unitExp i)) : P m := by
  induction m using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i a m _ hn ih =>
    clear hn
    induction a with
    | zero => simpa
    | succ a h => rw [Finsupp.single_add,← add_assoc]; exact step _ _ h

abbrev W (k : Type) [CommRing k] (n : ℕ) : Submodule k (Mark k) :=
  weightedHomogeneousSubmodule k Nat.succ n
abbrev layerP (k : Type) [CommRing k] (n : ℕ) : Mark k →ₗ[k] Mark k :=
  weightedHomogeneousComponent Nat.succ n

variable {k : Type} [CommRing k] {n m : ℕ} {a b : Mark k}

def weighEquiv (k : Type) [CommRing k] (n : ℕ) :
    W k n ≃ₗ[k] (Parts n →₀ k) := by
  unfold W
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) {d : Exps | mass d = n}

instance (k : Type) [CommRing k] (n : ℕ) : Module.Finite k (W k n) :=
  Module.Finite.of_surjective (weighEquiv k n).symm.toLinearMap (weighEquiv k n).symm.surjective

theorem rank_W (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) :
    Module.finrank k (W k n) = partitionNo n := by
  rw [(weighEquiv k n).finrank_eq]
  exact (Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (ι := Parts n) (R := k))).trans (parts_card n)

theorem w_one : (1 : Mark k) ∈ W k 0 := isWeightedHomogeneous_one _ _
theorem w_var (i : ℕ) : mark k i ∈ W k (i+1) := isWeightedHomogeneous_X k Nat.succ i
theorem w_mon (d : Exps) (r : k) : monomial d r ∈ W k (mass d) :=
  isWeightedHomogeneous_monomial _ _ _ rfl

theorem w_mul (ha : a ∈ W k n) (hb : b ∈ W k m) : a*b ∈ W k (n+m) :=
  IsWeightedHomogeneous.mul ha hb

theorem w_pow (ha : a ∈ W k n) (j : ℕ) : a^j ∈ W k (j*n) := by
  induction j with
  | zero => rw [pow_zero,zero_mul]; exact w_one
  | succ j ih => rw [pow_succ,Nat.succ_mul]; exact w_mul ih ha

theorem w_layer (m : ℕ) (a : Mark k) : layerP k m a ∈ W k m :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem layer_eq (ha : a ∈ W k n) (m : ℕ) :
    layerP k m a = if n = m then a else 0 := by
  have hh : IsWeightedHomogeneous Nat.succ a n := ha
  by_cases he : n = m
  · subst m; rw [ite_eq_left rfl]; exact hh.weightedHomogeneousComponent_same
  rw [ite_eq_right he]
  exact hh.weightedHomogeneousComponent_ne _ (Ne.symm he)

@[elab_as_elim] theorem w_ind {P : Mark k → Prop} (ha : a ∈ W k n)
    (zero : P 0) (add : ∀ a b, a ∈ W k n → b ∈ W k n → P a → P b → P (a+b))
    (mono : ∀ d r, mass d = n → P (monomial d r)) : P a :=
  IsWeightedHomogeneous.induction_on (motive := fun f _ => P f) zero add mono ha

end Six
