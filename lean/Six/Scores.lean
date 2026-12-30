module
public import Six.LeafClass
public import Six.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open Module SimpleGraph

abbrev Scores (k : ℕ) := Types k → ℚ

def lin (k : ℕ) : Scores k ≃ₗ[ℚ] Module.Dual ℚ (Space ℚ k) :=
  Finsupp.basisSingleOne.constr ℚ

variable {k n : ℕ}

theorem lin_basis (f : Scores k) (x : Types k) : lin k f (basisN ℚ x) = f x :=
  Module.Basis.constr_basis Finsupp.basisSingleOne ℚ f x

theorem lin_value (f : Module.Dual ℚ (Space ℚ k)) (x : Types k) :
    (lin k).symm f x = f (basisN ℚ x) :=
  Module.Basis.constr_symm_apply Finsupp.basisSingleOne ℚ f x

def Xn (n : ℕ) := chrom.comp (inc ℚ n)

def linearScores (n : ℕ) : Submodule ℚ (Scores n) :=
  (LinearMap.range (Xn n).dualMap).map (lin n).symm.toLinearMap

theorem linearScores_iff (v : Scores n) :
    v ∈ linearScores n ↔ ∃ ℓ : MvPowerSeries ℕ+ ℚ →ₗ[ℚ] ℚ,
      ∀ x : Types n, ℓ (chrom (basisT ℚ x.val)) = v x := by
  constructor
  · rintro ⟨_,⟨ℓ,rfl⟩,rfl⟩
    refine ⟨ℓ,fun x => ?_⟩
    rw [LinearEquiv.coe_coe,lin_value]
    change _ = ℓ (chrom (inc ℚ n (basisN ℚ x)))
    rw [inc_basis]
  rintro ⟨ℓ,h⟩
  refine ⟨(Xn n).dualMap ℓ, ⟨ℓ,rfl⟩,?_⟩
  funext x
  rw [LinearEquiv.coe_coe,lin_value]
  change ℓ (chrom (inc ℚ n (basisN ℚ x))) = _
  rw [inc_basis,h]

theorem linearScores_ker (v : Scores n) :
    v ∈ linearScores n ↔ ∀ x, Xn n x = 0 → lin n v x = 0 := by
  rw [linearScores,Submodule.mem_map_equiv,LinearEquiv.symm_symm,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
  rfl

theorem linearScores_dim (n : ℕ) (hn : 1 ≤ n) :
    finrank ℚ (linearScores n) + (n-1) = partitionNo n := by
  rw [linearScores,LinearEquiv.finrank_map_eq, LinearMap.finrank_range_dualMap_eq_finrank_range]
  have e : LinearMap.ker (Xn n) = LinearMap.ker ((U ℚ).comp (inc ℚ n)) := by
    ext v
    exact chrom_zero_iff _
  have h := (Xn n).finrank_range_add_finrank_ker
  have g := ((U ℚ).comp (inc ℚ n)).finrank_range_add_finrank_ker
  rw [e] at h
  rw [LinearMap.range_comp] at g
  have H := cut_rank ℚ n (by omega)
  unfold cutImage grade at H
  omega

def projectSub (n k : ℕ) : Space ℚ n →ₗ[ℚ] Space ℚ k :=
  (pick ℚ k).comp (S.comp (inc ℚ n))

def total (n k : ℕ) : Scores k →ₗ[ℚ] Scores n :=
  (lin n).symm.toLinearMap.comp ((projectSub n k).dualMap.comp (lin k).toLinearMap)

def score (f : Scores k) : V →ₗ[ℚ] ℚ := (lin k f).comp (pick ℚ k)

theorem score_basis (f : Scores k) (x : Tree) :
    score f (basisT ℚ x) = if h : x.order = k then f ⟨x,h⟩ else 0 := by
  rw [score,LinearMap.comp_apply,pick_basis]
  split
  · exact lin_basis _ _
  exact map_zero _

theorem score_type (f : Scores k) (x : Types k) : score f (basisT ℚ x.val) = f x := by
  rw [score_basis,dite_eq_left x.property]

theorem score_project (f : Scores k) (v : V) : score f (project ℚ k v) = score f v := by
  rw [score,LinearMap.comp_apply,project,LinearMap.comp_apply,pick_inc];rfl

theorem total_lin (f : Scores k) (v : Space ℚ n) :
    lin n (total n k f) v = score f (S (inc ℚ n v)) := by
  unfold total
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

theorem total_basis (f : Scores k) (x : Types n) :
    total n k f x = score f (S (basisT ℚ x.val)) := by
  rw [← lin_basis (total n k f) x,total_lin,inc_basis]

theorem total_graph (f : Scores k) {W : Type} [Fintype W] {G : SimpleGraph W}
    (hg : G.IsTree) (hn : Fintype.card W = n) :
    total n k f ⟨ofGraph hg,(ofGraph_order hg).trans hn⟩ =
      ∑ a : Sel G, if h : (subType a).order = k then f ⟨subType a,h⟩ else 0 := by
  rw [total_basis]
  change score f (S (basisT ℚ (ofGraph hg))) = _
  rw [S_graph hg,allSum,map_sum]
  exact Finset.sum_congr rfl fun a _ => score_basis _ _

theorem recover_projected (f : Scores k) (n : ℕ) :
    total n k f ∈ linearScores n ↔ projected n k ≤ LinearMap.ker (score f) := by
  rw [linearScores_ker]
  constructor
  · intro h
    rintro _ ⟨v,hv,rfl⟩
    rw [← chrom_order] at hv
    obtain ⟨⟨w,rfl⟩,he⟩ := hv
    rw [LinearMap.mem_ker,LinearMap.comp_apply,score_project,← total_lin]
    exact h _ he
  intro h v hv
  have e : inc ℚ n v ∈ Jord ℚ n := by
    rw [← chrom_order]
    exact ⟨⟨v,rfl⟩,hv⟩
  rw [total_lin,← score_project]
  exact h ⟨_,e,rfl⟩

end Subtree
end Six
