module
public import Six.Smith

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin
open Module

/-- Corollary 4.2 as an ambient splitting and a pair of compatible
integral bases. Row generators may repeat or be zero. The use of natAbs
removes the arbitrary signs of the chosen basis vectors. -/
theorem smith_factors (n : ℕ) (hn : 1 ≤ n) :
    ∃ (e : (Kord ℤ n × cutImage ℤ n) ≃ₗ[ℤ] grade ℤ n)
      (b : Basis (Fin (rk n)) ℤ (Kord ℤ n))
      (c : Basis (Fin (rk n)) ℤ (inK n)) (a : Fin (rk n) → ℤ),
      (∀ v, e (v,0) = kin n v) ∧
      (∀ i, (c i).val = a i • b i) ∧
      rk n + partitionNo n = treeCount n + (n-1) ∧
      (∀ i, (a i).natAbs = 1 ∨ (a i).natAbs = 2) ∧
      (Finset.univ.filter (fun i => (a i).natAbs = 1)).card = rk n - d n ∧
      (Finset.univ.filter (fun i => (a i).natAbs = 2)).card = d n := by
  obtain ⟨e,he⟩ := split_grade n
  let B := Module.finBasis ℤ (Kord ℤ n)
  exact ⟨e,Submodule.smithNormalFormTopBasis B (equal_rank n),
    Submodule.smithNormalFormBotBasis B (equal_rank n),diag n,he,
    Submodule.smithNormalFormBotBasis_def B (equal_rank n),rank_K_int n hn,
    diag_cases n,count_ones n hn,count_twos n hn⟩

/-- The index formula and its least nonzero order. -/
theorem index_theorem (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (LatticeQuot n ≃+ (Fin (d n) → Z2)) ∧
    Nat.card (LatticeQuot n) = 2 ^ d n ∧
    (d n = 0 ↔ n ≤ 9) ∧ d 1 = 0 ∧ d 10 = 2 ∧ (10 ≤ n → 0 < d n) ∧
    (2 ≤ n → (d n : ℤ) = (partitionNo (n-1) : ℤ) - partitionNo (n-2) +
      (if (n-2)%2=0 then (partitionNo ((n-2)/2) : ℤ) else 0) - 1 - ((n/2).choose 2 : ℤ)) :=
  ⟨⟨elementary n hn⟩,index_card n hn,d_vanish_iff n hn,d_one,d_ten,d_pos n,index_formula n⟩

end Bin
end Six
