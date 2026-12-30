module
public import Six.Classification

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open Finset
variable {k n : ℕ}

theorem score_off (f : Scores k) (a : Tree) (h : a.order ≠ k) :
    score f (basisT ℚ a) = 0 := by rw [score_basis,dite_eq_right h]

theorem shorter (f : Scores k) (a : Tree) (h : a.order < k) :
    score f (S (basisT ℚ a)) = 0 := by
  rw [S_basis,allSum,map_sum]
  refine Finset.sum_eq_zero fun s _ => score_off f _ ?_
  have e := Fintype.card_subtype_le (fun i => i ∈ s.val)
  change Fintype.card s.val ≤ Fintype.card (Fin a.order) at e
  rw [Fintype.card_fin] at e
  rw [sub_order];omega

def stem (p : ℕ) := tower p 1
def chain (p : ℕ) := forgetT (stem p)

@[simp] theorem stem_zero : stem 0 = 1 := rfl
theorem stem_succ (p : ℕ) : stem (p+1) = parent (stem p) := tower_succ ..
theorem stem_stick (p : ℕ) : stem (p+1) = tower p stick := (tower_add p 1 _)
@[simp] theorem chain_order (p : ℕ) : (chain p).order = p+1 := by simp [chain,stem,order_eq]

theorem chain_leaves (p : ℕ) : leaves (chain (p+1)) = 2 := by
  rw [chain,stem_stick,leaf_formula,tips_tower _ pos_stick,tips_stick,width_tower_stick]
  decide

theorem T_stem (m : ℕ) :
    T (point (stem m)) = ∑ j ∈ range (m+1), point (stem j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stem_succ,← M_rt,T_M,eps_rt,one_smul,ih,map_sum,Finset.sum_range_succ' (fun j => point (stem j)) (m+1)]
    simp only [stem_succ,M_rt,stem_zero,map_one]

theorem S_stem (m : ℕ) :
    S (basisT ℚ (chain (m+1))) = S (basisT ℚ (chain m)) + fgt (T (point (stem (m+1)))) := by
  rw [chain,chain,← π_rt,← π_rt,stem_succ,← M_rt,T_M,eps_rt,one_smul,map_add]
  have he := S_pair 1 (point (stem m))
  rw [one_mul,eps_rt,map_one eps,one_smul,one_smul,S_one,map_one T,one_mul] at he
  rw [he]
  abel

theorem root_chain_score (f : Scores k) (hk : 1 ≤ k) (m : ℕ) :
    score f (fgt (T (point (stem m)))) =
      if k ≤ m+1 then score f (basisT ℚ (chain (k-1))) else 0 := by
  rw [T_stem,map_sum,map_sum]
  simp only [π_rt]
  split
  · rw [Finset.sum_eq_single_of_mem (k-1) (Finset.mem_range.mpr (by omega))]
    · rfl
    intro j _ hj
    exact score_off f (chain j) (by rw [chain_order];omega)
  refine Finset.sum_eq_zero fun j hj => score_off f (chain j) ?_
  rw [chain_order]
  have := Finset.mem_range.mp hj
  omega

theorem chain_score (f : Scores k) (hk : 3 ≤ k) (m : ℕ) :
    score f (S (basisT ℚ (chain m))) =
    (m+2-k : ℕ) • score f (basisT ℚ (chain (k-1))) := by
  induction m with
  | zero =>
    rw [shorter f _ (by rw [chain_order]; omega),show 0+2-k=0 by omega,zero_smul]
  | succ m ih =>
    rw [S_stem,map_add,ih,root_chain_score f (by omega)]
    split
    · rw [show m+1+2-k=m+2-k+1 by omega,add_smul,one_smul]
    rw [show m+1+2-k=0 by omega,show m+2-k=0 by omega,zero_smul,add_zero]

theorem zero_at (f : Scores k) (h : total n k f = 0) (a : Tree) (ha : a.order = n) :
    score f (S (basisT ℚ a)) = 0 := by
  have e := total_basis f (⟨a,ha⟩ : Types n)
  rw [h] at e
  exact e.symm

theorem vanish_chain (f : Scores k) (h : total n k f = 0) (hk : 3 ≤ k) (hkn : k < n)
    (p : ℕ) : score f (S (basisT ℚ (chain p))) = 0 := by
  have e := zero_at f h (chain (n-1)) (by rw [chain_order];omega)
  rw [chain_score f hk,nsmul_eq_mul] at e
  have hn : ((n-1+2-k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n-1+2-k≠0)
  rw [chain_score f hk,(mul_eq_zero.mp e).resolve_left hn,smul_zero]

theorem T_short (j : ℕ) :
    T (point (stick^j)) = ∑ q ∈ range (j+1), j.choose q • point (stick^q) := by
  rw [map_pow,map_pow,point_stick,T_s,add_pow]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [one_pow,mul_one,← nsmul_eq_mul',map_pow,point_stick]

def forkArm (q r : ℕ) := forgetT (stick^q * parent (stem r))

@[simp] theorem fork_zero (r : ℕ) : forkArm 0 r = chain (r+1) := by
  rw [forkArm,pow_zero,one_mul,chain,stem_succ]
@[simp] theorem fork_succ (q r : ℕ) : forkArm (q+1) r = broom r q := by
  rw [forkArm,← stem_succ,stem_stick];rfl

theorem S_broom (p b : ℕ) :
    S (basisT ℚ (broom p b)) = S (basisT ℚ (forgetT (stick^(b+1)))) +
      S (basisT ℚ (chain p)) +
      ∑ q ∈ range (b+2), (b+1).choose q •
        ∑ j ∈ range (p+1), basisT ℚ (forkArm q j) := by
  rw [← fork_succ,forkArm,← π_rt,S_graft,π_rt,π_rt,T_short,T_stem,map_sum,Finset.sum_mul]
  simp only [map_sum,smul_mul_assoc,map_nsmul,Finset.mul_sum,M_rt,← map_mul,π_rt,
    forkArm,chain,Finset.sum_nsmul]

end Subtree
end Six
