module
public import Six.PathScores

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open Module Finset
variable {k n : ℕ} {f : Scores k}

@[simp] theorem fork_order (q r : ℕ) : (forkArm q r).order = q+r+2 := by
  rw [forkArm,order_forgetT,order_eq,wt_mul,wt_star,wt_parent]
  have e : (stem r).order = r+1 := chain_order r
  rw [e]; omega

theorem fork_leaves (q r : ℕ) :
    leaves (forkArm q r) = if q=0 then 2 else q+1 := by
  cases q with
  | zero => rw [fork_zero,chain_leaves];rfl
  | succ q => rw [fork_succ,broom_leaves,ite_eq_right (Nat.succ_ne_zero _)]

theorem vanish_two (hk : 3 ≤ k) (hkn : k < n) (h : total n k f = 0) (hf : leafOnly f)
    (x : Types k) (hx : leaves x.val = 2) : f x = 0 := by
  have e := vanish_chain f h hk hkn (k-1)
  rw [chain_score f hk,show k-1+2-k=1 by omega,one_smul] at e
  let y : Types k := ⟨chain (k-1),by rw [chain_order];omega⟩
  have hy : leaves y.val = 2 := by
    change leaves (chain (k-1)) = 2
    rw [show k-1=k-2+1 by omega,chain_leaves]
  exact (hf x y (hx.trans hy.symm)).trans ((score_type f y).symm.trans e)

theorem vanish_broom (hk : 3 ≤ k) (hkn : k < n) (h : total n k f = 0)
    (b : ℕ) (hp : 0 < b) (hb : b+3 ≤ k)
    (ih : ∀ x : Types k, leaves x.val < b+2 → f x = 0) :
    score f (basisT ℚ (broom (k-b-3) b)) = 0 := by
  let p := n-b-3
  have e := zero_at f h (broom p b) (by rw [broom_order];unfold p;omega)
  have hs : (forgetT (stick^(b+1))).order < k := by rw [order_forgetT,order_eq,wt_star];omega
  rw [S_broom,map_add,map_add,shorter _ _ hs,vanish_chain _ h hk hkn,
    zero_add,zero_add,map_sum] at e
  rw [Finset.sum_eq_single_of_mem (b+1) (Finset.mem_range.mpr (by omega))] at e
  · rw [Nat.choose_self,one_smul,map_sum,Finset.sum_eq_single_of_mem (k-b-3)
      (Finset.mem_range.mpr (by unfold p;omega)),fork_succ] at e
    · exact e
    intro j _ hj
    exact score_off _ _ (by rw [fork_order];omega)
  intro q hq hne
  rw [map_nsmul,map_sum]
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [score_basis]
  split
  · apply ih
    change leaves (forkArm q j) < b+2
    have := Finset.mem_range.mp hq
    rw [fork_leaves]; split <;> omega
  rfl

theorem vanishing (hk : 3 ≤ k) (hkn : k < n) (h : total n k f = 0) : f = 0 := by
  have hf : leafOnly f := (classification hk hkn f).mp (by rw [h];exact Submodule.zero_mem _)
  funext x
  change f x = 0
  generalize hq : leaves x.val = q
  induction q using Nat.strong_induction_on generalizing x with
  | ind q ih =>
    have hb := leaf_bounds (u := x.val) (by rw [x.property];exact hk)
    rw [x.property,hq] at hb
    by_cases he : q=2
    · exact vanish_two hk hkn h hf x (hq.trans he)
    let b := q-2
    have ht : b+2=q := by dsimp [b];omega
    have hz := vanish_broom hk hkn h b (by omega) (by omega)
      (fun y hy => ih _ (by rw [← ht];exact hy) y rfl)
    let y : Types k := ⟨broom (k-b-3) b,by rw [broom_order];omega⟩
    have hy : leaves x.val = leaves y.val := hq.trans (ht.symm.trans (broom_leaves _ _).symm)
    exact (hf x y hy).trans ((score_type f y).symm.trans hz)

/-- All shape columns are independent, even those not linearly readable. -/
theorem total_injective (hk : 3 ≤ k) (hkn : k ≤ n) : Function.Injective (total n k) := by
  rcases hkn.eq_or_lt with rfl|h
  · intro f g h; rwa [total_full,total_full] at h
  exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun _ => vanishing hk h))

theorem project_surjective (hk : 3 ≤ k) (hkn : k ≤ n) : Function.Surjective (projectSub n k) := by
  apply LinearMap.dualMap_injective_iff.mp
  intro g h e
  apply (lin k).symm.injective
  apply total_injective hk hkn
  simp only [total,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,e]

def leafSlot (hk : 3 ≤ k) (x : Types k) : Fin (k-2) :=
  ⟨leaves x.val-2, by
    have h := leaf_bounds (u := x.val) (by rw [x.property];exact hk)
    rw [x.property] at h;omega⟩

def exampleTree (hk : 3 ≤ k) (i : Fin (k-2)) : Types k :=
  ⟨broom (k-i.val-3) i.val,by rw [broom_order];omega⟩

theorem slot_example (hk : 3 ≤ k) (i : Fin (k-2)) :
    leafSlot hk (exampleTree hk i) = i := by
  apply Fin.ext; simp [leafSlot,exampleTree]

def leafMap (hk : 3 ≤ k) : (Fin (k-2) → ℚ) →ₗ[ℚ] Scores k :=
  LinearMap.pi fun x => LinearMap.proj (leafSlot hk x)

theorem leafMap_inj (hk : 3 ≤ k) : Function.Injective (leafMap hk) := by
  intro x y h
  funext i
  have e : x (leafSlot hk (exampleTree hk i)) = y (leafSlot hk (exampleTree hk i)) :=
    congrFun h _
  rwa [slot_example] at e

theorem leafMap_iff (hk : 3 ≤ k) (f : Scores k) :
    f ∈ LinearMap.range (leafMap hk) ↔ leafOnly f := by
  constructor
  · rintro ⟨g,rfl⟩ x y h
    exact congrArg g (Fin.ext (congrArg (· - 2) h) : leafSlot hk x = leafSlot hk y)
  intro h
  refine ⟨fun i => f (exampleTree hk i),?_⟩
  funext x
  apply h (exampleTree hk (leafSlot hk x)) x
  have he := (leaf_bounds (u := x.val) (by rw [x.property];exact hk)).1
  change leaves (broom _ _) = _
  rw [broom_leaves]
  exact Nat.sub_add_cancel he

theorem stat_range (hk : 3 ≤ k) (hkn : k < n) :
    linearStatistics n k = LinearMap.range ((total n k).comp (leafMap hk)) := by
  apply le_antisymm
  · rintro _ ⟨⟨f,rfl⟩,h⟩
    obtain ⟨g,rfl⟩ := (leafMap_iff hk f).mpr ((classification hk hkn _).mp h)
    exact ⟨g,rfl⟩
  rintro _ ⟨g,rfl⟩
  exact ⟨⟨_,rfl⟩,(classification hk hkn _).mpr ((leafMap_iff hk _).mp ⟨g,rfl⟩)⟩

theorem stat_dimension (hk : 3 ≤ k) (hkn : k < n) :
    finrank ℚ (linearStatistics n k) = k-2 := by
  have h : Function.Injective ((total n k).comp (leafMap hk)) :=
    (total_injective hk hkn.le).comp (leafMap_inj hk)
  rw [stat_range hk hkn,LinearMap.finrank_range_of_inj h,finrank_pi,Fintype.card_fin]

end Subtree
end Six
