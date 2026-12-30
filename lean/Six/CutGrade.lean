module
public import Six.Weights

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Homogeneous cut spaces. One linear projection per order. -/
open StanleyM3.Cuts Polynomial
variable {k : Type} [CommRing k] {n : ℕ}

theorem w_graphCut {V : Type} [Fintype V] (T : SimpleGraph V) :
    graphCut k T ∈ W k (Fintype.card V) := by
  refine Submodule.sum_mem _ fun S _ => ?_
  let G := T.deleteEdges (↑S : Set (Sym2 V))
  rw [← size_blocks G,closedMon]
  apply MvPolynomial.IsWeightedHomogeneous.prod
  intro d hd
  obtain ⟨a,rfl⟩ := mem_blocks.mp hd
  have he := w_var (k := k) ((block G a).card - 1)
  rw [Nat.sub_add_cancel (block_size_pos G a)] at he
  exact he

theorem w_cut (x : Tree) : cut k x ∈ W k x.order := by
  rw [cut_rep]
  simpa only [Fintype.card_fin] using w_graphCut (k := k) (rep x)

theorem w_shift_pow {d : Mark k} (hd : d ∈ W k 1) (i j : ℕ) :
    close k ((X+C d)^i * X^j) ∈ W k (i+j+1) := by
  induction i generalizing j with
  | zero =>
    rw [pow_zero,one_mul,zero_add,close_X_pow]
    exact w_var _
  | succ i ih =>
    rw [pow_succ,mul_add,add_mul,map_add,mul_assoc _ X,← pow_succ',
      mul_comm _ (C d),mul_assoc (C d),close_mul_C]
    apply Submodule.add_mem
    · rw [Nat.succ_add]; exact ih _
    convert w_mul hd (ih j) using 2;omega

theorem w_shift_mono {d : Mark k} (hd : d ∈ W k 1) (m : Exps) (a : k) :
    sh d (MvPolynomial.monomial m a) ∈ W k (mass m) := by
  induction m using exp_ind with
  | zero =>
    rw [map_zero,MvPolynomial.monomial_zero',MvPolynomial.C_eq_smul_one,map_smul,map_one]
    exact (W k 0).smul_mem a w_one
  | step m i ih =>
    rw [mon_step,map_mul,sh_var,map_add,mass_unit]
    exact w_mul ih (by simpa using w_shift_pow hd i 0)

theorem w_shift {a d : Mark k} (hd : d ∈ W k 1) (ha : a ∈ W k n) :
    sh d a ∈ W k n := by
  refine w_ind (P := fun p => sh d p ∈ W k n) ha (by simp) ?_ ?_
  · intro p q _ _ h g; rw [map_add]; exact Submodule.add_mem _ h g
  intro m r he; rw [← he]; exact w_shift_mono hd m r

theorem closedShift_w {a : Mark k} (ha : a ∈ W k n) : closedShift k a ∈ W k n :=
  w_shift (Submodule.neg_mem _ (w_var 0)) ha

theorem closedShift_inv_w {a : Mark k} (ha : a ∈ W k n) : (closedShift k).symm a ∈ W k n :=
  w_shift (w_var 0) ha

def Y (k : Type) [CommRing k] : Forest k →ₗ[k] Mark k :=
  (closedShift k).toLinearMap.comp (U k)

theorem Y_def (v : Forest k) : Y k v = closedShift k (U k v) := rfl
theorem Y_π (a : Root k) : Y k (π k a) = close k (G k a) := (close_G _).symm

theorem w_Y_basis (x : Tree) : Y k (basisT k x) ∈ W k x.order := by
  rw [Y_def,U_basis]; exact closedShift_w (w_cut _)

theorem U_project (v : Forest k) (n : ℕ) :
    U k (project k n v) = layerP k n (U k v) := by
  induction v using treeVec_ind with
  | basis x => rw [project_basis,U_basis,layer_eq (w_cut x)]; split <;> simp
  | add _ _ h g => simp only [map_add,h,g]
  | smul r _ h => simp only [map_smul,h]

theorem Y_project (v : Forest k) (n : ℕ) :
    Y k (project k n v) = layerP k n (Y k v) := by
  induction v using treeVec_ind with
  | basis x => rw [project_basis,layer_eq (w_Y_basis x)]; split <;> simp
  | add _ _ h g => simp only [map_add,h,g]
  | smul r _ h => simp only [map_smul,h]

theorem w_U {v : Forest k} (hv : v ∈ grade k n) : U k v ∈ W k n := by
  have h := w_layer n (U k v)
  rwa [← U_project,grade_iff.mp hv] at h

theorem w_Y {v : Forest k} (hv : v ∈ grade k n) : Y k v ∈ W k n :=
  closedShift_w (w_U hv)

end Six
