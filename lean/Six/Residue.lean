module
public import Six.Binary

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin

abbrev Res := A ⧸ DA

theorem reroot_change (a b : Root Z2) :
    rho (a * M Z2 b) - rho (b * M Z2 a) = D (rho a * rho b) := by
  rw [M_def,M_def,map_mul,map_mul,map_add,map_add,map_mul,map_mul,rho_h,rho_h,
    prodD,CharTwo.sub_eq_add]
  have h : rho a * (rho (Six.s Z2) * rho b) + rho b * (rho (Six.s Z2) * rho a) = 0 := by
    rw [show rho a * (rho (Six.s Z2) * rho b) = rho b * (rho (Six.s Z2) * rho a) by ring]
    exact CharTwo.add_self_eq_zero _
  rw [mul_add,mul_add,add_add_add_comm,h,add_zero,add_comm,mul_comm (rho b)]

theorem descend_rho :
    ∃ g : Forest Z2 →ₗ[Z2] Res, ∀ x, g (π Z2 x) = DA.mkQ (rho x) := by
  apply descend (DA.mkQ.comp rho.toLinearMap)
  intro a b
  change DA.mkQ (rho _) = DA.mkQ (rho _)
  rw [← sub_eq_zero,← map_sub,reroot_change,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨_,rfl⟩

def obs : Forest Z2 →ₗ[Z2] Res := descend_rho.choose

@[simp] theorem obs_π (a : Root Z2) : obs (π Z2 a) = DA.mkQ (rho a) :=
  descend_rho.choose_spec _

theorem obs_root (a : RTree) :
    obs (basisT Z2 (forgetT a)) = DA.mkQ (value bud a) := by
  rw [← π_rt,obs_π,rho_rt]

theorem obs_graph {V : Type} [Fintype V] {G : SimpleGraph V} (hg : G.IsTree) (r : V) :
    obs (basisT Z2 (ofGraph hg)) = DA.mkQ (value bud (rooted hg r)) := by
  rw [ofGraph_eq hg (represents_rooted hg r),obs_root]

theorem root_independent {V : Type} [Fintype V] {G : SimpleGraph V} (hg : G.IsTree) (r t : V) :
    value bud (rooted hg r) - value bud (rooted hg t) ∈ DA := by
  rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,← obs_graph,← obs_graph,sub_self]

@[simp] theorem rho_H (a b : Root Z2) : rho (H a b) = 0 := by
  simp only [H,map_add,map_sub,map_mul,rho_h]
  rw [D_six.law]; ring

@[simp] theorem rho_B (a b : Root Z2) : rho (B a b) = Harvest.B D (rho a) (rho b) := by
  simp only [B,Harvest.B,map_sub,map_mul,rho_h]

theorem obs_six (a b c : Root Z2) : obs (six a b c) = 0 := by
  rw [six_eq,obs_π,map_mul,rho_H,mul_zero,map_zero]

theorem obs_extra (a b c : Root Z2) :
    obs (extra a b c) = DA.mkQ (rho c * Harvest.B D (rho a) (rho b)) := by
  rw [extra,obs_π,map_mul,rho_B]

theorem J_obs : J Z2 ≤ LinearMap.ker obs :=
  family_le fun _ _ _ _ => LinearMap.mem_ker.mpr (obs_six _ _ _)

def raw (k : Type) [CommRing k] : Mark k →ₐ[k] Root k :=
  MvPolynomial.aeval (fun i => Harvest.iter (Six.h k) i (Six.s k))

@[simp] theorem raw_var {k : Type} [CommRing k] (i : ℕ) :
    raw k (mark k i) = Harvest.iter (Six.h k) i (Six.s k) :=
  MvPolynomial.aeval_X _ _

theorem raw_next {k : Type} [CommRing k] (i : ℕ) :
    raw k (mark k (i+1)) = Six.h k (raw k (mark k i)) := by
  rw [raw_var,raw_var,Harvest.iter]

theorem raw_var_weight {k : Type} [CommRing k] (i : ℕ) :
    raw k (mark k i) ∈ rootGrade k (i+1) := by
  induction i with
  | zero => rw [raw_var,Harvest.iter]; exact rg_s
  | succ i ih => rw [raw_next]; exact rg_h ih

theorem raw_mono_weight {k : Type} [CommRing k] (m : Exps) (r : k) :
    raw k (MvPolynomial.monomial m r) ∈ rootGrade k (mass m) := by
  induction m using exp_ind with
  | zero =>
    rw [map_zero,MvPolynomial.monomial_zero',MvPolynomial.C_eq_smul_one,map_smul,map_one]
    exact Submodule.smul_mem _ _ rg_one
  | step m i ih =>
    rw [mon_step,map_mul,map_add,mass_unit]
    exact rg_mul ih (raw_var_weight i)

theorem raw_weight {k : Type} [CommRing k] {a : Mark k} {n : ℕ} (ha : a ∈ W k n) :
    raw k a ∈ rootGrade k n := by
  refine w_ind (P := fun f => raw k f ∈ rootGrade k n) ha (by simp) ?_ ?_
  · intro x y _ _ h g; rw [map_add]; exact Submodule.add_mem _ h g
  intro d r h; rw [← h]; exact raw_mono_weight d r

@[simp] theorem rho_raw (a : A) : rho (raw Z2 a) = a := by
  have e : rho.comp (raw Z2) = AlgHom.id Z2 A := by
    apply MvPolynomial.algHom_ext
    intro i
    change rho (raw Z2 (u i)) = u i
    induction i with
    | zero => rw [raw_var,Harvest.iter,rho_s]
    | succ i h => rw [raw_next,rho_h,h,D_u]
  exact DFunLike.congr_fun e a

end Bin
end Six
