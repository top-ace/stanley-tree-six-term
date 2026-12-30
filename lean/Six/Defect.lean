module
public import Six.Residue

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin

/-! The only relations imposed on the rooted quotient here are the
six-term relations tested against all possible exterior factors. -/
abbrev Rq := Ctx (J Z2)
abbrev out := Forest Z2 ⧸ J Z2
abbrev r := q (J Z2)
abbrev op := hop (J Z2)
abbrev trace := τ (J Z2)

instance rq_ne : Nontrivial Rq := by
  refine ⟨1,0,fun e => ?_⟩
  have h1 : q (J Z2) 1 = 0 := by rw [map_one]; exact e
  have he := LinearMap.mem_ker.mp (J_ker (ctx_π _ ((q_zero _).mp h1)))
  rw [U_π,map_one,close_one] at he
  exact MvPolynomial.X_ne_zero _ he

instance rq_char : CharP Rq 2 := CharP.of_ringHom_of_ne_zero (algebraMap Z2 Rq) 2 (by decide)

theorem op_law : Harvest.Six op := hop_six _ le_rfl

theorem tr_forget : Harvest.Forget op trace where
  zero := map_zero _
  char := add_same
  cancel := fun _ _ _ h => add_right_cancel h
  add := map_add _
  adj := τ_adj _

def σ : A →ₐ[Z2] Rq := r.comp (raw Z2)

@[simp] theorem σ_u (i : ℕ) : σ (u (i+1)) = op (σ (u i)) := by
  rw [σ,AlgHom.comp_apply,AlgHom.comp_apply,raw_next]; rfl

theorem σ_s : σ (u 0) = r (Six.s Z2) := by
  rw [σ,AlgHom.comp_apply,raw_var,Harvest.iter]

def N : Ideal Rq := Ideal.span (Set.range (fun p : Rq × Rq => Harvest.Q op p.1 p.2))

theorem Q_mem (a b : Rq) : Harvest.Q op a b ∈ N := Ideal.subset_span ⟨(a,b),rfl⟩

theorem op_N {x : Rq} (hx : x ∈ N) : op x ∈ N := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨a,b⟩,rfl⟩ := h
    rw [Harvest.balanced op_law]
    exact Q_mem _ _
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact N.add_mem h g
  | smul a b hb h =>
    rw [smul_eq_mul,Harvest.leib op]
    exact N.add_mem (N.add_mem (N.mul_mem_left _ h) (N.mul_mem_right _ hb)) (Q_mem _ _)

theorem N_kill {x : Rq} (hx : x ∈ N) (a b : Rq) : x * Harvest.B op a b = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨c,d⟩,rfl⟩ := h
    exact Harvest.qTimesB op_law c d a b
  | zero => exact zero_mul _
  | add _ _ _ _ h g => rw [add_mul,h,g,add_zero]
  | smul c d _ h => rw [smul_eq_mul,mul_assoc,h,mul_zero]

theorem B_add (a b c : Rq) :
    Harvest.B op (a+b) c = Harvest.B op a c + Harvest.B op b c := by
  simp only [Harvest.B,map_add]; ring

theorem B_swap {T : Type} [CommRing T] [CharP T 2] (f : T → T) (a b : T) :
    Harvest.B f a b = Harvest.B f b a := by
  rw [Harvest.B,Harvest.B,CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm]

theorem B_kill {x : Rq} (hx : x ∈ N) (a : Rq) : Harvest.B op x a = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨c,d⟩,rfl⟩ := h
    exact Harvest.bOnQ op_law c d a
  | zero => simp [Harvest.B]
  | add _ _ _ _ h g => rw [B_add,h,g,add_zero]
  | smul c d hd h =>
    rw [smul_eq_mul,Harvest.biderivation op_law,h,N_kill hd,mul_zero,add_zero]

theorem σ_error (a : A) : op (σ a) - σ (D a) ∈ N := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.C_eq_smul_one,op]
  | add a b h g => rw [map_add,map_add,map_add,map_add,add_sub_add_comm]; exact N.add_mem h g
  | mul_X a i h =>
    change op (σ (a*u i)) - σ (D (a*u i)) ∈ N
    rw [map_mul σ,prodD,D_u,map_add σ,map_mul σ,map_mul σ,σ_u,Harvest.leib op]
    convert N.add_mem (N.mul_mem_left (σ (u i)) h) (Q_mem (σ a) (σ (u i))) using 1
    ring

theorem approx (a : Root Z2) : r a - σ (rho a) ∈ N := by
  have mult (a b : Root Z2) (ha : r a - σ (rho a) ∈ N) (hb : r b - σ (rho b) ∈ N) :
      r (a*b) - σ (rho (a*b)) ∈ N := by
    rw [map_mul,map_mul,map_mul]
    convert N.add_mem (N.mul_mem_right (r b) ha) (N.mul_mem_left (σ (rho a)) hb) using 1
    ring
  have step (a : Root Z2) (ha : r a - σ (rho a) ∈ N) :
      r (M Z2 a) - σ (rho (M Z2 a)) ∈ N := by
    have hh := N.add_mem (op_N ha) (σ_error (rho a))
    rw [map_sub,sub_add_sub_cancel] at hh
    have hs : r (Six.s Z2) - σ (rho (Six.s Z2)) ∈ N := by rw [rho_s,σ_s,sub_self]; simp
    rw [M_def,map_add,map_add,map_add,add_sub_add_comm,rho_h]
    exact N.add_mem hh (mult _ _ hs ha)
  induction a using root_ind with
  | basis a =>
    induction a using branches_induction with
    | one => simp
    | step a b ha hb => rw [map_mul,← M_rt]; exact mult _ _ ha (step _ hb)
  | add _ _ h g => rw [map_add,map_add,map_add,add_sub_add_comm]; exact N.add_mem h g
  | smul c a h =>
    rw [map_smul,map_smul,map_smul,← smul_sub]
    exact (N.restrictScalars Z2).smul_mem c h

theorem B_reduce (a : Root Z2) (b : Rq) :
    Harvest.B op (r a) b = Harvest.B op (σ (rho a)) b := by
  have e := B_kill (approx a) b
  apply sub_eq_zero.mp
  simp only [Harvest.B,map_sub] at e ⊢
  convert e using 1
  ring

theorem reduce_extra (a b c : Root Z2) :
    r (c * B a b) = σ (rho c) * Harvest.B op (σ (rho a)) (σ (rho b)) := by
  have e : r (B a b) = Harvest.B op (r a) (r b) := by
    simp only [B,map_sub,map_mul]; rfl
  rw [map_mul,e,B_reduce,B_swap op,B_reduce,B_swap op]
  exact sub_eq_zero.mp (by rw [← sub_mul]; exact N_kill (approx c) _ _)

end Bin
end Six
