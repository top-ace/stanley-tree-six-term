module
public import Six.Moves

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open Module
abbrev Fn := A → A → A → V

def P : End ℚ Fn where
  toFun f a b c := f a (op b) c - f (op a) b c - f a b (op c)
  map_add' := by intro f g; funext a b c; simp only [Pi.add_apply]; abel
  map_smul' := by intro r f; funext a b c; simp only [Pi.smul_apply,smul_sub,RingHom.id_apply]

def liftE : End ℚ Fn where
  toFun f a b c := f (E a) (E b) (E c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def liftS : End ℚ Fn where
  toFun f a b c := S (f a b c)
  map_add' := by intro f g; funext a b c; exact map_add S _ _
  map_smul' := by intro r f; funext a b c; exact map_smul S r _

theorem P_apply (f : Fn) (a b c : A) :
    P f a b c = f a (op b) c - f (op a) b c - f a b (op c) := rfl

theorem liftE_apply (f : Fn) (a b c : A) : liftE f a b c = f (E a) (E b) (E c) := rfl

theorem move_tri : Tri move :=
  ⟨fun _ _ _ _ => move_add₁ ..,move_sm₁,fun _ _ _ _ => move_add₂ ..,move_sm₂,
    move_add₃,move_sm₃⟩

theorem P_move : P move = six := by funext a b c; exact move_P .. 

theorem S_P (f : Fn) : liftS (P f) = P (liftS f) := by
  funext a b c
  change S (P f a b c) = S _ - S _ - S _
  rw [P_apply,map_sub,map_sub]

theorem S_first : liftS (P move) = P (liftE move) := by
  rw [S_P]
  funext a b c
  change S (move a (op b) c) - S (move (op a) b c) - S (move a b (op c)) = _
  rw [P_apply,liftE_apply,liftE_apply,liftE_apply,S_move,S_move,S_move,
    eps_h,eps_h,zero_smul,zero_smul,err_adj,err_adj]
  abel

theorem tri_P {f : Fn} (h : Tri f) : Tri (P f) := by
  constructor <;> intros <;> simp only [P_apply,map_add,map_smul,h.add₁,h.add₂,h.add₃,
    h.sc₁,h.sc₂,h.sc₃,smul_sub] <;> abel

theorem tri_add {f g : Fn} (h : Tri f) (l : Tri g) : Tri (f+g) := by
  constructor <;> intros <;> simp only [Pi.add_apply,h.add₁,h.add₂,h.add₃,h.sc₁,h.sc₂,h.sc₃,
    l.add₁,l.add₂,l.add₃,l.sc₁,l.sc₂,l.sc₃,smul_add] <;> abel

theorem tri_power {f : Fn} (h : Tri f) (r : ℕ) : Tri ((P^r) f) := by
  induction r with
  | zero => simpa
  | succ r ih => rw [pow_succ',mul_apply_eq_comp]; exact tri_P ih

theorem tri_shift {f : Fn} (h : Tri f) (r : ℕ) : Tri (((P+1)^r) f) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,LinearMap.add_apply,one_apply_eq_self]; exact tri_add (tri_P ih) ih

theorem commutation {f : Fn} (h : Tri f) : P (liftE f) = liftE ((P+1) f) := by
  have h₁ (a b c x) : f (a-x) b c = f a b c - f x b c := by
    rw [eq_sub_iff_add_eq,← h.add₁,sub_add_cancel]
  have h₂ (a b c x) : f a (b-x) c = f a b c - f a x c := by
    rw [eq_sub_iff_add_eq,← h.add₂,sub_add_cancel]
  have h₃ (a b c x) : f a b (c-x) = f a b c - f a b x := by
    rw [eq_sub_iff_add_eq,← h.add₃,sub_add_cancel]
  funext a b c
  simp only [P_apply,liftE_apply,E_h,h₁,h₂,h₃,LinearMap.add_apply,one_apply_eq_self,Pi.add_apply]
  abel

theorem commute_power {f : Fn} (h : Tri f) (r : ℕ) :
    (P^r) (liftE f) = liftE (((P+1)^r) f) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',pow_succ' (P+1),mul_apply_eq_comp,mul_apply_eq_comp,ih,commutation (tri_shift h r)]

theorem S_power (r : ℕ) : liftS ((P^(r+1)) move) = (P^(r+1)) (liftE move) := by
  induction r with
  | zero => simpa using S_first
  | succ r ih => rw [pow_succ' P (r+1), mul_apply_eq_comp, S_P, ih, mul_apply_eq_comp]

theorem shift_sum (r : ℕ) (f : Fn) :
    ((P+1)^r) f = ∑ j ∈ Finset.range (r+1), (r.choose j : ℚ) • (P^j) f := by
  rw [(Commute.one_right P).add_pow,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_pow,mul_one,← nsmul_eq_mul',LinearMap.smul_apply,Nat.cast_smul_eq_nsmul]

theorem projection_identity (r : ℕ) (a b c : A) :
    S ((P^(r+1)) move a b c) =
    ∑ j ∈ Finset.range (r+2), ((r+1).choose j : ℚ) • (P^j) move (E a) (E b) (E c) := by
  change liftS ((P^(r+1)) move) a b c = _
  rw [S_power,commute_power move_tri,liftE_apply,shift_sum]
  simp only [Finset.sum_apply,Pi.smul_apply]

end Subtree
end Six
