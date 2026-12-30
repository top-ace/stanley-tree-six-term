module
public import Six.Semigroup

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin

theorem deriv_congr {p q : A} (h : sem p = sem q) : sem (D p) = sem (D q) := by
  rw [sem_diff,← map_sub]
  exact (D_ideal (sem_diff.mp h)).1

theorem trace_congr {p q : A} (h : sem p = sem q) :
    trace (σ (D p)) = trace (σ (D q)) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,← map_sub]
  exact trace_DI (sem_diff.mp h)

theorem Dpow (x : A) (i : ℕ) :
    D (x^i) = if i%2 = 1 then x^(i-1) * D x else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,prodD,ih,Nat.add_sub_cancel]
    by_cases h : i%2 = 1
    · rw [ite_eq_left h, ite_eq_right (show (i+1)%2 ≠ 1 by omega),
        mul_right_comm,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ i),CharTwo.add_self_eq_zero]
    rw [ite_eq_right h, ite_eq_left (by omega : (i+1)%2 = 1),zero_mul,zero_add]

def diffT (a b c : ℕ) : Table :=
  (if a%2 = 1 then t (a-1) (b+1) c else 0) + (if b%2 = 1 then t a b (c+1) else 0)

theorem sem_D_liftT (a b c : ℕ) (h : valid b c) :
    sem (D (liftT a b c)) = diffT a b c := by
  have su : sem (u 1) = t 0 1 0 := sem_next 0
  have sv : sem (u 2) = t 0 1 1 := sem_next 1
  cases b with
  | zero =>
    rw [liftT_zero,Dpow,diffT,h rfl,D_u]
    split <;> simp [su,t_pow,t_mul]
  | succ b =>
    rw [liftT_succ,prodD,prodD, Dpow,Dpow,D_u,D_u,D_u,add_mul,map_add,map_add,
      map_mul sem,map_mul sem,map_mul sem,map_mul sem,map_mul sem,map_pow sem,
      map_pow sem,sem_first,su,sem_next (c+1),sem_next c]
    have ea : sem (if a%2 = 1 then u 0 ^ (a-1) * u (0+1) else 0) =
        if a%2 = 1 then t (a-1) 1 0 else 0 := by
      split <;> simp [su,t_pow,t_mul]
    have eb : sem (if b%2 = 1 then u 1 ^ (b-1) * u (1+1) else 0) =
        if b%2 = 1 then t 0 b 1 else 0 := by
      split
      · simp [su,sv,t_pow,t_mul,Nat.sub_add_cancel (by omega : 1 ≤ b)]
      simp
    rw [ea,eb,diffT]
    by_cases hb : b%2 = 1
    · rw [ite_eq_left hb,ite_eq_right (show (b+1)%2 ≠ 1 by omega)]
      rw [map_mul sem,map_pow sem,map_pow sem,sem_first,su,add_assoc]
      split <;> simp [t_mul,t_pow,Nat.add_comm,add_same]
    rw [ite_eq_right hb,ite_eq_left (by omega : (b+1)%2=1)]
    split <;> simp [t_mul,t_pow,Nat.add_comm]

/-- Choose a predecessor for each even first exponent with b positive.
If b=1 and c is positive, the first predecessor would be inadmissible. -/
def prior (a b c : ℕ) : A :=
  if a%2 = 0 ∧ b ≠ 0 then
    if b = 1 ∧ c ≠ 0 then liftT a 1 (c-1) else liftT (a+1) (b-1) c
  else 0

def correction : Table →ₗ[Z2] A := onTable prior
@[simp] theorem correction_t (a b c : ℕ) : correction (t a b c) = prior a b c := onTable_t ..

theorem correct_odd (a b c : ℕ) (h : valid b c) (ha : a%2=1) :
    correction (diffT a b c) = liftT a b c := by
  rw [diffT,ite_eq_left ha,map_add,correction_t,prior,
    ite_eq_left (by omega : (a-1)%2=0 ∧ b+1≠0),
    ite_eq_right (by unfold valid at h;omega : ¬(b+1=1 ∧ c≠0)),Nat.sub_add_cancel (by omega : 1≤a),
    Nat.add_sub_cancel]
  split
  · rw [correction_t,prior,ite_eq_right (by omega : ¬(a%2=0 ∧ b≠0)),add_zero]
  rw [map_zero,add_zero]

theorem correct_even_even (a b c : ℕ) (ha : a%2=0) (hb : b%2=0) :
    correction (diffT a b c) = 0 := by simp [diffT,ha,hb]

theorem correct_even_one (a c : ℕ) (ha : a%2=0) :
    correction (diffT a 1 c) = liftT a 1 c := by simp [diffT,prior,ha]

theorem correct_even_odd (a b c : ℕ) (ha : a%2=0) (hb : b%2=0) (hp : 2 ≤ b) :
    correction (diffT a (b+1) c) = liftT (a+1) b (c+1) := by
  simp [diffT,prior,ha,show (b+1)%2=1 by omega,show b ≠ 0 by omega]

end Bin
end Six
