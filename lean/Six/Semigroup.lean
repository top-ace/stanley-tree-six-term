module
public import Six.Hankel

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin
abbrev Triple := ℕ × ℕ × ℕ
abbrev Table := AddMonoidAlgebra Z2 Triple
def t (a b c : ℕ) : Table := AddMonoidAlgebra.single (a,b,c) 1

theorem t_mul (a b c d e f : ℕ) : t a b c * t d e f = t (a+d) (b+e) (c+f) := by
  rw [t,t,AddMonoidAlgebra.single_mul_single,one_mul]; rfl

@[simp] theorem t_unit : t 0 0 0 = 1 := rfl

theorem t_pow (a b c n : ℕ) : t a b c ^ n = t (n*a) (n*b) (n*c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,t_mul,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]

def onTable {V : Type} [AddCommGroup V] [Module Z2 V] (f : ℕ → ℕ → ℕ → V) :
    Table →ₗ[Z2] V :=
  (AddMonoidAlgebra.basis Triple Z2).constr Z2 fun l => f l.1 l.2.1 l.2.2

@[simp] theorem onTable_t {V : Type} [AddCommGroup V] [Module Z2 V]
    (f : ℕ → ℕ → ℕ → V) (a b c : ℕ) : onTable f (t a b c) = f a b c := by
  rw [onTable,t,← AddMonoidAlgebra.basis_apply,Module.Basis.constr_basis]

def sem : A →ₐ[Z2] Table :=
  MvPolynomial.aeval fun i => if i = 0 then t 1 0 0 else t 0 1 (i-1)

@[simp] theorem sem_first : sem (u 0) = t 1 0 0 := by simp [sem,u,mark]
@[simp] theorem sem_next (i : ℕ) : sem (u (i+1)) = t 0 1 i := by simp [sem,u,mark]

theorem sem_minor (i j : ℕ) : sem (minor i j) = 0 := by
  rw [minor_def,map_sub,map_mul,map_mul,sem_next,sem_next (j+1),sem_next,sem_next (i+1),
    t_mul,t_mul, show i+(j+1) = j+(i+1) by omega, sub_self]

theorem sem_I {x : A} (hx : x ∈ I) : sem x = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨⟨a,b⟩,rfl⟩ := h; exact sem_minor a b
  | zero => simp
  | add _ _ _ _ h g => rw [map_add,h,g,zero_add]
  | smul _ _ _ h => rw [smul_eq_mul,map_mul,h,mul_zero]

/-- Concentrate the excess weight in the last factor. -/
def liftT (a b c : ℕ) : A :=
  if b = 0 then u 0 ^ a else u 0 ^ a * u 1 ^ (b-1) * u (c+1)

@[simp] theorem liftT_zero (a c : ℕ) : liftT a 0 c = u 0 ^ a := by simp [liftT]
@[simp] theorem liftT_succ (a b c : ℕ) :
    liftT a (b+1) c = u 0 ^ a * u 1 ^ b * u (c+1) := by simp [liftT]

def valid (b c : ℕ) := b = 0 → c = 0

theorem sem_liftT (a b c : ℕ) (h : valid b c) : sem (liftT a b c) = t a b c := by
  cases b with
  | zero => simp [h rfl,t_pow]
  | succ b => simp [t_pow,t_mul,show sem (u 1) = t 0 1 0 from sem_next 0]

theorem liftT_weight (a b c : ℕ) (h : valid b c) :
    liftT a b c ∈ W Z2 (a+2*b+c) := by
  cases b with
  | zero => rw [liftT_zero,h rfl]; simpa using w_pow (w_var (k := Z2) 0) a
  | succ b =>
    rw [liftT_succ]
    convert w_mul (w_mul (w_pow (w_var (k := Z2) 0) a) (w_pow (w_var 1) b))
      (w_var (c+1)) using 2; omega

theorem concentrate (i j : ℕ) : u (i+1)*u (j+1) - u 1*u (i+j+1) ∈ I := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have e := minor_I j i
    rw [minor_def] at e
    convert I.add_mem e (ih (j+1)) using 1
    rw [show i.succ+j+1=i+(j+1)+1 by omega]
    simp only [Nat.add_assoc]
    ring

theorem liftT_mul_zero (a b c : ℕ) : liftT a b c * u 0 = liftT (a+1) b c := by
  cases b <;> simp only [liftT_zero,liftT_succ,pow_succ]; ring

theorem liftT_mul_succ (a b c i : ℕ) (hv : valid b c) :
    liftT a b c * u (i+1) - liftT a (b+1) (c+i) ∈ I := by
  cases b with
  | zero => simp [hv rfl]
  | succ b =>
    rw [liftT_succ,liftT_succ,pow_succ]
    convert I.mul_mem_left (u 0^a*u 1^b) (concentrate c i) using 1
    ring

theorem mon_table (m : Exps) :
    ∃ a b c, valid b c ∧ mass m = a+2*b+c ∧
    sem (MvPolynomial.monomial m 1) = t a b c ∧
    MvPolynomial.monomial m 1 - liftT a b c ∈ I := by
  induction m using exp_ind with
  | zero => exact ⟨0,0,0,fun _ => rfl,by simp,by simp,by simp⟩
  | step m i ih =>
    obtain ⟨a,b,c,hv,hw,hs,hl⟩ := ih
    rw [mon_step,map_mul,hs,map_add,mass_unit,hw]
    cases i with
    | zero =>
      refine ⟨a+1,b,c,hv,by omega,?_,?_⟩
      · rw [show mark Z2 0 = u 0 by rfl,sem_first,t_mul,add_zero,add_zero]
      rw [← liftT_mul_zero,← sub_mul]
      exact I.mul_mem_right _ hl
    | succ i =>
      refine ⟨a,b+1,c+i,by unfold valid;omega,by omega,?_,?_⟩
      · rw [show mark Z2 (i+1) = u (i+1) by rfl,sem_next,t_mul,add_zero]
      have e := I.add_mem (I.mul_mem_right (u (i+1)) hl) (liftT_mul_succ a b c i hv)
      rwa [sub_mul,sub_add_sub_cancel] at e

def lifted : Table →ₗ[Z2] A := onTable liftT

theorem sem_gap (a : A) : a - lifted (sem a) ∈ I := by
  induction a using MvPolynomial.induction_on' with
  | add _ _ h g => rw [map_add,map_add,add_sub_add_comm]; exact I.add_mem h g
  | monomial m r =>
    obtain ⟨a,b,c,_,_,he,hm⟩ := mon_table m
    rw [mon_smul,map_smul,he,map_smul,lifted,onTable_t,← smul_sub]
    exact (I.restrictScalars Z2).smul_mem r hm

theorem sem_ker (a : A) : sem a = 0 ↔ a ∈ I := by
  refine ⟨fun h => ?_,sem_I⟩
  simpa [h] using sem_gap a

theorem sem_diff {a b : A} : sem a = sem b ↔ a-b ∈ I := by
  rw [← sem_ker,map_sub,sub_eq_zero]

end Bin
end Six
