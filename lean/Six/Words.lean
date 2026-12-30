module
public import Six.Membership

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six.Spine
open Bin

/-- True adds a parent. False adds a leaf at the current root.
Read the instructions from right to left. -/
def step (c : Bool) (x : RTree) := if c then parent x else parent 1 * x
def arm (w : List Bool) := w.foldr step (1:RTree)
theorem arm_nil : arm [] = 1 := rfl
theorem arm_M (v : List Bool) : arm (true::v) = parent (arm v) := rfl
theorem arm_L (v : List Bool) : arm (false::v) = parent 1 * arm v := rfl

theorem arm_weight (v : List Bool) : (arm v).wt = v.length := by
  induction v with
  | nil => simp [arm_nil]
  | cons b v h =>
    cases b
    · rw [arm_L,wt_mul,wt_parent,order_eq,h,List.length_cons];simp [Nat.add_comm]
    rw [arm_M,wt_parent,order_eq,h,List.length_cons]

theorem arm_order (v : List Bool) : (arm v).order = v.length+1 := by
  rw [order_eq,arm_weight]

def sockets (a b c : RTree) := ∃ v w : List Bool, a = arm v ∧ b = arm w ∧ c = parent 1

def compact (k : Type) [CommRing k] : Submodule k (Forest k) :=
  familySpan extra sockets

theorem sub_L (k : Type) [CommRing k] : compact k ≤ L k :=
  family_le fun _ _ _ _ => family_mem trivial

variable {k : Type} [CommRing k]

theorem stick_rt : rt k (parent 1) = Six.s k := by rw [← M_rt,map_one,Six.s]

def tr (a b c : A) := DA.mkQ (D a * D b * D c)

theorem zero_D (p : A) : DA.mkQ (D p) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨p,rfl⟩

theorem tr_other (a b c : A) :
    tr a b c = DA.mkQ (a * Harvest.B D b c) := by
  have e : D (a * D b * D c) = D a * D b * D c + a * Harvest.B D b c := by
    rw [prodD,prodD,Harvest.B,CharTwo.sub_eq_add];ring
  have h := zero_D (a * D b * D c)
  rw [e,map_add] at h
  apply add_right_cancel
  rw [add_same,add_comm]
  exact h.symm

theorem tr_D (a b c : A) : tr (D a) b c = tr a (D b) c + tr a b (D c) := by
  have h := zero_D (D a * D b * D c)
  rw [prodD,prodD,add_mul,add_assoc,map_add,map_add] at h
  apply add_right_cancel
  rw [add_same,add_comm]
  exact h.symm

theorem tr_product (a b c d : A) :
    tr (a*b) c d = tr b (a*c) d + tr a (b*c) d := by
  rw [tr,tr,tr,← map_add,prodD,prodD,prodD]
  congr 1
  have g : D b * D a * c * D d + D b * D a * c * D d = 0 := add_same _
  symm
  apply sub_eq_zero.mp
  convert g using 1
  ring

def eval (v : List Bool) := rho (rt Z2 (arm v))

@[simp] theorem eval_nil : eval [] = 1 := by rw [eval,arm_nil,map_one,map_one]
theorem eval_L (v : List Bool) : eval (false::v) = u 0 * eval v := by
  rw [eval,arm_L,map_mul,stick_rt,map_mul,rho_s];rfl
theorem eval_M (v : List Bool) : eval (true::v) = D (eval v) + u 0 * eval v := by
  rw [eval,arm_M,← M_rt,M_def,map_add,rho_h,map_mul,rho_s];rfl

end Six.Spine
