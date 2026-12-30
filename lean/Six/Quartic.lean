module
public import Six.WordSpan
public import Six.BaseChange

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six.Spine
open Bin
variable {k : Type} [CommRing k] {n : ℕ}

def word (k : Type) [CommRing k] (v : List Bool) := basisT k (forgetT (arm v))

theorem across (k : Type) [CommRing k] (u v w : List Bool) :
    π k (rt k (arm (u++w)) * rt k (arm v)) =
    π k (rt k (arm w) * rt k (arm (u.reverse++v))) := by
  induction u generalizing v with
  | nil => simp
  | cons x xs h =>
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.nil_append]
    cases x
    · rw [arm_L,map_mul (rt k),mul_comm (rt k (parent 1)),mul_assoc]
      simpa only [arm_L,map_mul (rt k)] using h (false::v)
    rw [arm_M,← M_rt,π_M]
    simpa only [arm_M,M_rt] using h (true::v)

theorem split_word (k : Type) [CommRing k] (u w : List Bool) :
    word k (u++w) = π k (rt k (arm u.reverse) * rt k (arm w)) := by
  simpa only [word,arm_nil,map_one,mul_one,one_mul,π_rt,List.append_nil,mul_comm] using
    across k u [] w

def row (k : Type) [CommRing k] (u v : List Bool) :=
  extra (rt k (arm u.reverse)) (rt k (arm v)) (rt k (parent 1))

theorem row_zero (u v : List Bool) : U k (row k u v) = 0 := U_extra _ _ _

theorem row_grade (u v : List Bool) : row k u v ∈ grade k (u.length+v.length+5) := by
  have e := extra_grade (k:=k) (arm u.reverse) (arm v) (parent 1)
  rw [arm_order,List.length_reverse,arm_order,
    show (parent 1).order=2 by rw [order_eq,wt_parent,order_eq];simp] at e
  rw [show u.length+1+(v.length+1)+2+1 = u.length+v.length+5 by omega] at e
  exact e

/-- Move the first h across the unrooted pairing and cancel the two L² terms. -/
theorem operator (a b : Root k) :
    extra a b (s k) = π k (a * h k (s k * M k (h k b) - M k (s k * h k b))) := by
  have e : s k * M k (h k b) - M k (s k * h k b) =
      s k * h k (h k b) - h k (s k * h k b) := by
    rw [M_def (h k b),M_def (s k * h k b)]
    ring
  rw [e,← π_h,mul_sub,map_sub,← π_h]
  rw [extra,B,mul_sub,map_sub]
  congr 1 <;> congr 1 <;> ring

/-- In a path word, insert (M-L)(LM-ML)(M-L) between u and v. -/
theorem eight (u v : List Bool) :
    row k u v =
    word k (u++[true,false,true,true]++v) - word k (u++[true,false,true,false]++v)
    - word k (u++[true,true,false,true]++v) + word k (u++[true,true,false,false]++v)
    - word k (u++[false,false,true,true]++v) + word k (u++[false,false,true,false]++v)
    + word k (u++[false,true,false,true]++v) - word k (u++[false,true,false,false]++v) := by
  rw [row,stick_rt,operator]
  simp only [List.append_assoc,split_word,List.cons_append,List.nil_append,arm_M,arm_L,
    map_mul (rt k),← M_rt,h_def,s,map_one,map_sub,mul_sub]
  abel

abbrev Tags (n : ℕ) := {p : List Bool × List Bool // p.1.length+p.2.length+5=n}

def q (k : Type) [CommRing k] (p : Tags n) := row k p.val.1 p.val.2

theorem q_in (p : Tags n) : q k p ∈ Kord k n := by
  refine ⟨?_,row_zero _ _⟩
  have he := row_grade (k:=k) p.val.1 p.val.2
  rw [p.property] at he
  exact he

theorem q_reduce (p : Tags n) : reduce k (q ℤ p) = q k p := by
  rw [q,row,reduce_extra,reduceRoot_rt,reduceRoot_rt,reduceRoot_rt];rfl

end Six.Spine
