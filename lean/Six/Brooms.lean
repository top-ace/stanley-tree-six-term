module
public import Six.Leaves
public import Six.Projection

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree

abbrev Pos (a : RTree) := 0 < a.wt

theorem pos_iff (a : RTree) : Pos a ↔ a ≠ 1 := by
  rw [Pos,Nat.pos_iff_ne_zero,Ne,wt_zero_iff]

theorem pos_width (a : RTree) : Pos a ↔ 0 < width a := by
  simp [Nat.pos_iff_ne_zero]

theorem pos_mul {a : RTree} (ha : Pos a) (b : RTree) : Pos (a*b) := by
  rw [Pos,wt_mul]
  exact Nat.add_pos_left ha _

theorem pos_parent (a : RTree) : Pos (parent a) := by
  rw [Pos,wt_parent]; exact order_pos _

theorem pos_stick : Pos stick := pos_parent _

theorem tips_limit (a : RTree) : tips a ≤ a.wt ∧ (Pos a → 0 < tips a) := by
  induction a using branches_induction with
  | one => simp [Pos]
  | step a b ha hb =>
    simp only [Pos,wt_mul,wt_parent,order_eq,tips_mul,tips_parent]
    by_cases h : b=1
    · subst b; simp;omega
    rw [ite_eq_right h]
    have := hb.2 ((pos_iff b).mpr h)
    omega

theorem tips_pos {a : RTree} (h : Pos a) : 0 < tips a := (tips_limit a).2 h
theorem tips_le (a : RTree) : tips a ≤ a.wt := (tips_limit a).1

@[simp] theorem tips_stick : tips stick = 1 := by simp [stick,tips_parent]
@[simp] theorem width_stick : width stick = 1 := width_parent _
@[simp] theorem tips_star (n : ℕ) : tips (stick^n) = n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ,tips_mul,h,tips_stick]

@[simp] theorem wt_star (n : ℕ) : (stick^n).wt = n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ,wt_mul,h,stick_wt]

@[simp] theorem width_star (n : ℕ) : width (stick^n) = n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ,width_mul,h,width_stick]

theorem pos_star {n : ℕ} (hn : 0 < n) : Pos (stick^n) := by simpa [Pos]

def tower (n : ℕ) (a : RTree) := parent^[n] a

@[simp] theorem tower_zero (x : RTree) : tower 0 x = x := rfl
theorem tower_succ (n : ℕ) (x : RTree) : tower (n+1) x = parent (tower n x) :=
  Function.iterate_succ_apply' .. 

theorem tower_add (n m : ℕ) (x : RTree) : tower (n+m) x = tower n (tower m x) :=
  Function.iterate_add_apply .. 

theorem tower_pos (n : ℕ) {x : RTree} (h : Pos x) : Pos (tower n x) := by
  cases n with
  | zero => exact h
  | succ n => rw [tower_succ]; exact pos_parent _

@[simp] theorem wt_tower (n : ℕ) (x : RTree) : (tower n x).wt = x.wt + n := by
  induction n with
  | zero => rfl
  | succ n h => rw [tower_succ,wt_parent,order_eq,h];omega

theorem tips_tower (n : ℕ) {x : RTree} (hx : Pos x) : tips (tower n x) = tips x := by
  induction n with
  | zero => rfl
  | succ n h => rw [tower_succ,tips_parent,ite_eq_right ((pos_iff _).mp (tower_pos n hx)),h]

theorem width_tower_stick (n : ℕ) : width (tower n stick) = 1 := by
  cases n with
  | zero => exact width_stick
  | succ n => rw [tower_succ,width_parent]

/-- Broom with b+1 short legs and a single long leg of length p+1. -/
def broom (p b : ℕ) := forgetT (stick^(b+1) * tower p stick)

@[simp] theorem broom_order (p b : ℕ) : (broom p b).order = p+b+3 := by
  simp only [broom,order_forgetT,order_eq,wt_mul,wt_star,wt_tower,stick_wt]
  omega

@[simp] theorem broom_leaves (p b : ℕ) : leaves (broom p b) = b+2 := by
  rw [broom,leaf_formula,tips_mul,tips_star,tips_tower p pos_stick,tips_stick,width_mul,
    width_star,width_tower_stick,ite_eq_right (by omega : b+1+1 ≠ 1),add_zero]

def join (a b : RTree) := forgetT (a * parent b)

theorem join_comm (a b : RTree) : join a b = join b a := forgetT_join a b

@[simp] theorem join_order (a b : RTree) : (join a b).order = a.wt + b.wt + 2 := by
  rw [join,order_forgetT,order_eq,wt_mul,wt_parent,order_eq];omega

theorem join_leaves {a b : RTree} (ha : Pos a) (hb : Pos b) :
    leaves (join a b) = tips a + tips b := by
  have hw := (pos_width a).mp ha
  rw [join,leaf_formula,tips_mul,tips_parent,ite_eq_right ((pos_iff b).mp hb),
    width_mul,width_parent,ite_eq_right (by omega : width a + 1 ≠ 1),add_zero]

theorem join_center (x y z : RTree) : join (parent x * y) z = join (parent z * y) x := by
  rw [join,join]; congr 1; ac_rfl

theorem join_move_parent (x y : RTree) : join (parent x) y = join x (parent y) := by
  rw [join_comm x (parent y),join,join,mul_comm]

theorem join_tower (x y : RTree) (n : ℕ) : join (tower n x) y = join x (tower n y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [tower_succ,join_move_parent,ih,tower_add n 1];rfl

def SlideInvariant (f : Tree → ℚ) :=
  ∀ a b c : RTree, Pos a → Pos b → Pos c → f (join (a*b) c) = f (join (c*b) a)

def Agrees (f : Tree → ℚ) (a b : RTree) :=
  ∀ z, Pos z → f (join a z) = f (join b z)

variable {f : Tree → ℚ}

theorem Agrees.trans {a b c : RTree} (h : Agrees f a b) (g : Agrees f b c) :
    Agrees f a c := fun z hz => (h z hz).trans (g z hz)

theorem Agrees.parent {a b : RTree} (h : Agrees f a b) :
    Agrees f (RTree.parent a) (RTree.parent b) := by
  intro z hz
  rw [join_move_parent,join_move_parent,h _ (pos_parent _)]

theorem shift (h : SlideInvariant f) {a c : RTree} (ha : Pos a) (hc : Pos c) (b : RTree) :
    f (join (a*b) c) = f (join a (c*b)) := by
  by_cases hb : b=1
  · simp [hb]
  rw [h a b c ha ((pos_iff b).mpr hb) hc,join_comm]

theorem agree_mul (h : SlideInvariant f) {a b : RTree} (ha : Pos a) (hb : Pos b)
    (g : Agrees f a b) (c : RTree) : Agrees f (a*c) (b*c) := by
  intro z hz
  rw [shift h ha hz,shift h hb hz,g _ (pos_mul hz c)]

theorem push_in (h : SlideInvariant f) {x : RTree} (hx : Pos x) (y : RTree) :
    Agrees f (parent x * y) (parent (x*y)) := by
  intro z hz
  rw [join_center,join_move_parent,shift h hx (pos_parent z),join_comm]

theorem gather (h : SlideInvariant f) (n : ℕ) {x : RTree} (hx : Pos x) (y : RTree) :
    Agrees f (tower n x * y) (tower n (x*y)) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [tower_succ,tower_succ]
    exact (push_in h (tower_pos _ hx) y).trans ih.parent

end Subtree
end Six
