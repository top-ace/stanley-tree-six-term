module
public import Six.Transform

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree

/-- Slide the branches of b over the edge joining a to c. -/
def move (a b c : A) : V := fgt (a*b*addRoot c) - fgt (c*b*addRoot a)

theorem move_swap (a b c : A) : move a b c = -move c b a := by
  rw [move,move,neg_sub]

@[simp] theorem move_mid (a c : A) : move a 1 c = 0 := by
  rw [move,mul_one,mul_one,← π_M,mul_comm,sub_self]

theorem move_left (b c : A) : move 1 b c = fgt (c * op b) := by
  rw [move,one_mul,← π_M,mul_comm (M ℚ b),h_def,mul_sub,map_sub,s]
  congr 2
  ring

theorem move_right (a b : A) : move a b 1 = -fgt (a * op b) := by
  rw [move_swap,move_left]

theorem move_add₁ (a b c x : A) : move (a+x) b c = move a b c + move x b c := by
  simp only [move,map_add,add_mul,mul_add]; abel

theorem move_add₂ (a b c x : A) : move a (b+x) c = move a b c + move a x c := by
  simp only [move,map_add,add_mul,mul_add]; abel

theorem move_add₃ (a b c x : A) : move a b (c+x) = move a b c + move a b x := by
  simp only [move,map_add,add_mul,mul_add]; abel

theorem move_sub₁ (a b c x : A) : move (a-x) b c = move a b c - move x b c := by
  simp only [move,map_sub,sub_mul,mul_sub]; abel

theorem move_sub₂ (a b c x : A) : move a (b-x) c = move a b c - move a x c := by
  simp only [move,map_sub,sub_mul,mul_sub]; abel

theorem move_sub₃ (a b c x : A) : move a b (c-x) = move a b c - move a b x := by
  simp only [move,map_sub,sub_mul,mul_sub]; abel

theorem move_sm₁ (r : ℚ) (a b c : A) : move (r • a) b c = r • move a b c := by
  simp only [move,map_smul,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem move_sm₂ (r : ℚ) (a b c : A) : move a (r • b) c = r • move a b c := by
  simp only [move,map_smul,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem move_sm₃ (r : ℚ) (a b c : A) : move a b (r • c) = r • move a b c := by
  simp only [move,map_smul,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem move_P (a b c : A) :
    move a (op b) c - move (op a) b c - move a b (op c) = six a b c := by
  have shift (x y : A) : fgt (x * addRoot y) = fgt (y * addRoot x) := by
    rw [← π_M,mul_comm]
  have e₁ : fgt (c*b*addRoot (addRoot a)) = path (b*c) 1 a := by
    rw [mul_comm c b,← π_M,path,one_mul]
  have e₂ : fgt (a*b*addRoot (addRoot c)) = path c 1 (a*b) := by
    rw [shift,path,one_mul]
  have e₃ : fgt (c*b*addRoot (edge*a)) = path (b*c) a 1 := by
    rw [shift,path,edge,s,mul_comm c b]; congr 1; ring
  have e₄ : fgt (a*b*addRoot (edge*c)) = path 1 c (a*b) := by
    rw [shift,path,edge,s]; congr 1; ring
  simp only [move,h_def,mul_sub,sub_mul,map_sub,e₁,e₂,e₃,e₄,six,path]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  abel

theorem S_move_raw (a b c : A) :
    S (move a b c) = move (T a) (T b) (T c) +
      eps c • fgt (T a * E b) - eps a • fgt (T c * E b) := by
  rw [move,map_sub,S_pair,S_pair,S_merge,S_merge,move,E_def,away_def a,away_def c]
  simp only [map_mul,mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_sub,smul_add,smul_smul]
  simp only [mul_comm,mul_left_comm]
  abel

theorem move_clean (a b c : A) : move (T a) (T b) (T c) =
    move (E a) (E b) (E c) + eps a • fgt (T c * op (E b)) -
      eps c • fgt (T a * op (E b)) := by
  have hmid (x z : A) : move x (T b) z = move x (E b) z := by
    rw [E_def,move_sub₂,move_sm₂,move_mid,smul_zero,sub_zero]
  rw [hmid, E_def a, E_def c, move_sub₁,move_sub₃,move_sub₃,
    move_sm₁,move_sm₁,move_sm₃,move_sm₃,move_left,move_right,move_left,
    one_mul,π_h_zero]
  simp only [smul_neg,smul_zero]; abel

def errTerm (a b : A) := fgt (E a * E (op b))

theorem S_move (a b c : A) :
    S (move a b c) = move (E a) (E b) (E c) +
      eps a • errTerm c b - eps c • errTerm a b := by
  rw [S_move_raw,move_clean,errTerm,errTerm,E_h,E_def a,E_def c]
  simp only [sub_mul,smul_mul_assoc,one_mul,mul_sub,map_sub,map_smul,smul_sub,smul_smul,
    mul_comm (eps c) (eps a)]
  abel

theorem err_adj (a b : A) : errTerm (op a) b = errTerm a (op b) := by
  rw [errTerm,errTerm,E_h a,E_h (op b),sub_mul,mul_sub,map_sub,map_sub,π_h]

end Subtree
end Six
