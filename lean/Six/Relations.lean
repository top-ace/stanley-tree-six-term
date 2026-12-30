module
public import Six.GraphCut
public import Six.SixOperators
public import Six.TwiceCertificate

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

variable {k : Type} [CommRing k]

/-- The path with its middle vertex at the root of b. -/
def path (a b c : Root k) := π k (b * M k a * M k c)
def six (a b c : Root k) :=
  path c a b - path a c b - path c 1 (a*b) + path 1 c (a*b)
    + path (b*c) 1 a - path (b*c) a 1

def H (a b : Root k) :=
  h k (a * h k b) - h k a * h k b - h k (h k (a*b)) + b * h k (h k a)
def B (a b : Root k) := h k a * h k (h k b) - h k b * h k (h k a)
def extra (a b c : Root k) := π k (c * B a b)

theorem path_rt (a b c : RTree) :
    path (rt k a) (rt k b) (rt k c) =
    basisT k (forgetT (b * parent a * parent c)) := by
  rw [path, M_rt, M_rt, ← map_mul, ← map_mul, π_rt]

theorem H_expand (a b : Root k) : H a b =
    M k (a * M k b) - M k a * M k b - M k (M k (a*b)) +
    s k * M k (a*b) + b * M k (M k a) - b * M k (s k * a) := by
  simp only [H,h_def,mul_sub,map_sub]
  rw [mul_left_comm a (s k) b]
  ring

theorem six_eq (a b c : Root k) : six a b c = π k (c * H a b) := by
  have e₁ : π k (c * M k (a * M k b)) = path c a b := by
    rw [← π_M,path]; congr 1; ring
  have e₃ : π k (c * M k (M k (a*b))) = path c 1 (a*b) := by
    rw [← π_M,path,one_mul]
  have e₅ : π k (c * (b * M k (M k a))) = path (b*c) 1 a := by
    rw [← mul_assoc,mul_comm c b,← π_M,path,one_mul]
  have e₆ : π k (c * (b * M k (s k * a))) = path (b*c) a 1 := by
    rw [← mul_assoc,mul_comm c b,← π_M,path,s]; congr 1; ring
  rw [H_expand]
  simp only [mul_sub,mul_add,map_sub,map_add,e₁,e₃,e₅,e₆]
  simp only [six,path,s,mul_assoc]

theorem twice_extra (a b c : Root k) :
    extra a b c + extra a b c =
      (six b (h k a) c - six a (h k b) c) + (six b a (h k c) - six a b (h k c)) := by
  simp only [six_eq]
  exact Harvest.Integral.twiceForgotten (h k) (map_sub _) (π k) (map_add _) (map_sub _)
    (fun u v => (π_h u v).symm) a b c

open Polynomial in
def Cclose (k : Type) [CommRing k] (g : OpenCut k) : OpenCut k := C (close k g)

open Polynomial in
theorem closure (k : Type) [CommRing k] : Harvest.Closure (Cclose k) where
  add := by intros; simp [Cclose]
  sub := by intros; simp [Cclose]
  scalar := by
    intro a b
    change C (close k (a * C (close k b))) = C (close k a) * C (close k b)
    rw [mul_comm,close_mul_C,map_mul,mul_comm]

theorem F_delta (a : Root k) : F k (h k a) = Harvest.delta (Cclose k) (F k a) := by
  simp only [F_h,Harvest.delta,Cclose,close_one]

theorem F_H (a b : Root k) : F k (H a b) = 0 := by
  simp only [H,map_add,map_sub,map_mul,F_delta]
  rw [(Harvest.evaluation (closure k)).law]; ring

theorem F_B (a b : Root k) : F k (B a b) = 0 := by
  have hh (x : Root k) : F k (h k (h k x)) =
      -(Cclose k 1) * F k (h k x) := by
    rw [F_delta (h k x),F_delta x]
    change Cclose k _ - _ = _
    rw [Harvest.closedZero (closure k)]; ring
  rw [B,map_sub,map_mul,map_mul,hh,hh]; ring

theorem U_six (a b c : Root k) : U k (six a b c) = 0 := by
  rw [six_eq,U_π,map_mul,F_H,mul_zero,map_zero]

theorem U_extra (a b c : Root k) : U k (extra a b c) = 0 := by
  rw [extra,U_π,map_mul,F_B,mul_zero,map_zero]

end Six
