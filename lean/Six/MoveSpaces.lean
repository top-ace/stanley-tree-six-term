module
public import Six.Lower

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree

def trWeight (x y z : RTree) := x.wt + y.wt + z.wt

def slides (k : ℕ) : Submodule ℚ V :=
  familySpan move (fun a b c => 0 < a.wt ∧ 0 < b.wt ∧ 0 < c.wt ∧ trWeight a b c + 2 = k)

theorem slide_mem {x y z : RTree} (hx : 0 < x.wt) (hy : 0 < y.wt) (hz : 0 < z.wt) :
    move (point x) (point y) (point z) ∈ slides (trWeight x y z + 2) :=
  family_mem ⟨hx,hy,hz,rfl⟩

theorem move_grade {i j l : ℕ} {x y z : A} (hx : x ∈ rootGrade ℚ i)
    (hy : y ∈ rootGrade ℚ j) (hz : z ∈ rootGrade ℚ l) :
    move x y z ∈ grade ℚ (i+j+l+2) := by
  rw [move]
  apply Submodule.sub_mem
  · convert rg_π (rg_mul (rg_mul hx hy) (rg_M hz)) using 2
  convert rg_π (rg_mul (rg_mul hz hy) (rg_M hx)) using 2; omega

theorem slides_grade (k : ℕ) : slides k ≤ grade ℚ k := by
  apply family_le
  rintro a b c ⟨_,_,_,rfl⟩
  exact move_grade (rt_grade a) (rt_grade b) (rt_grade c)

theorem tri_on_span {f : Fn} (hf : Tri f) (k : ℕ) {B : Submodule ℚ V}
    {p q r : ℕ}
    (onPoints : ∀ x y z : RTree, 0 < x.wt → x.wt ≤ p → 0 < y.wt → y.wt ≤ q →
      0 < z.wt → z.wt ≤ r → project ℚ k (f (point x) (point y) (point z)) ∈ B)
    {a b c : A} (ha : a ∈ bound p) (hb : b ∈ bound q) (hc : c ∈ bound r) :
    project ℚ k (f a b c) ∈ B := by
  induction ha using Submodule.span_induction with
  | zero => rw [show (0 : A) = (0 : ℚ) • (1 : A) by simp,hf.sc₁,zero_smul,map_zero]; exact B.zero_mem
  | add _ _ _ _ h g => rw [hf.add₁,map_add]; exact B.add_mem h g
  | smul x _ _ h => rw [hf.sc₁,map_smul]; exact B.smul_mem x h
  | mem _ h =>
    obtain ⟨x,hx,px,rfl⟩ := h
    induction hb using Submodule.span_induction with
    | zero =>
      rw [show (0 : A) = (0 : ℚ) • (1 : A) by simp,hf.sc₂,zero_smul,map_zero]; exact B.zero_mem
    | add _ _ _ _ h g => rw [hf.add₂,map_add]; exact B.add_mem h g
    | smul x _ _ h => rw [hf.sc₂,map_smul]; exact B.smul_mem x h
    | mem _ h =>
      obtain ⟨y,hy,py,rfl⟩ := h
      induction hc using Submodule.span_induction with
      | zero =>
        rw [show (0 : A) = (0 : ℚ) • (1 : A) by simp,hf.sc₃,zero_smul,map_zero]; exact B.zero_mem
      | add _ _ _ _ h g => rw [hf.add₃,map_add]; exact B.add_mem h g
      | smul x _ _ h => rw [hf.sc₃,map_smul]; exact B.smul_mem x h
      | mem _ h =>
        obtain ⟨z,hz,pz,rfl⟩ := h
        exact onPoints x y z hx px hy py hz pz

theorem tri_sub₁ {f : Fn} (t : Tri f) (a b c x : A) :
    f (a-x) b c = f a b c - f x b c := by
  rw [eq_sub_iff_add_eq,← t.add₁,sub_add_cancel]

theorem tri_sub₂ {f : Fn} (t : Tri f) (a b c x : A) :
    f a (b-x) c = f a b c - f a x c := by
  rw [eq_sub_iff_add_eq,← t.add₂,sub_add_cancel]

theorem tri_sub₃ {f : Fn} (t : Tri f) (a b c x : A) :
    f a b (c-x) = f a b c - f a b x := by
  rw [eq_sub_iff_add_eq,← t.add₃,sub_add_cancel]

def stick : RTree := parent 1
@[simp] theorem stick_wt : stick.wt = 1 := by simp [stick]
@[simp] theorem point_stick : point stick = edge := by
  rw [stick,← M_rt,map_one]; rfl

theorem op_point (a : RTree) :
    op (point a) = point (parent a) - point (stick*a) := by
  rw [h_def,M_rt,map_mul,point_stick]

theorem powers_mem {f : Fn} (hf : Tri f) (B : ℕ → Submodule ℚ V) (d : ℕ)
    (base : ∀ a b c : RTree, 0 < a.wt → 0 < b.wt → 0 < c.wt →
      f (point a) (point b) (point c) ∈ B (trWeight a b c + d))
    (j : ℕ) (a b c : RTree) (ha : 0 < a.wt) (hb : 0 < b.wt) (hc : 0 < c.wt) :
    (P^j) f (point a) (point b) (point c) ∈ B (trWeight a b c + j + d) := by
  induction j generalizing a b c with
  | zero => rw [pow_zero,one_apply_eq_self]; exact base a b c ha hb hc
  | succ j ih =>
    have ht := tri_power hf j
    rw [pow_succ',mul_apply_eq_comp,P_apply,op_point,op_point,op_point,tri_sub₁ ht,
      tri_sub₂ ht,tri_sub₃ ht]
    have h (x y z : RTree) (h1 : 0 < x.wt) (h2 : 0 < y.wt) (h3 : 0 < z.wt)
        (h4 : trWeight x y z = trWeight a b c + 1) :
        (P^j) f (point x) (point y) (point z) ∈ B (trWeight a b c + (j+1) + d) := by
      have e := ih x y z h1 h2 h3
      rwa [h4,show trWeight a b c+1+j = trWeight a b c+(j+1) by omega] at e
    refine Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.sub_mem _ ?_ ?_) (Submodule.sub_mem _ ?_ ?_)) (Submodule.sub_mem _ ?_ ?_)
    all_goals apply h <;> first | assumption | (simp only [trWeight,wt_mul,wt_parent,order_eq,stick_wt]; omega)

theorem powers_slide (j : ℕ) {a b c : RTree} (ha : 0 < a.wt) (hb : 0 < b.wt) (hc : 0 < c.wt) :
    (P^j) move (point a) (point b) (point c) ∈ slides (trWeight a b c+j+2) :=
  powers_mem move_tri slides 2 (fun _ _ _ x y z => slide_mem x y z) j _ _ _ ha hb hc

theorem powers_J (r : ℕ) {a b c : RTree} (ha : 0 < a.wt) (hb : 0 < b.wt) (hc : 0 < c.wt) :
    (P^(r+1)) move (point a) (point b) (point c) ∈ Jord ℚ (trWeight a b c + r + 3) := by
  rw [pow_succ,mul_apply_eq_comp,P_move]
  apply powers_mem tri_six (Jord ℚ) 3 _ r a b c ha hb hc
  intro x y z _ _ _
  apply family_mem
  simp only [trWeight,order_eq]
  omega

end Subtree
end Six
