module
public import Six.Presentation

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Order projections in the free modules. -/
variable {k : Type} [CommRing k]

def inc (k : Type) [CommRing k] (n : ℕ) : Space k n →ₗ[k] Forest k :=
  Finsupp.lmapDomain k k Subtype.val

def basisN (k : Type) [CommRing k] {n : ℕ} (u : Types n) : Space k n := Finsupp.single u 1

@[simp] theorem inc_basis {n : ℕ} (t : Types n) :
    inc k n (basisN k t) = basisT k t.val := by
  simp [inc,basisN,basisT,Finsupp.lmapDomain_apply]

def pick (k : Type) [CommRing k] (n : ℕ) : Forest k →ₗ[k] Space k n :=
  onTree k fun t => if h : t.order = n then basisN k ⟨t,h⟩ else 0

theorem pick_basis {n : ℕ} (t : Tree) :
    pick k n (basisT k t) = if h : t.order = n then basisN k ⟨t,h⟩ else 0 :=
  onTree_basis ..

@[elab_as_elim] theorem space_ind {n : ℕ} {P : Space k n → Prop} (x : Space k n)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (single : ∀ (r : k) a, P (r • basisN k a)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add _ _ h g => exact add _ _ h g
  | single a b => simpa [basisN, Finsupp.smul_single] using single b a

@[simp] theorem pick_inc {n : ℕ} (v : Space k n) : pick k n (inc k n v) = v := by
  induction v using space_ind with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b]
  | single r a => simp [pick_basis,a.property]

theorem inc_inj (k : Type) [CommRing k] (n : ℕ) : Function.Injective (inc k n) :=
  Function.LeftInverse.injective (pick_inc (k := k) (n := n))

def project (k : Type) [CommRing k] (n : ℕ) : Forest k →ₗ[k] Forest k :=
  (inc k n).comp (pick k n)

theorem project_basis (n : ℕ) (u : Tree) :
    project k n (basisT k u) = if u.order = n then basisT k u else 0 := by
  rw [project,LinearMap.comp_apply,pick_basis]
  split <;> simp_all

@[simp] theorem project_inc {n : ℕ} (v : Space k n) : project k n (inc k n v) = inc k n v := by
  rw [project,LinearMap.comp_apply,pick_inc]

def rootGrade (k : Type) [CommRing k] (m : ℕ) : Submodule k (Root k) :=
  Submodule.span k {x | ∃ a, RTree.wt a = m ∧ rt k a = x}

def grade (k : Type) [CommRing k] (n : ℕ) : Submodule k (Forest k) :=
  LinearMap.range (inc k n)

variable {i j m n : ℕ}

theorem grade_iff {v : Forest k} : v ∈ grade k n ↔ project k n v = v := by
  constructor
  · rintro ⟨v,rfl⟩
    exact project_inc _
  exact fun h => ⟨_,h⟩

theorem basis_grade (a : Tree) : basisT k a ∈ grade k a.order :=
  ⟨basisN k ⟨a,rfl⟩,inc_basis _⟩

theorem rt_grade (a : RTree) : rt k a ∈ rootGrade k a.wt :=
  Submodule.subset_span ⟨a,rfl,rfl⟩

theorem rg_one : (1 : Root k) ∈ rootGrade k 0 := by
  simpa using rt_grade (k := k) 1

theorem rg_mul {a b : Root k} (ha : a ∈ rootGrade k i) (hb : b ∈ rootGrade k j) :
    a*b ∈ rootGrade k (i+j) := by
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem _ _ ha hb =>
    obtain ⟨x,rfl,rfl⟩ := ha
    obtain ⟨y,rfl,rfl⟩ := hb
    rw [← map_mul,← wt_mul]; exact rt_grade _
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h g => rw [add_mul]; exact Submodule.add_mem _ h g
  | add_right _ _ _ _ _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

theorem rg_M {a : Root k} (ha : a ∈ rootGrade k i) : M k a ∈ rootGrade k (i+1) := by
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl,rfl⟩ := h
    rw [M_rt,← order_eq,← wt_parent]
    exact rt_grade _
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

theorem rg_s : s k ∈ rootGrade k 1 := rg_M rg_one

theorem rg_h {a : Root k} (ha : a ∈ rootGrade k i) : h k a ∈ rootGrade k (i+1) := by
  rw [h_def]
  apply Submodule.sub_mem _ (rg_M ha)
  rw [Nat.add_comm]
  exact rg_mul rg_s ha

theorem rg_π {a : Root k} (ha : a ∈ rootGrade k i) :
    π k a ∈ grade k (i+1) := by
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl,rfl⟩ := h
    rw [π_rt,← order_eq]
    exact basis_grade (forgetT a)
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

theorem rg_H {a b : Root k} (ha : a ∈ rootGrade k i) (hb : b ∈ rootGrade k j) :
    H a b ∈ rootGrade k (i+j+2) := by
  rw [H]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_
  · convert rg_h (rg_mul ha (rg_h hb)) using 2
  · convert rg_mul (rg_h ha) (rg_h hb) using 2; omega
  · exact rg_h (rg_h (rg_mul ha hb))
  convert rg_mul hb (rg_h (rg_h ha)) using 2; omega

theorem rg_B {a b : Root k} (ha : a ∈ rootGrade k i) (hb : b ∈ rootGrade k j) :
    B a b ∈ rootGrade k (i+j+3) := by
  rw [B]
  apply Submodule.sub_mem
  · convert rg_mul (rg_h ha) (rg_h (rg_h hb)) using 2; omega
  convert rg_mul (rg_h hb) (rg_h (rg_h ha)) using 2; omega

theorem six_grade (a b c : RTree) :
    six (rt k a) (rt k b) (rt k c) ∈ grade k (a.order+b.order+c.order) := by
  rw [six_eq,order_eq,order_eq b,order_eq c]
  convert rg_π (rg_mul (rt_grade c) (rg_H (rt_grade a) (rt_grade b))) using 2
  omega

theorem extra_grade (a b c : RTree) :
    extra (rt k a) (rt k b) (rt k c) ∈ grade k (a.order+b.order+c.order+1) := by
  rw [extra,order_eq,order_eq b,order_eq c]
  convert rg_π (rg_mul (rt_grade c) (rg_B (rt_grade a) (rt_grade b))) using 2
  omega

theorem project_grade {v : Forest k} (hv : v ∈ grade k m) (n : ℕ) :
    project k n v = if m = n then v else 0 := by
  obtain ⟨v,rfl⟩ := hv
  by_cases he : m = n
  · subst n; simp
  rw [ite_eq_right he]
  induction v using space_ind with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b,add_zero]
  | single r a => simp [project_basis,a.property,he]

end Six
