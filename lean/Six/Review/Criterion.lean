module
public import Six.Review.Index

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

open Six.Bin StanleyM3 StanleyM3.RTree
abbrev Poly := MvPolynomial ℕ (ZMod 2)
def derivative : Poly →ₗ[ZMod 2] Poly :=
  (MvPolynomial.mkDerivation (ZMod 2) (fun i : ℕ => (MvPolynomial.X (i+1) : Poly))).toLinearMap

def rules (b : Key → Poly) :=
  b keyOne = 1 ∧ ∀ x y, real x → real y →
    b (fuse x (grow y)) = b x * (MvPolynomial.X 0 * b y + derivative (b y))

def evaluator (a : Key) : Poly :=
  if e : real a then value bud (of_real e).choose else 0

theorem evaluator_code (x : RTree) : evaluator (code x) = value bud x := by
  rw [evaluator,dite_eq_left (real_code x),code_inj (of_real (real_code x)).choose_spec]

theorem evaluator_ok : rules evaluator := by
  constructor
  · rw [← code_one,evaluator_code,value_one]
  intro x y hx hy
  obtain ⟨x,rfl⟩ := of_real hx
  obtain ⟨y,rfl⟩ := of_real hy
  rw [grow_code,fuse_code,evaluator_code,evaluator_code,evaluator_code,value_mul,value_parent]
  rfl

theorem rules_code {b : Key → Poly} (hb : rules b) (x : RTree) : b (code x) = value bud x := by
  induction x using branches_induction with
  | one => rw [code_one,value_one]; exact hb.1
  | step x y hx hy =>
    rw [← fuse_code,← grow_code,hb.2 _ _ (real_code _) (real_code _),hx,hy,
      value_mul,value_parent]
    rfl

def roots (v : Vec ℤ) (f : Label → Key) :=
  ∀ x ∈ v.support, name (f x) = some x

theorem all_roots : ∃ f : Label → Key, ∀ x, name (f x) = some x := by
  choose g hg using fun x : Label => forgetT_surj (graphType x)
  exact ⟨fun x => code (g x),fun x => by rw [name_code,hg,label_graph]⟩

theorem legal {a : Key} {x : Label} (e : name a = some x) : ∃ y : RTree,
    code y = a ∧ label (forgetT y) = x := by
  have h : real a := by
    by_contra h
    simp [name,h] at e
  obtain ⟨y,rfl⟩ := of_real h
  rw [name_code,Option.some.injEq] at e
  exact ⟨y,rfl,e⟩

def binary (v : Vec ℤ) (b : Key → Poly) (f : Label → Key) : Poly :=
  ∑ x ∈ v.support, (v x : ZMod 2) • b (f x)

def testObs : Vec ℤ →ₗ[ℤ] Res :=
  (obs.restrictScalars ℤ).comp ((reduce Z2).comp (vec ℤ).symm.toLinearMap)

theorem testObs_vec (a : Forest ℤ) : testObs (vec ℤ a) = obs (reduce Z2 a) := by
  change obs (reduce Z2 ((vec ℤ).symm (vec ℤ a))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem testObs_single {x : Label} {a : Key} (e : name a = some x)
    {b : Key → Poly} (hb : rules b) :
    testObs (Finsupp.single x 1) = DA.mkQ (b a) := by
  obtain ⟨y,rfl,rfl⟩ := legal e
  rw [← vec_basis,testObs_vec,reduce_basis,obs_root,rules_code hb]

theorem binary_obs {v : Vec ℤ} {b : Key → Poly} {f : Label → Key}
    (hb : rules b) (hf : roots v f) : testObs v = DA.mkQ (binary v b f) := by
  have h : v = ∑ x ∈ v.support, v x • Finsupp.single x (1:ℤ) := by
    simpa [Finsupp.sum,Finsupp.smul_single] using (Finsupp.sum_single v).symm
  conv_lhs => rw [h]
  rw [binary,map_sum,map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_smul,map_smul,Int.cast_smul_eq_zsmul,testObs_single (hf x hx) hb]

theorem order_support {n : ℕ} {v : Vec ℤ} (hv : v ∈ space ℤ n)
    {x : Label} (hx : x ∈ v.support) : size x = n := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp hx
  clear hx
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y,hy,rfl⟩ := h
    exact Finsupp.single_eq_of_ne (by rintro rfl; contradiction)
  | zero => rfl
  | add _ _ _ _ h g => rw [Finsupp.add_apply,h,g,add_zero]
  | smul _ _ _ h => rw [Finsupp.smul_apply,h,smul_zero]

theorem binary_weight {m : ℕ} {v : Vec ℤ} (hv : v ∈ space ℤ (m+1))
    {b : Key → Poly} {f : Label → Key} (hb : rules b) (hf : roots v f) :
    binary v b f ∈ W Z2 m := by
  refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
  obtain ⟨a,e,rfl⟩ := legal (hf x hx)
  rw [← e,rules_code hb]
  have h := order_support hv hx
  rw [size_label,order_forgetT,order_eq] at h
  have g := rho_weight_tree a
  rwa [rho_rt,Nat.add_right_cancel h] at g

theorem binary_test {n : ℕ} (hn : 2 ≤ n) {v : Vec ℤ} (hv : v ∈ space ℤ n)
    {b : Key → Poly} {f : Label → Key} (hb : rules b) (hf : roots v f) :
    v ∈ rows ℤ n ↔ cuts ℤ v = 0 ∧ ∃ p : Poly, MvPolynomial.IsWeightedHomogeneous Nat.succ p (n-2) ∧
      derivative p = binary v b f := by
  obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at he
  subst n
  have hw := binary_weight hv hb hf
  have e : binary v b f ∈ derivPart m ↔ DA.mkQ (binary v b f) = 0 := by
    rw [mem_derivPart hw,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rw [← binary_obs hb hf] at e
  change _ ↔ _ ∧ binary v b f ∈ derivPart m
  rw [e]
  obtain ⟨a,rfl⟩ := (vec ℤ).surjective v
  rw [← rows_eq,mem_vec,cuts_vec,testObs_vec,integral_test_order (mem_space.mp hv)]

theorem binary_independent {n : ℕ} (hn : 2 ≤ n) {v : Vec ℤ} (hv : v ∈ space ℤ n)
    {b c : Key → Poly} {f g : Label → Key} (hb : rules b) (hf : roots v f)
    (hc : rules c) (hg : roots v g) :
    ∃ p : Poly, MvPolynomial.IsWeightedHomogeneous Nat.succ p (n-2) ∧
      derivative p = binary v b f - binary v c g := by
  obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at he;subst n
  change _ - _ ∈ derivPart m
  rw [mem_derivPart (Submodule.sub_mem _ (binary_weight hv hb hf) (binary_weight hv hc hg)),
    ← Submodule.Quotient.eq,← Submodule.mkQ_apply,← Submodule.mkQ_apply,
    ← binary_obs hb hf,← binary_obs hc hg]

end Six.Review
