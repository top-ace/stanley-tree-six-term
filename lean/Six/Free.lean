module
public import Six.Trees
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module

@[expose] public section
/-! Free modules on actual tree types and evaluation by a unary operation. -/
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six
abbrev Root (k : Type) [CommRing k] := MonoidAlgebra k RTree
abbrev Forest (k : Type) [CommRing k] := Tree →₀ k
abbrev Space (k : Type) [CommRing k] (n : ℕ) := Types n →₀ k

variable {k : Type} [CommRing k]
def rt (k : Type) [CommRing k] : RTree →* Root k := MonoidAlgebra.of k RTree
def basisT (k : Type) [CommRing k] (t : Tree) : Forest k := Finsupp.single t 1

variable {V : Type} [AddCommGroup V] [Module k V]

def onRoot (k : Type) [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
    (f : RTree → W) : Root k →ₗ[k] W :=
  (MonoidAlgebra.basis RTree k).constr k f

@[simp] theorem onRoot_rt (f : RTree → V) (a : RTree) :
    onRoot k f (rt k a) = f a := by
  rw [onRoot, show rt k a = MonoidAlgebra.basis RTree k a by
    rw [MonoidAlgebra.basis_apply,rt,MonoidAlgebra.of_apply]]
  exact Module.Basis.constr_basis .. 

def onTree (k : Type) [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
    (f : Tree → W) : Forest k →ₗ[k] W :=
  Finsupp.linearCombination k f

@[simp] theorem onTree_basis (f : Tree → V) (t : Tree) :
    onTree k f (basisT k t) = f t := by
  simp [onTree, basisT]

@[elab_as_elim] theorem root_ind {P : Root k → Prop} (x : Root k)
    (basis : ∀ a, P (rt k a)) (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : k) a, P a → P (r • a)) : P x :=
  MonoidAlgebra.induction_on x basis add smul

@[elab_as_elim] theorem treeVec_ind {P : Forest k → Prop} (x : Forest k)
    (basis : ∀ a, P (basisT k a)) (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : k) a, P a → P (r • a)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => simpa using smul 0 _ (basis (forgetT 1))
  | add _ _ h g => exact add _ _ h g
  | single a b => simpa [basisT, Finsupp.smul_single] using smul b _ (basis a)

theorem root_ext {f g : Root k →ₗ[k] V} (h : ∀ a, f (rt k a) = g (rt k a)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using root_ind with
  | basis => apply h
  | add _ _ a b => rw [map_add,map_add,a,b]
  | smul _ _ a => rw [map_smul,map_smul,a]

theorem tree_ext {f g : Forest k →ₗ[k] V} (h : ∀ a, f (basisT k a) = g (basisT k a)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using treeVec_ind with
  | basis => apply h
  | add _ _ a b => rw [map_add,map_add,a,b]
  | smul _ _ a => rw [map_smul,map_smul,a]

def π (k : Type) [CommRing k] : Root k →ₗ[k] Forest k :=
  onRoot k (basisT k ∘ forgetT)

def M (k : Type) [CommRing k] : Root k →ₗ[k] Root k :=
  onRoot k (rt k ∘ parent)

@[simp] theorem π_rt (a : RTree) : π k (rt k a) = basisT k (forgetT a) := by
  simp [π]

@[simp] theorem M_rt (a : RTree) : M k (rt k a) = rt k (parent a) := by
  simp [M]

theorem π_surj : Function.Surjective (π k) := by
  intro x
  induction x using treeVec_ind with
  | basis t =>
    obtain ⟨a,rfl⟩ := forgetT_surj t
    exact ⟨_,π_rt _⟩
  | add _ _ a b =>
    obtain ⟨x,rfl⟩ := a
    obtain ⟨y,rfl⟩ := b
    exact ⟨x+y,map_add ..⟩
  | smul r _ a =>
    obtain ⟨x,rfl⟩ := a
    exact ⟨r • x, map_smul ..⟩

def s (k : Type) [CommRing k] : Root k := M k 1
def h (k : Type) [CommRing k] : Root k →ₗ[k] Root k :=
  M k - LinearMap.mul k _ (s k)

theorem h_def (x : Root k) : h k x = M k x - s k * x := rfl
@[simp] theorem h_one : h k 1 = 0 := by rw [h_def, mul_one,s, sub_self]
theorem M_def (x : Root k) : M k x = h k x + s k * x := (sub_add_cancel _ _).symm

theorem π_M (x y : Root k) : π k (M k x * y) = π k (x * M k y) := by
  induction x using root_ind with
  | add _ _ a b => simp only [map_add,add_mul,a,b]
  | smul _ _ a => simp only [map_smul,smul_mul_assoc,a]
  | basis x =>
    induction y using root_ind with
    | add _ _ a b => simp only [map_add,mul_add,a,b]
    | smul _ _ a => simp only [map_smul,mul_smul_comm,a]
    | basis y =>
      rw [M_rt, M_rt, mul_comm, ← map_mul, ← map_mul, π_rt, π_rt, forgetT_join]

theorem π_h (x y : Root k) : π k (h k x * y) = π k (x * h k y) := by
  rw [h_def,h_def,sub_mul,mul_sub,map_sub,map_sub,π_M,mul_assoc,mul_left_comm]

theorem π_h_zero (x : Root k) : π k (h k x) = 0 := by
  simpa using π_h x 1

/-- A linear functional descends precisely when its two values on each edge agree. -/
theorem descend (f : Root k →ₗ[k] V)
    (hf : ∀ a b, f (a * M k b) = f (b * M k a)) :
    ∃ g : Forest k →ₗ[k] V, ∀ x, g (π k x) = f x := by
  have e : ∀ a b, ReRoot a b → f (rt k a) = f (rt k b) := by
    intro a b hr
    induction hr with
    | refl => rfl
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
    | move a b => simpa only [graftR_eq_mul,map_mul,M_rt] using hf (rt k a) (rt k b)
  let g : Tree → V := Quotient.lift (fun a => f (rt k a)) e
  refine ⟨onTree k g,fun x => ?_⟩
  induction x using root_ind with
  | basis a => rw [π_rt,onTree_basis]; rfl
  | add _ _ a b => simp only [map_add,a,b]
  | smul _ _ a => simp only [map_smul,a]

section Model
variable {A : Type} [CommRing A] [Algebra k A]

/-- Evaluate each child recursively and take the product over the unordered bag. -/
def value (m : A → A) : RTree → A := fold (fun t => (t.map m).prod)

theorem value_node (m : A → A) (t : Multiset RTree) :
    value m (node t) = (t.map (m ∘ value m)).prod := by
  simp [value,fold_node,Multiset.map_map]

theorem value_children (m : A → A) (a : RTree) :
    value m a = (a.children.map (m ∘ value m)).prod := by
  simpa only [node_children] using value_node m a.children

@[simp] theorem value_parent (m : A → A) (a : RTree) :
    value m (parent a) = m (value m a) := by simp [parent,value_node]

@[simp] theorem value_one (m : A → A) : value m 1 = 1 := by
  rw [value_children]; simp

@[simp] theorem value_mul (m : A → A) (a b : RTree) :
    value m (a*b) = value m a * value m b := by
  rw [value_children m (a*b), children_mul,Multiset.map_add,Multiset.prod_add,
    ← value_children, ← value_children]

def evalRoot (m : A →ₗ[k] A) : Root k →ₐ[k] A :=
  MonoidAlgebra.lift k A RTree ⟨⟨value m, value_one m⟩, value_mul m⟩

@[simp] theorem evalRoot_rt (m : A →ₗ[k] A) (a : RTree) :
    evalRoot m (rt k a) = value m a := MonoidAlgebra.lift_of _ _

@[simp] theorem evalRoot_M (m : A →ₗ[k] A) (a : Root k) :
    evalRoot m (M k a) = m (evalRoot m a) := by
  induction a using root_ind with
  | basis => simp
  | add _ _ x y => simp only [map_add,x,y]
  | smul _ _ x => simp only [map_smul,x]

@[simp] theorem evalRoot_s (m : A →ₗ[k] A) :
    evalRoot m (s k) = m 1 := by simp [s]

theorem evalRoot_h (m : A →ₗ[k] A) (a : Root k) :
    evalRoot m (h k a) = m (evalRoot m a) - m 1 * evalRoot m a := by
  rw [h_def,map_sub,map_mul,evalRoot_M,evalRoot_s]

end Model
end Six
