module
public import Six.Context

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Straightening for any operated commutative algebra satisfying the two
laws. Positive iterates can share all their surplus steps with one factor. -/
namespace Straighten
open Harvest
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable (u : A →ₗ[k] A) (t : A)

inductive Plain : A → Prop
  | pure (m : ℕ) : Plain (t^m)
  | push {a : A} (ha : Plain a) (i : ℕ) (hi : i ≠ 0) : Plain (a * u (t^i))

variable {u t}

theorem Plain.mul {a b : A} (ha : Plain u t a) (hb : Plain u t b) :
    Plain u t (a*b) := by
  induction hb with
  | pure n =>
    induction ha with
    | pure m => rw [← pow_add]; exact .pure _
    | push _ i hi ih => rw [mul_right_comm]; exact ih.push i hi
  | push _ i hi ih => rw [← mul_assoc]; exact ih.push i hi

def BasisWord (u : A →ₗ[k] A) (t a : A) : Prop :=
  Plain u t a ∨ ∃ b i j, Plain u t b ∧ i ≠ 0 ∧ a = b * u (iter u j (t^i))

def normal (u : A →ₗ[k] A) (t : A) : Submodule k A :=
  Submodule.span k {a | BasisWord u t a}

theorem plain_mem {a : A} (ha : Plain u t a) : a ∈ normal u t :=
  Submodule.subset_span (Or.inl ha)

theorem pure_mem (u : A →ₗ[k] A) (t : A) (m : ℕ) : t^m ∈ normal u t :=
  plain_mem (.pure m)

theorem marked_mem {a : A} (ha : Plain u t a) {i : ℕ} (hi : i ≠ 0) (j : ℕ) :
    a * u (iter u j (t^i)) ∈ normal u t :=
  Submodule.subset_span (Or.inr ⟨a,i,j,ha,hi,rfl⟩)

variable (hb : ∀ a b, Harvest.B u a b = 0)
include hb

theorem swap (a b : A) : u a * u (u b) = u (u a) * u b := by
  rw [mul_comm (u (u a))]
  exact sub_eq_zero.mp (hb a b)

theorem swap_iter (a b : A) (j l : ℕ) :
    u (iter u j a) * u (iter u l b) =
      u (iter u (j+l) a) * u b := by
  induction l generalizing j with
  | zero => rfl
  | succ l ih =>
    rw [iter,swap hb]
    rw [Nat.add_succ, ← Nat.succ_add]
    exact ih (j+1)

theorem words_mul {a b : A} (ha : BasisWord u t a) (hb' : BasisWord u t b) :
    a*b ∈ normal u t := by
  rcases ha with ha|⟨a,i,j,ha,hi,rfl⟩ <;> rcases hb' with hb'|⟨b,m,l,hb',hm,rfl⟩
  · exact plain_mem (ha.mul hb')
  · rw [← mul_assoc]; exact marked_mem (ha.mul hb') hm l
  · rw [mul_right_comm]; exact marked_mem (ha.mul hb') hi j
  rw [mul_mul_mul_comm, swap_iter hb,← mul_assoc,mul_right_comm]
  exact marked_mem ((ha.mul hb').push m hm) hi (j+l)

theorem normal_mul {a b : A} (ha : a ∈ normal u t) (hb' : b ∈ normal u t) :
    a*b ∈ normal u t := by
  induction ha, hb' using Submodule.span_induction₂ with
  | mem_mem _ _ h g => exact words_mul hb h g
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h g => rw [add_mul]; exact Submodule.add_mem _ h g
  | add_right _ _ _ _ _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

variable (hu : Harvest.Six u) (h1 : u 1 = 0)
include hu h1

theorem on_plain {a : A} (ha : Plain u t a) (j : ℕ) :
    u (iter u j a) ∈ normal u t := by
  suffices ∀ m l : ℕ, u (iter u l (a*t^m)) ∈ normal u t by simpa using this 0 j
  induction ha with
  | pure n =>
    intro m l
    rw [← pow_add]
    by_cases hn : n+m = 0
    · rw [hn,pow_zero]
      have e : u (iter u l 1) = 0 := by
        induction l with
        | zero => exact h1
        | succ l ih => rw [iter,ih,map_zero]
      rw [e]; exact Submodule.zero_mem _
    simpa using marked_mem (Plain.pure (u := u) (t := t) 0) hn l
  | @push b _ i hi ih =>
    intro m l
    rw [mul_right_comm,extract hu hb, mul_assoc b (t^m),← pow_add]
    apply Submodule.sub_mem
    · apply Submodule.add_mem
      · apply normal_mul hb (ih m l)
        simpa using plain_mem ((Plain.pure (u := u) (t := t) 0).push i hi)
      exact ih (m+i) (l+1)
    exact normal_mul hb (pure_mem _ _ _) (ih m (l+1))

omit h1 in
theorem raise_iter (a b : A) (j : ℕ) :
    u (a * u (iter u j b)) = u (iter u j (a * u b)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter,raise hu hb,ih,iter]

theorem normal_op {a : A} (ha : a ∈ normal u t) : u a ∈ normal u t := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with h|⟨a,i,j,h,hi,rfl⟩
    · exact on_plain hb hu h1 h 0
    rw [raise_iter hb hu]
    exact on_plain hb hu h1 (h.push i hi) j
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

theorem all (p : Root k →ₐ[k] A) (ht : p (Six.s k) = t)
    (hp : ∀ x, p (Six.h k x) = u (p x)) (x : Root k) : p x ∈ normal u t := by
  induction x using root_ind with
  | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r _ a => rw [map_smul]; exact Submodule.smul_mem _ r a
  | basis x =>
    induction x using branches_induction with
    | one => rw [map_one,map_one]; simpa using pure_mem u t 0
    | step a b ha hh =>
      rw [map_mul,← M_rt,M_def,map_mul,map_add,hp,map_mul,ht]
      exact normal_mul hb ha (Submodule.add_mem _ (normal_op hb hu h1 hh)
        (normal_mul hb (by simpa using pure_mem u t 1) hh))

end Straighten
end Six
