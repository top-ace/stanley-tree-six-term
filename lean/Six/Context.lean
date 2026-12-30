module
public import Six.Spans
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! For necessity we use the largest ideal invisible to every closure modulo
a specified unrooted submodule. Stability follows from the edge identity. -/
variable {k : Type} [CommRing k] (V : Submodule k (Forest k))

def context : Ideal (Root k) where
  carrier := {x | ∀ c, π k (c*x) ∈ V}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb c
    rw [mul_add,map_add]
    exact V.add_mem (ha c) (hb c)
  smul_mem' := by
    intro r a ha c
    rw [smul_eq_mul, ← mul_assoc]
    exact ha (c*r)

theorem ctx_def (x : Root k) : x ∈ context V ↔ ∀ c, π k (c*x) ∈ V := Iff.rfl

theorem ctx_h {x : Root k} (hx : x ∈ context V) : h k x ∈ context V := by
  intro c
  rw [← π_h]
  exact hx _

theorem ctx_π {x : Root k} (hx : x ∈ context V) : π k x ∈ V := by
  simpa only [one_mul] using hx 1

theorem ctx_H (hv : J k ≤ V) (a b : Root k) : H a b ∈ context V := by
  intro c
  rw [← six_eq]
  exact hv (six_mem a b c)

theorem ctx_B (hv : L k ≤ V) (a b : Root k) : B a b ∈ context V :=
  fun c => hv (extra_mem a b c)

abbrev Ctx := Root k ⧸ context V
def q : Root k →ₐ[k] Ctx V := Ideal.Quotient.mkₐ k (context V)
theorem q_surj : Function.Surjective (q V) := Ideal.Quotient.mk_surjective
theorem q_zero {a : Root k} : q V a = 0 ↔ a ∈ context V := Ideal.Quotient.eq_zero_iff_mem

def hop : Ctx V →ₗ[k] Ctx V :=
  ((context V).restrictScalars k).liftQ ((q V).toLinearMap.comp (h k))
    (fun _ hx => (q_zero V).mpr (ctx_h V hx))

@[simp] theorem hop_q (a : Root k) : hop V (q V a) = q V (h k a) := rfl
@[simp] theorem hop_one : hop V 1 = 0 := by
  rw [← map_one (q V), hop_q, h_one, map_zero]

def τ : Ctx V →ₗ[k] Forest k ⧸ V :=
  ((context V).restrictScalars k).liftQ (V.mkQ.comp (π k))
    (fun _ hx => (Submodule.Quotient.mk_eq_zero V).mpr (ctx_π V hx))

@[simp] theorem τ_q (a : Root k) : τ V (q V a) = V.mkQ (π k a) := rfl

theorem τ_adj (a b : Ctx V) : τ V (hop V a * b) = τ V (a * hop V b) := by
  obtain ⟨x,rfl⟩ := q_surj V a
  obtain ⟨y,rfl⟩ := q_surj V b
  rw [hop_q,hop_q,← map_mul,← map_mul,τ_q,τ_q,π_h]

theorem τ_hop (a : Ctx V) : τ V (hop V a) = 0 := by simpa using τ_adj V a 1

theorem hop_six (hv : J k ≤ V) : Harvest.Six (hop V) where
  add := map_add _
  sub := map_sub _
  law := by
    intro a b
    obtain ⟨a,rfl⟩ := q_surj V a
    obtain ⟨b,rfl⟩ := q_surj V b
    have e := (q_zero V).mpr (ctx_H V hv a b)
    simp only [H,map_add,map_sub,map_mul,← hop_q] at e
    apply sub_eq_zero.mp
    convert e using 1
    ring

theorem hop_B (hv : L k ≤ V) (a b : Ctx V) : Harvest.B (hop V) a b = 0 := by
  obtain ⟨a,rfl⟩ := q_surj V a
  obtain ⟨b,rfl⟩ := q_surj V b
  have e := (q_zero V).mpr (ctx_B V hv a b)
  simpa only [Harvest.B,B,map_sub,map_mul,← hop_q] using e

end Six
