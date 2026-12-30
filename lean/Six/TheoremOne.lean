module
public import Six.Grade

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Fixed-order presentation. All three generators' arguments are actual
unweighted rooted trees, including repeated and singleton inputs. -/
variable {k : Type} [CommRing k] {n : ℕ}

def Kord (k : Type) [CommRing k] (n : ℕ) := grade k n ⊓ LinearMap.ker (U k)
def Jord (k : Type) [CommRing k] (n : ℕ) :=
  familySpan (k := k) six (fun a b c => a.order+b.order+c.order = n)
def Lord (k : Type) [CommRing k] (n : ℕ) :=
  familySpan (k := k) extra (fun a b c => a.order+b.order+c.order+1 = n)

theorem family_order {f : Family k} {size : RTree → RTree → RTree → ℕ}
    (hf : ∀ a b c, f (rt k a) (rt k b) (rt k c) ∈ grade k (size a b c)) (n : ℕ) :
    familySpan f (fun a b c => size a b c = n) = grade k n ⊓ fullSpan f := by
  apply le_antisymm
  · apply family_le
    intro a b c h
    subst n
    exact ⟨hf a b c, family_mem trivial⟩
  rintro v ⟨hv,hm⟩
  rw [← grade_iff.mp hv]
  clear hv
  induction hm using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,_,rfl⟩ := h
    rw [project_grade (hf a b c)]
    split
    · exact family_mem ‹_›
    exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ x y => rw [map_add]; exact Submodule.add_mem _ x y
  | smul r _ _ x => rw [map_smul]; exact Submodule.smul_mem _ r x

theorem Jord_eq : Jord k n = grade k n ⊓ J k :=
  family_order (size := fun a b c => a.order+b.order+c.order) six_grade n

theorem Lord_eq : Lord k n = grade k n ⊓ L k :=
  family_order (size := fun a b c => a.order+b.order+c.order+1) extra_grade n

theorem project_closed {f : Family k} {size : RTree → RTree → RTree → ℕ}
    (hf : ∀ a b c, f (rt k a) (rt k b) (rt k c) ∈ grade k (size a b c))
    {v : Forest k} (hv : v ∈ fullSpan f) (n : ℕ) :
    project k n v ∈ grade k n ⊓ fullSpan f := by
  refine ⟨⟨_,rfl⟩,?_⟩
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,_,rfl⟩ := h
    rw [project_grade (hf a b c)]
    split
    · exact family_mem trivial
    exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ x y => rw [map_add]; exact Submodule.add_mem _ x y
  | smul r _ _ x => rw [map_smul]; exact Submodule.smul_mem _ r x

theorem project_J {v : Forest k} (hv : v ∈ J k) (n : ℕ) : project k n v ∈ Jord k n := by
  rw [Jord_eq]
  exact project_closed (size := fun a b c => a.order+b.order+c.order) six_grade hv n

theorem project_L {v : Forest k} (hv : v ∈ L k) (n : ℕ) : project k n v ∈ Lord k n := by
  rw [Lord_eq]
  exact project_closed (size := fun a b c => a.order+b.order+c.order+1) extra_grade hv n

theorem Jord_le : Jord k n ≤ Kord k n := by
  rw [Jord_eq]
  exact inf_le_inf_left _ J_ker

theorem Lord_le : Lord k n ≤ Kord k n := by
  rw [Lord_eq]
  exact inf_le_inf_left _ L_ker

theorem twice_order {v : Forest k} (hv : v ∈ Kord k n) : v+v ∈ Jord k n := by
  rw [Jord_eq]
  exact ⟨Submodule.add_mem _ hv.1 hv.1, twice_ker hv.2⟩

/-- Theorem 1.1 over a commutative coefficient ring. -/
theorem presentation_order (k : Type) [CommRing k] (n : ℕ) :
    Kord k n = Jord k n ⊔ Lord k n := by
  refine le_antisymm ?_ (sup_le Jord_le Lord_le)
  rintro v ⟨hv,hm⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (ker_le_both hm)
  exact Submodule.mem_sup.mpr ⟨_,project_J ha n,_,project_L hb n,
    (map_add _ _ _).symm.trans (grade_iff.mp hv)⟩

theorem presentation_order_unit (h₂ : IsUnit (2 : k)) (n : ℕ) :
    Kord k n = Jord k n := by rw [Jord_eq,Kord,presentation_unit h₂]

theorem presentation_order_field {K : Type} [Field K] (h₂ : (2 : K) ≠ 0) (n : ℕ) :
    Kord K n = Jord K n := presentation_order_unit (isUnit_iff_ne_zero.mpr h₂) n

theorem chrom_order (n : ℕ) : grade ℚ n ⊓ LinearMap.ker chrom = Jord ℚ n := by
  rw [Jord_eq,chrom_presentation]

theorem presentation_integral (n : ℕ) :
    (∀ v ∈ Kord ℤ n, v+v ∈ Jord ℤ n) ∧ Jord ℤ n ≤ Kord ℤ n ∧
    Kord ℤ n = Jord ℤ n ⊔ Lord ℤ n :=
  ⟨fun _ => twice_order, Jord_le, presentation_order ℤ n⟩

end Six
