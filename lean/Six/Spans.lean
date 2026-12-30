module
public import Six.Relations

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

variable {k : Type} [CommRing k]
abbrev Family (k : Type) [CommRing k] := Root k → Root k → Root k → Forest k

structure Tri (f : Family k) : Prop where
  add₁ : ∀ a x b c, f (a+x) b c = f a b c + f x b c
  sc₁ : ∀ (r : k) a b c, f (r • a) b c = r • f a b c
  add₂ : ∀ a b x c, f a (b+x) c = f a b c + f a x c
  sc₂ : ∀ (r : k) a b c, f a (r • b) c = r • f a b c
  add₃ : ∀ a b c x, f a b (c+x) = f a b c + f a b x
  sc₃ : ∀ (r : k) a b c, f a b (r • c) = r • f a b c

theorem tri_six : Tri (k := k) six := by
  constructor <;> intros <;>
    simp only [six_eq,H,map_add,add_mul,mul_add,map_smul,smul_mul_assoc,mul_smul_comm,
      mul_sub,map_sub,smul_sub,smul_add] <;> abel

theorem tri_extra : Tri (k := k) extra := by
  constructor <;> intros <;>
    simp only [extra,B,map_add,add_mul,mul_add,map_smul,smul_mul_assoc,mul_smul_comm,
      mul_sub,map_sub,smul_sub] <;> abel

/-- Orders are imposed on basis triples, before taking a span. -/
def familySpan (f : Family k) (P : RTree → RTree → RTree → Prop) : Submodule k (Forest k) :=
  Submodule.span k {v | ∃ a b c, P a b c ∧ f (rt k a) (rt k b) (rt k c) = v}

theorem family_mem {f : Family k} {P : RTree → RTree → RTree → Prop} {a b c : RTree}
    (hp : P a b c) : f (rt k a) (rt k b) (rt k c) ∈ familySpan f P :=
  Submodule.subset_span ⟨a,b,c,hp,rfl⟩

theorem family_le {f : Family k} {P : RTree → RTree → RTree → Prop}
    {V : Submodule k (Forest k)}
    (H : ∀ a b c, P a b c → f (rt k a) (rt k b) (rt k c) ∈ V) :
    familySpan f P ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,c,hp,rfl⟩
  exact H a b c hp

def fullSpan (f : Family k) := familySpan f (fun _ _ _ => True)

theorem Tri.mem {f : Family k} (hf : Tri f) (a b c : Root k) : f a b c ∈ fullSpan f := by
  induction a using root_ind with
  | add _ _ x y => rw [hf.add₁]; exact Submodule.add_mem _ x y
  | smul r _ x => rw [hf.sc₁]; exact Submodule.smul_mem _ r x
  | basis a =>
    induction b using root_ind with
    | add _ _ x y => rw [hf.add₂]; exact Submodule.add_mem _ x y
    | smul r _ x => rw [hf.sc₂]; exact Submodule.smul_mem _ r x
    | basis b =>
      induction c using root_ind with
      | add _ _ x y => rw [hf.add₃]; exact Submodule.add_mem _ x y
      | smul r _ x => rw [hf.sc₃]; exact Submodule.smul_mem _ r x
      | basis c => exact family_mem trivial

def J (k : Type) [CommRing k] : Submodule k (Forest k) := fullSpan six
def L (k : Type) [CommRing k] : Submodule k (Forest k) := fullSpan extra
def both (k : Type) [CommRing k] : Submodule k (Forest k) := J k ⊔ L k

theorem six_mem (a b c : Root k) : six a b c ∈ J k := tri_six.mem a b c 
theorem extra_mem (a b c : Root k) : extra a b c ∈ L k := tri_extra.mem a b c

theorem J_ker : J k ≤ LinearMap.ker (U k) :=
  family_le (fun _ _ _ _ => LinearMap.mem_ker.mpr (U_six ..))

theorem L_ker : L k ≤ LinearMap.ker (U k) :=
  family_le (fun _ _ _ _ => LinearMap.mem_ker.mpr (U_extra ..))

theorem both_ker : both k ≤ LinearMap.ker (U k) := sup_le J_ker L_ker

theorem twice_L {x : Forest k} (hx : x ∈ L k) : x + x ∈ J k := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,b,c,_,rfl⟩ := hv
    rw [twice_extra]
    exact (J k).add_mem ((J k).sub_mem (six_mem _ _ _) (six_mem _ _ _))
      ((J k).sub_mem (six_mem _ _ _) (six_mem _ _ _))
  | zero => simp
  | add x y _ _ a b => rw [add_add_add_comm]; exact (J k).add_mem a b
  | smul r x _ a => rw [← smul_add]; exact (J k).smul_mem r a

theorem twice_both {x : Forest k} (hx : x ∈ both k) : x + x ∈ J k := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_add_add_comm]; exact (J k).add_mem ((J k).add_mem ha ha) (twice_L hb)

end Six
