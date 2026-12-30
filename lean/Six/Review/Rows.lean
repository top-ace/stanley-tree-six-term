module
public import Six.Review.Keys

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

/-! The public rows use only a finite list of sums and differences of
unit vectors. Opposite and zero rows are allowed. -/
variable (k : Type) [CommRing k]

def triple (a b c : Key) : Vec k :=
  singleton k (fuse (fuse b (grow a)) (grow c))

def row (a b c : Key) : Vec k :=
  triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
  triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne

def delta (f : Key → Vec k) (a : Key) := f (grow a) - f (fuse (grow keyOne) a)

def term (a b c : Key) : Vec k :=
  delta k (fun x => delta k (delta k (fun y => singleton k (fuse c (fuse x y)))) b) a

def supplement (a b c : Key) := term k a b c - term k b a c

def rows (n : ℕ) : Submodule k (Vec k) :=
  Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}

def more (n : ℕ) : Submodule k (Vec k) :=
  Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1+1=n ∧
    supplement k a b c = v}

def kernel (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
open StanleyM3 StanleyM3.RTree

theorem triple_code (a b c : RTree) :
    triple k (code a) (code b) (code c) = vec k (path (rt k a) (rt k b) (rt k c)) := by
  rw [triple,grow_code,grow_code,fuse_code,fuse_code,singleton_code,path,M_rt,M_rt,
    ← map_mul,← map_mul]

theorem row_code (a b c : RTree) :
    row k (code a) (code b) (code c) = vec k (six (rt k a) (rt k b) (rt k c)) := by
  simp only [row,← code_one,fuse_code,triple_code,six,map_add,map_sub,map_mul,map_one]

theorem delta_code {f : Key → Vec k} (g : Root k →ₗ[k] Vec k)
    (e : ∀ x, f (code x) = g (rt k x)) (a : RTree) :
    delta k f (code a) = g (h k (rt k a)) := by
  rw [delta,← code_one,grow_code,grow_code,fuse_code,e,e,
    h_def,s,map_mul (rt k),← M_rt (k := k) 1,map_one (rt k),M_rt,map_sub]

def lookup (a b : Root k) : Root k →ₗ[k] Vec k :=
  (vec k).toLinearMap.comp ((π k).comp (LinearMap.mul k _ (a*b)))

theorem lookup_def (a b c : Root k) :
    lookup k a b c = vec k (π k (a*b*c)) := rfl

theorem term_code (a b c : RTree) : term k (code a) (code b) (code c) =
    vec k (π k (rt k c * (h k (rt k a) * h k (h k (rt k b))))) := by
  let g := lookup k (rt k c) (h k (h k (rt k b)))
  have eq (x : RTree) :
      delta k (delta k (fun y => singleton k (fuse (code c) (fuse (code x) y)))) (code b) =
        g (rt k x) := by
    let w := lookup k (rt k c) (rt k x)
    have he (y) : singleton k (fuse (code c) (fuse (code x) (code y))) = w (rt k y) := by
      rw [fuse_code,fuse_code,singleton_code,map_mul (rt k),map_mul (rt k)]
      unfold w
      rw [lookup_def,mul_assoc]
    have h₁ := delta_code k (f := fun y => singleton k (fuse (code c) (fuse (code x) y))) w he
    rw [delta_code k (w.comp (h k)) h₁,LinearMap.comp_apply]
    unfold w g
    rw [lookup_def,lookup_def,mul_right_comm]
  rw [term,delta_code k g eq]
  unfold g
  rw [lookup_def,mul_right_comm,mul_assoc]

theorem supplement_code (a b c : RTree) :
    supplement k (code a) (code b) (code c) =
      vec k (extra (rt k a) (rt k b) (rt k c)) := by
  rw [supplement,term_code,term_code,extra,B,mul_sub,map_sub,map_sub]

theorem transfer_span (f : Family k) (g : Key → Key → Key → Vec k)
    (e : ∀ a b c, g (code a) (code b) (code c) = vec k (f (rt k a) (rt k b) (rt k c)))
    (P : ℕ → ℕ → ℕ → Prop) :
    (familySpan f (fun a b c => P a.order b.order c.order)).map (vec k).toLinearMap =
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ P a.1 b.1 c.1 ∧
      g a b c = v} := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply family_le
    intro a b c hp
    apply Submodule.subset_span
    exact ⟨_,_,_,real_code a,real_code b,real_code c,hp,e a b c⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,c,ha,hb,hc,hp,rfl⟩
  obtain ⟨a,rfl⟩ := of_real ha
  obtain ⟨b,rfl⟩ := of_real hb
  obtain ⟨c,rfl⟩ := of_real hc
  exact ⟨_,family_mem (a := a) (b := b) (c := c) hp,(e a b c).symm⟩

theorem rows_eq (n : ℕ) : (Jord k n).map (vec k).toLinearMap = rows k n :=
  transfer_span k six (row k) (row_code k) (fun a b c => a+b+c=n)

theorem more_eq (n : ℕ) : (Lord k n).map (vec k).toLinearMap = more k n :=
  transfer_span k extra (supplement k) (supplement_code k) (fun a b c => a+b+c+1=n)

theorem kernel_eq (n : ℕ) : (Kord k n).map (vec k).toLinearMap = kernel k n := by
  ext v
  obtain ⟨x,rfl⟩ := (vec k).surjective v
  rw [mem_vec,Kord,kernel,Submodule.mem_inf,Submodule.mem_inf,mem_space,
    LinearMap.mem_ker,LinearMap.mem_ker,cuts_vec]

theorem presentation (n : ℕ) : kernel k n = rows k n ⊔ more k n := by
  rw [← kernel_eq, presentation_order,Submodule.map_sup,rows_eq,more_eq]

theorem twice (n : ℕ) : ∀ v ∈ kernel k n, v+v ∈ rows k n := by
  rw [← kernel_eq,← rows_eq]
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨_,twice_order ha,map_add _ _ _⟩

theorem suffices_unit (n : ℕ) (h : IsUnit (2 : k)) : kernel k n = rows k n := by
  rw [← kernel_eq,← rows_eq,presentation_order_unit h]

theorem csf_rows (n : ℕ) : space ℚ n ⊓ LinearMap.ker csf = rows ℚ n := by
  rw [← rows_eq,← chrom_order]
  ext v
  obtain ⟨x,rfl⟩ := (vec ℚ).surjective v
  rw [mem_vec,Submodule.mem_inf,Submodule.mem_inf,mem_space,LinearMap.mem_ker,
    LinearMap.mem_ker,csf_vec]

end Six.Review
