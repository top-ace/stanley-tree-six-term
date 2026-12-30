module
public import Six

/-!
# Graph statements for independent checking

Every statement below is a self-contained Lean expression. Only proof terms
use the project. The local definitions repeat intentionally, so one statement
can be copied into a separate file with only Mathlib imports.

Raw graphs have vertex type Fin n. Label is their quotient by graph
isomorphism. Changing a representative does not change an observation.
The omitted-root polynomial in a Key uses the actual component size as
its variable index. The cut and differential coordinates use size minus one.
The name of an actual rooted tree carries no additional observations.

The two operations on keys are specified by graph theorems at the start.
A vertex subset of a tree induces a tree exactly when it is connected.
Variables in the generating families range only over names realized by
finite unweighted simple trees. Every coefficient ring below is explicit.
-/

@[expose] public section
noncomputable section
open SimpleGraph Module
open scoped Classical

namespace Referee

/-- The rooted name distinguishes exactly the root-preserving isomorphism classes. -/
theorem GraphNames :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let keyOne : Key := (1,1)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let name (a : Key) : Option Label :=
    if e : real a then some (Quot.mk iso e.choose) else none
  ∀ (g l : Raw) (i : Fin g.1) (j : Fin l.1),
    (key g i = key l j ↔ ∃ e : g.2.val ≃g l.2.val, e i = j) ∧
    (Quot.mk iso g = Quot.mk iso l ↔ Nonempty (g.2.val ≃g l.2.val)) ∧
    name (key g i) = some (Quot.mk iso g) ∧
    size (Quot.mk iso g) = g.1 ∧ (key g i = keyOne ↔ g.1 = 1) := by
  exact Six.Review.public_key

/-- The rooted product identifies two roots and introduces no other adjacency. -/
theorem RootProduct :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let glued (g h : Raw) (i : Fin g.1) (j : Fin h.1) (a : Key) : Prop :=
    ∃ (f : Raw) (l : Fin g.1 → Fin f.1) (r : Fin h.1 → Fin f.1),
      Function.Injective l ∧ Function.Injective r ∧ l i = r j ∧
      (∀ x y, l x = r y → x = i ∧ y = j) ∧
      (∀ z, (∃ x, l x = z) ∨ (∃ y, r y = z)) ∧
      (∀ x y, f.2.val.Adj (l x) (l y) ↔ g.2.val.Adj x y) ∧
      (∀ x y, f.2.val.Adj (r x) (r y) ↔ h.2.val.Adj x y) ∧
      (∀ x y, x ≠ i → y ≠ j → ¬ f.2.val.Adj (l x) (r y)) ∧ key f (l i) = a
  ∀ (g h : Raw) (i : Fin g.1) (j : Fin h.1),
    glued g h i j (fuse (key g i) (key h j)) := by
  exact Six.Review.public_glue

/-- The new root is a new vertex whose only neighbor is the previous root. -/
theorem NewParent :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let pendant (g : Raw) (i : Fin g.1) (a : Key) : Prop :=
    ∃ (f : Raw) (l : Fin g.1 → Fin f.1) (v : Fin f.1),
      Function.Injective l ∧ (∀ x, l x ≠ v) ∧ (∀ z, z = v ∨ ∃ x, l x = z) ∧
      (∀ x y, f.2.val.Adj (l x) (l y) ↔ g.2.val.Adj x y) ∧
      (∀ x, f.2.val.Adj v (l x) ↔ x = i) ∧ key f v = a
  ∀ (g : Raw) (i : Fin g.1),
    pendant g i (grow (key g i)) := by
  exact Six.Review.public_pendant

/-- Theorem 1.1. Arbitrary commutative rings, including the integers. -/
theorem Presentation (k : Type) [CommRing k] (n : ℕ) :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let Vec (R : Type) [CommRing R] := Label →₀ R
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  -- Applying delta to a linear observation means precomposing with h.
  let delta (k : Type) [CommRing k] (f : Key → Vec k) (a : Key) := f (grow a) - f (fuse (grow keyOne) a)
  -- One h in the first slot and two successive applications in the second.
  let term (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    delta k (fun x => delta k (delta k (fun y => singleton k (fuse c (fuse x y)))) b) a
  let supplement (k : Type) [CommRing k] (a b c : Key) := term k a b c - term k b a c
  let more (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1+1=n ∧
      supplement k a b c = v}
  let size (t : Label) := t.out.1
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let kernel (k : Type) [CommRing k] (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
  (∀ v ∈ kernel k n, v+v ∈ rows k n) ∧ rows k n ≤ kernel k n ∧
  kernel k n = rows k n ⊔ more k n ∧ (IsUnit (2 : k) → kernel k n = rows k n) := by
  exact Six.Review.mainPresentation k n

/-- Field form of Theorem 1.1 for formal cut coordinates. -/
theorem OverFields :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let Vec (R : Type) [CommRing R] := Label →₀ R
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  -- Applying delta to a linear observation means precomposing with h.
  let delta (k : Type) [CommRing k] (f : Key → Vec k) (a : Key) := f (grow a) - f (fuse (grow keyOne) a)
  -- One h in the first slot and two successive applications in the second.
  let term (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    delta k (fun x => delta k (delta k (fun y => singleton k (fuse c (fuse x y)))) b) a
  let supplement (k : Type) [CommRing k] (a b c : Key) := term k a b c - term k b a c
  let more (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1+1=n ∧
      supplement k a b c = v}
  let size (t : Label) := t.out.1
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let kernel (k : Type) [CommRing k] (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
  ∀ (k : Type) [Field k] (n : ℕ),
    kernel k n = rows k n ⊔ more k n ∧ ((2:k) ≠ 0 → kernel k n = rows k n) := by
  exact Six.Review.fieldPresentation

/-- The ordinary countable coloring alphabet over the rationals. Integral zero test included. -/
theorem OrdinaryCSF (n : ℕ) :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let Vec (R : Type) [CommRing R] := Label →₀ R
  let size (t : Label) := t.out.1
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let columnX (t : Label) : MvPowerSeries ℕ+ ℚ :=
    let g := t.out
    fun d => ↑(Nat.card {f : Fin g.1 → ℕ+ //
      (∀ v w, g.2.val.Adj v w → f v ≠ f w) ∧
      (∑ v, Finsupp.single (f v) (1 : ℕ)) = d})
  let csf : Vec ℚ →ₗ[ℚ] MvPowerSeries ℕ+ ℚ :=
    Finsupp.linearCombination ℚ columnX
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  space ℚ n ⊓ LinearMap.ker csf = rows ℚ n ∧
  (∀ v : Vec ℚ, csf v = 0 ↔ cuts ℚ v = 0) ∧
  (∀ v : Vec ℤ, csf (Finsupp.mapRange (fun r : ℤ => (r : ℚ)) Int.cast_zero v) = 0 ↔
    cuts ℤ v = 0) := by
  exact Six.Review.ordinary n

/-- The cut-image quotient is free on n-1 coordinates over every commutative ring. -/
theorem FreeCokernel (k : Type) [CommRing k] (n : ℕ) (hn : 1 ≤ n) :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  let Vec (R : Type) [CommRing R] := Label →₀ R
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let W := MvPolynomial.weightedHomogeneousSubmodule k Nat.succ n
  let image := (space k n).map (cuts k)
  image ≤ W ∧ Nonempty ((W ⧸ image.comap W.subtype) ≃ₗ[k] (Fin (n-1) → k)) := by
  exact Six.Review.public_image k n hn

/-- The numerical cut rank over integral domains, including every field. -/
theorem CutRank :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  let Vec (R : Type) [CommRing R] := Label →₀ R
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  ∀ (k : Type) [CommRing k] [IsDomain k] (n : ℕ) (_hn : 1 ≤ n),
    finrank k ((space k n).map (cuts k)) + (n-1) = Nat.card (Nat.Partition n) := by
  exact Six.Review.imageRank

/-- Theorem 1.2. The displayed signed expression is proved nonnegative before use as a dimension. -/
theorem Index (n : ℕ) (hn : 1 ≤ n) :
  let countP (m : ℕ) := Nat.card (Nat.Partition m)
  -- The half-weight partition number is zero if the weight is odd.
  let signedD (n : ℕ) : ℤ :=
    if n = 1 then 0 else (countP (n-1) : ℤ) - countP (n-2) +
      (if (n-2)%2 = 0 then (countP ((n-2)/2) : ℤ) else 0) -
      1 - ((n/2).choose 2 : ℤ)
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  let Vec (R : Type) [CommRing R] := Label →₀ R
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let kernel (k : Type) [CommRing k] (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  let subSix (n : ℕ) := (rows ℤ n).comap (kernel ℤ n).subtype
  let Coker (n : ℕ) := (kernel ℤ n) ⧸ subSix n
  0 ≤ signedD n ∧ Nonempty (Coker n ≃+ (Fin (signedD n).toNat → ZMod 2)) ∧
  Nat.card (Coker n) = 2 ^ (signedD n).toNat ∧ (signedD n = 0 ↔ n ≤ 9) ∧
  signedD 1 = 0 ∧ signedD 10 = 2 ∧ (10 ≤ n → 0 < signedD n) := by
  exact Six.Review.public_index n hn

/-- Corollary 4.2. Primitive ambient summand, saturation and the two compatible integral bases. -/
theorem Smith (n : ℕ) (hn : 1 ≤ n) :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  let Level (n : ℕ) := {t : Label // size t = n}
  let Vec (R : Type) [CommRing R] := Label →₀ R
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let kernel (k : Type) [CommRing k] (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
  let countP (m : ℕ) := Nat.card (Nat.Partition m)
  -- The half-weight partition number is zero if the weight is odd.
  let signedD (n : ℕ) : ℤ :=
    if n = 1 then 0 else (countP (n-1) : ℤ) - countP (n-2) +
      (if (n-2)%2 = 0 then (countP ((n-2)/2) : ℤ) else 0) -
      1 - ((n/2).choose 2 : ℤ)
  (∃ p : Vec ℤ →ₗ[ℤ] kernel ℤ n, ∀ x : kernel ℤ n, p x.val = x) ∧
  (∀ v ∈ space ℤ n, v ∈ kernel ℤ n ↔ ∃ c : ℤ, c ≠ 0 ∧ c • v ∈ rows ℤ n) ∧
  ∃ (r : ℕ) (b : Basis (Fin r) ℤ (kernel ℤ n)) (c : Basis (Fin r) ℤ (rows ℤ n))
    (a : Fin r → ℤ),
    r + countP n = Nat.card (Level n) + (n-1) ∧
    (∀ i, (c i).val = a i • (b i).val) ∧
    (∀ i, (a i).natAbs = 1 ∨ (a i).natAbs = 2) ∧
    (Finset.univ.filter (fun i => (a i).natAbs = 1)).card = r - (signedD n).toNat ∧
    (Finset.univ.filter (fun i => (a i).natAbs = 2)).card = (signedD n).toNat := by
  exact Six.Review.public_smith n hn

/-- Corollary 4.3. Existence of the recursive evaluation and of root choices is included. -/
theorem Membership (n : ℕ) (hn : 2 ≤ n) :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  let Vec (R : Type) [CommRing R] := Label →₀ R
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let name (a : Key) : Option Label :=
    if e : real a then some (Quot.mk iso e.choose) else none
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  let Poly := MvPolynomial ℕ (ZMod 2)
  -- Index i corresponds to the part i+1. This is a derivation, not a variable substitution.
  let derivative : Poly →ₗ[ZMod 2] Poly :=
    (MvPolynomial.mkDerivation (ZMod 2) (fun i : ℕ => (MvPolynomial.X (i+1) : Poly))).toLinearMap
  let rules (b : Key → Poly) :=
    b keyOne = 1 ∧ ∀ x y, real x → real y →
      b (fuse x (grow y)) = b x * (MvPolynomial.X 0 * b y + derivative (b y))
  let roots (v : Vec ℤ) (f : Label → Key) :=
    ∀ x ∈ v.support, name (f x) = some x
  let binary (v : Vec ℤ) (b : Key → Poly) (f : Label → Key) : Poly :=
    ∑ x ∈ v.support, (v x : ZMod 2) • b (f x)
  (∃ b, rules b) ∧ (∃ f : Label → Key, ∀ t, name (f t) = some t) ∧
  ∀ v ∈ space ℤ n, ∀ b f, rules b → roots v f →
    (v ∈ rows ℤ n ↔ cuts ℤ v = 0 ∧
      ∃ p : Poly, MvPolynomial.IsWeightedHomogeneous Nat.succ p (n-2) ∧
        derivative p = binary v b f) ∧
    ∀ c g, rules c → roots v g →
      ∃ p : Poly, MvPolynomial.IsWeightedHomogeneous Nat.succ p (n-2) ∧
        derivative p = binary v b f - binary v c g := by
  exact Six.Review.criterion n hn

/-- Theorem 1.3. The dimension is that of the statistics. The unrestricted score map is injective. -/
theorem ProperSubtrees (n k : ℕ) (hk : 3 ≤ k) (hkn : k < n) :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  let Level (n : ℕ) := {t : Label // size t = n}
  let degreeOnes (a : Label) : ℕ :=
    let g := a.out
    ∑ x : Fin g.1, if g.2.val.degree x = 1 then 1 else 0
  let finLabel {X : Type} [Fintype X] (G : SimpleGraph X) (hg : G.IsTree) : Label :=
    let e := SimpleGraph.Iso.map (Fintype.equivFin X) G
    Quot.mk iso ⟨Fintype.card X,_,e.isTree_iff.mp hg⟩
  let scoreOn (k : ℕ) (f : Level k → ℚ) (t : Label) : ℚ :=
    if e : size t = k then f ⟨t,e⟩ else 0
  -- The summation index is a vertex set. Isomorphic sets are counted separately.
  let subtreeTotal (n k : ℕ) (f : Level k → ℚ) (x : Level n) : ℚ :=
    let g := x.val.out
    ∑ s : {s : Set (Fin g.1) // (g.2.val.induce s).IsTree},
      scoreOn k f (finLabel (g.2.val.induce s.val) s.property)
  let columnX (t : Label) : MvPowerSeries ℕ+ ℚ :=
    let g := t.out
    fun d => ↑(Nat.card {f : Fin g.1 → ℕ+ //
      (∀ v w, g.2.val.Adj v w → f v ≠ f w) ∧
      (∑ v, Finsupp.single (f v) (1 : ℕ)) = d})
  let readable (n : ℕ) (v : Level n → ℚ) :=
    ∃ ℓ : MvPowerSeries ℕ+ ℚ →ₗ[ℚ] ℚ, ∀ x : Level n, ℓ (columnX x.val) = v x
  let stats (n k : ℕ) : Set (Level n → ℚ) :=
    {g | (∃ f : Level k → ℚ, subtreeTotal n k f = g) ∧ readable n g}
  (∀ f : Level k → ℚ, readable n (subtreeTotal n k f) ↔
    ∀ x y : Level k, degreeOnes x.val = degreeOnes y.val → f x = f y) ∧
  Function.Injective (subtreeTotal n k) ∧
  finrank ℚ (Submodule.span ℚ (stats n k)) = k-2 := by
  exact Six.Review.public_classification n k hk hkn

/-- The defect over any commutative ring. The quotient is taken inside the cut kernel. -/
theorem CoefficientChange :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let Vec (R : Type) [CommRing R] := Label →₀ R
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  let size (t : Label) := t.out.1
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let kernel (k : Type) [CommRing k] (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
  let countP (m : ℕ) := Nat.card (Nat.Partition m)
  -- The half-weight partition number is zero if the weight is odd.
  let signedD (n : ℕ) : ℤ :=
    if n = 1 then 0 else (countP (n-1) : ℤ) - countP (n-2) +
      (if (n-2)%2 = 0 then (countP ((n-2)/2) : ℤ) else 0) -
      1 - ((n/2).choose 2 : ℤ)
  ∀ (k : Type) [CommRing k] (n : ℕ) (_hn : 1 ≤ n),
    Nonempty ((@HasQuotient.Quotient (↥(kernel k n)) _ (Submodule.hasQuotient (R:=k))
      ((rows k n).comap (kernel k n).subtype)) ≃ₗ[k]
      (Fin (signedD n).toNat → (k ⧸ Ideal.span ({(2:k)} : Set k)))) := by
  exact Six.Review.public_change

/-- One family of binary tests works for every coefficient ring, with arbitrary legal roots. -/
theorem UniformTests (n : ℕ) (hn : 1 ≤ n) :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let Vec (R : Type) [CommRing R] := Label →₀ R
  let size (t : Label) := t.out.1
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let name (a : Key) : Option Label :=
    if e : real a then some (Quot.mk iso e.choose) else none
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  let kernel (k : Type) [CommRing k] (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
  let countP (m : ℕ) := Nat.card (Nat.Partition m)
  -- The half-weight partition number is zero if the weight is odd.
  let signedD (n : ℕ) : ℤ :=
    if n = 1 then 0 else (countP (n-1) : ℤ) - countP (n-2) +
      (if (n-2)%2 = 0 then (countP ((n-2)/2) : ℤ) else 0) -
      1 - ((n/2).choose 2 : ℤ)
  let Poly := MvPolynomial ℕ (ZMod 2)
  -- Index i corresponds to the part i+1. This is a derivation, not a variable substitution.
  let derivative : Poly →ₗ[ZMod 2] Poly :=
    (MvPolynomial.mkDerivation (ZMod 2) (fun i : ℕ => (MvPolynomial.X (i+1) : Poly))).toLinearMap
  let rules (b : Key → Poly) :=
    b keyOne = 1 ∧ ∀ x y, real x → real y →
      b (fuse x (grow y)) = b x * (MvPolynomial.X 0 * b y + derivative (b y))
  ∃ L : Poly →ₗ[ZMod 2] (Fin (signedD n).toNat → ZMod 2),
  (∀ p, L (derivative p) = 0) ∧
  ∀ (k : Type) [CommRing k],
    let q := Ideal.Quotient.mk (Ideal.span ({(2:k)} : Set k))
    ∃ t : Vec k →ₗ[k] (Fin (signedD n).toNat → k ⧸ Ideal.span ({(2:k)} : Set k)),
      (∀ (v : Vec k) (b : Key → Poly) (f : Label → Key), rules b →
        (∀ x ∈ v.support, name (f x) = some x) →
        ∀ i, t v i = ∑ x ∈ v.support, if L (b (f x)) i = 0 then 0 else q (v x)) ∧
      (∀ v ∈ space k n, v ∈ rows k n ↔ cuts k v = 0 ∧ t v = 0) ∧
      (∀ y, ∃ v ∈ kernel k n, t v = y) := by
  exact Six.Review.public_probes n hn

/-- No shorter list of additive binary tests can suffice on the integral cut kernel. -/
theorem TestMinimum :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let Vec (R : Type) [CommRing R] := Label →₀ R
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  let size (t : Label) := t.out.1
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let kernel (k : Type) [CommRing k] (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
  let countP (m : ℕ) := Nat.card (Nat.Partition m)
  -- The half-weight partition number is zero if the weight is odd.
  let signedD (n : ℕ) : ℤ :=
    if n = 1 then 0 else (countP (n-1) : ℤ) - countP (n-2) +
      (if (n-2)%2 = 0 then (countP ((n-2)/2) : ℤ) else 0) -
      1 - ((n/2).choose 2 : ℤ)
  ∀ (n : ℕ) (_hn : 1 ≤ n) (r : ℕ) (t : kernel ℤ n →+ (Fin r → ZMod 2))
    (_ht : ∀ v : kernel ℤ n, t v = 0 → v.val ∈ rows ℤ n),
    (signedD n).toNat ≤ r := by
  exact Six.Review.public_lower

/-- The full-tree endpoint is different from the proper-subtree statement. -/
theorem WholeTree (n : ℕ) (hn : 1 ≤ n) :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  let Level (n : ℕ) := {t : Label // size t = n}
  let finLabel {X : Type} [Fintype X] (G : SimpleGraph X) (hg : G.IsTree) : Label :=
    let e := SimpleGraph.Iso.map (Fintype.equivFin X) G
    Quot.mk iso ⟨Fintype.card X,_,e.isTree_iff.mp hg⟩
  let scoreOn (k : ℕ) (f : Level k → ℚ) (t : Label) : ℚ :=
    if e : size t = k then f ⟨t,e⟩ else 0
  -- The summation index is a vertex set. Isomorphic sets are counted separately.
  let subtreeTotal (n k : ℕ) (f : Level k → ℚ) (x : Level n) : ℚ :=
    let g := x.val.out
    ∑ s : {s : Set (Fin g.1) // (g.2.val.induce s).IsTree},
      scoreOn k f (finLabel (g.2.val.induce s.val) s.property)
  let columnX (t : Label) : MvPowerSeries ℕ+ ℚ :=
    let g := t.out
    fun d => ↑(Nat.card {f : Fin g.1 → ℕ+ //
      (∀ v w, g.2.val.Adj v w → f v ≠ f w) ∧
      (∑ v, Finsupp.single (f v) (1 : ℕ)) = d})
  let readable (n : ℕ) (v : Level n → ℚ) :=
    ∃ ℓ : MvPowerSeries ℕ+ ℚ →ₗ[ℚ] ℚ, ∀ x : Level n, ℓ (columnX x.val) = v x
  let stats (n k : ℕ) : Set (Level n → ℚ) :=
    {g | (∃ f : Level k → ℚ, subtreeTotal n k f = g) ∧ readable n g}
  (∀ f : Level n → ℚ, subtreeTotal n n f = f) ∧
  finrank ℚ (Submodule.span ℚ (stats n n)) + (n-1) = Nat.card (Nat.Partition n) := by
  exact Six.Review.public_full n hn

/-- Theorem 1.4. A single list of length-four corrections works over all rings. True adds a parent, false adds a leaf. -/
theorem WordBasis (n : ℕ) (hn : 1 ≤ n) :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let keyOne : Key := (1,1)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let name (a : Key) : Option Label :=
    if e : real a then some (Quot.mk iso e.choose) else none
  let Vec (R : Type) [CommRing R] := Label →₀ R
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  -- Applying delta to a linear observation means precomposing with h.
  let delta (k : Type) [CommRing k] (f : Key → Vec k) (a : Key) := f (grow a) - f (fuse (grow keyOne) a)
  -- One h in the first slot and two successive applications in the second.
  let term (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    delta k (fun x => delta k (delta k (fun y => singleton k (fuse c (fuse x y)))) b) a
  let supplement (k : Type) [CommRing k] (a b c : Key) := term k a b c - term k b a c
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let kernel (k : Type) [CommRing k] (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
  let countP (m : ℕ) := Nat.card (Nat.Partition m)
  -- The half-weight partition number is zero if the weight is odd.
  let signedD (n : ℕ) : ℤ :=
    if n = 1 then 0 else (countP (n-1) : ℤ) - countP (n-2) +
      (if (n-2)%2 = 0 then (countP ((n-2)/2) : ℤ) else 0) -
      1 - ((n/2).choose 2 : ℤ)
  let armKey (w : List Bool) : Key :=
    w.foldr (fun b a => if b then grow a else fuse (grow keyOne) a) keyOne
  let wordVector (k : Type) [CommRing k] (w : List Bool) : Vec k := singleton k (armKey w)
  let quartic (k : Type) [CommRing k] (u v : List Bool) :=
      wordVector k (u++[true,false,true,true]++v) - wordVector k (u++[true,false,true,false]++v)
      - wordVector k (u++[true,true,false,true]++v) + wordVector k (u++[true,true,false,false]++v)
      - wordVector k (u++[false,false,true,true]++v) + wordVector k (u++[false,false,true,false]++v)
      + wordVector k (u++[false,true,false,true]++v) - wordVector k (u++[false,true,false,false]++v)
  (∀ w : List Bool, real (armKey w) ∧ (armKey w).1 = w.length+1 ∧
    ∃ x, name (armKey w) = some x ∧ size x = w.length+1) ∧
  (∀ (k : Type) [CommRing k] (u v : List Bool),
    quartic k u v = supplement k (armKey u.reverse) (armKey v) (grow keyOne) ∧
    quartic k u v ∈ kernel k (u.length+v.length+5)) ∧
  ∃ f : Fin (signedD n).toNat → {p : List Bool × List Bool // p.1.length+p.2.length+5=n},
    Function.Injective f ∧
    ∀ (k : Type) [CommRing k],
      let v := fun i => quartic k (f i).val.1 (f i).val.2
      kernel k n = rows k n ⊔ Submodule.span k (Set.range v) ∧
      (∀ a : Fin (signedD n).toNat → k,
        (∑ i, a i • v i) ∈ rows k n ↔ ∀ i, (2:k) ∣ a i) := by
  exact Six.Review.public_quartic n hn

/-- At least d additional integral rows are needed even for containment. -/
theorem RowMinimum :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let Vec (R : Type) [CommRing R] := Label →₀ R
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let triple (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    singleton k (fuse (fuse b (grow a)) (grow c))
  let row (k : Type) [CommRing k] (a b c : Key) : Vec k :=
    triple k c a b - triple k a c b - triple k c keyOne (fuse a b) +
    triple k keyOne c (fuse a b) + triple k (fuse b c) keyOne a - triple k (fuse b c) a keyOne
  let rows (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a b c : Key, real a ∧ real b ∧ real c ∧ a.1+b.1+c.1=n ∧ row k a b c = v}
  let size (t : Label) := t.out.1
  let space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
    Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}
  let cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
    let g := t.out
    ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)
  let cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
    Finsupp.linearCombination k (cutColumn k)
  let kernel (k : Type) [CommRing k] (n : ℕ) := space k n ⊓ LinearMap.ker (cuts k)
  let countP (m : ℕ) := Nat.card (Nat.Partition m)
  -- The half-weight partition number is zero if the weight is odd.
  let signedD (n : ℕ) : ℤ :=
    if n = 1 then 0 else (countP (n-1) : ℤ) - countP (n-2) +
      (if (n-2)%2 = 0 then (countP ((n-2)/2) : ℤ) else 0) -
      1 - ((n/2).choose 2 : ℤ)
  ∀ (n : ℕ) (_hn : 1 ≤ n) (r : ℕ) (x : Fin r → Vec ℤ)
    (_h : kernel ℤ n ≤ rows ℤ n ⊔ Submodule.span ℤ (Set.range x)),
    (signedD n).toNat ≤ r := by
  exact Six.Review.public_minrows

/-- Each correcting relation has at most eight nonzero terms. Every graph has an induced path carrying all other vertices as leaves. -/
theorem CaterpillarSupport :
  -- All vertex counts together, without labels in the resulting quotient.
  let Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
  let iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
  let Label := Quot iso
  let size (t : Label) := t.out.1
  let Vec (R : Type) [CommRing R] := Label →₀ R
  -- Rooted graph names use a rational polynomial independently of the target ring.
  let Key := ℕ × MvPolynomial ℕ ℚ
  -- The subset s is deleted. Each retained set has exactly one complement.
  let blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
    Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)
  let key (g : Raw) (v : Fin g.1) : Key :=
    (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
      ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)
  let real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a
  let singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
    if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0
  let keyOne : Key := (1,1)
  let fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)
  let grow (a : Key) : Key :=
    let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
      MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
    (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)
  let armKey (w : List Bool) : Key :=
    w.foldr (fun b a => if b then grow a else fuse (grow keyOne) a) keyOne
  let wordVector (k : Type) [CommRing k] (w : List Bool) : Vec k := singleton k (armKey w)
  let quartic (k : Type) [CommRing k] (u v : List Bool) :=
      wordVector k (u++[true,false,true,true]++v) - wordVector k (u++[true,false,true,false]++v)
      - wordVector k (u++[true,true,false,true]++v) + wordVector k (u++[true,true,false,false]++v)
      - wordVector k (u++[false,false,true,true]++v) + wordVector k (u++[false,false,true,false]++v)
      + wordVector k (u++[false,true,false,true]++v) - wordVector k (u++[false,true,false,false]++v)
  let onSpine {V : Type} (G : SimpleGraph V) (r : V) :=
    ∃ (m : ℕ) (p : Fin (m+1) → V), p 0 = r ∧ Function.Injective p ∧
      (∀ i j, G.Adj (p i) (p j) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
      (∀ x, x ∉ Set.range p → ∃ i, ∀ y, G.Adj x y ↔ y = p i)
  let caterpillar (x : Label) :=
    ∃ (g : Raw) (r : Fin g.1), Quot.mk iso g = x ∧ onSpine g.2.val r
  ∀ (k : Type) [CommRing k] (u v : List Bool),
    (quartic k u v).support.card ≤ 8 ∧
    (∀ y ∈ (quartic k u v).support, size y = u.length+v.length+5 ∧ caterpillar y) := by
  exact Six.Review.public_support

end Referee
