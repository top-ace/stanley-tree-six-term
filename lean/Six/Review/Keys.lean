module
public import Six.Review.Graph

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

/-! A rooted tree can be named without any inductive tree constant. Use its
order and its rational cut polynomial with the root component omitted.
Every use of a name in a row is restricted to an actual graph. -/
abbrev Key := ℕ × MvPolynomial ℕ ℚ

def key (g : Raw) (v : Fin g.1) : Key :=
  (g.1, ∑ s ∈ g.2.val.edgeFinset.powerset,
    ∏ c ∈ (Finset.univ.image (blocksOf g s)).erase (blocksOf g s v), MvPolynomial.X c.card)

def real (a : Key) := ∃ g : Raw, ∃ v : Fin g.1, key g v = a

def keyOne : Key := (1,1)

def fuse (a b : Key) : Key := (a.1 + b.1 - 1,a.2*b.2)

def grow (a : Key) : Key :=
  let t : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial ℕ ℚ) :=
    MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i
  (a.1+1, a.2 + ∑ i ∈ Finset.range a.1, MvPolynomial.X (a.1-i) * (t a.2).coeff i)

def name (a : Key) : Option Label :=
  if e : real a then some (Quot.mk iso e.choose) else none

def singleton (k : Type) [CommRing k] (a : Key) : Vec k :=
  if e : real a then Finsupp.single (Quot.mk iso e.choose) 1 else 0

open StanleyM3 StanleyM3.Cuts StanleyM3.RTree

def code (x : RTree) : Key := (x.order,x.P)

theorem key_eq (g : Raw) (v : Fin g.1) :
    key g v = (g.1,cutP g.2.val v) := by
  unfold key blocksOf cutP mon others blocks block p
  congr!

theorem code_eq {g : Raw} {v : Fin g.1} {x : RTree} (h : Represents g.2.val v x) :
    key g v = code x := by
  have e := h.agrees.2.1
  rw [Fintype.card_fin] at e
  rw [key_eq,h.agrees.2.2.1,code,e]

theorem key_iff (g l : Raw) (v : Fin g.1) (w : Fin l.1) :
    key g v = key l w ↔ ∃ e : g.2.val ≃g l.2.val, e v = w := by
  rw [key_eq,key_eq,Prod.mk.injEq]
  constructor
  · exact fun h => (cutP_eq_iff_iso g.2.property l.2.property).mp h.2
  rintro ⟨e,he⟩
  have h := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact ⟨h,(cutP_eq_iff_iso g.2.property l.2.property).mpr ⟨e,he⟩⟩

theorem real_code (x : RTree) : real (code x) := by
  obtain ⟨G,r,h⟩ := x.represent_fin rfl
  exact ⟨⟨_,G,h.agrees.1⟩,r,code_eq (g := ⟨_,G,h.agrees.1⟩) h⟩

theorem of_real {a : Key} (h : real a) : ∃ x, code x = a := by
  obtain ⟨g,v,rfl⟩ := h
  exact ⟨_,(code_eq (g := g) (represents_rooted g.2.property v)).symm⟩

theorem code_inj : Function.Injective code := fun _ _ e => P_injective (congrArg Prod.snd e)

theorem name_independent {x : RTree} {g : Raw} {v : Fin g.1} (h : key g v = code x) :
    Quot.mk iso g = label (forgetT x) := by
  have e : rooted g.2.property v = x :=
    code_inj ((code_eq (g := g) (represents_rooted g.2.property v)).symm.trans h)
  rw [← e,← ofGraph_eq _ (represents_rooted g.2.property v)]
  exact (label_graph (Quot.mk iso g)).symm

theorem name_code (x : RTree) : name (code x) = some (label (forgetT x)) := by
  rw [name,dite_eq_left (real_code x)]
  obtain ⟨v,h⟩ := (real_code x).choose_spec
  rw [name_independent h]

theorem singleton_code {k : Type} [CommRing k] (x : RTree) :
    singleton k (code x) = vec k (π k (rt k x)) := by
  rw [singleton,dite_eq_left (real_code x),π_rt,vec_basis]
  obtain ⟨v,h⟩ := (real_code x).choose_spec
  rw [name_independent h]

@[simp] theorem code_one : code 1 = keyOne := by
  simp [code,keyOne,P,forest]

theorem fuse_code (x y : RTree) : fuse (code x) (code y) = code (x*y) := by
  simp [code,fuse,P,forest,order_eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem grow_code (x : RTree) : grow (code x) = code (parent x) := by
  have e : (parent x).P = x.Q := by simp [P,forest]
  rw [code,grow,code,e,Q_eq,order_parent]
  rfl

theorem keys_closed (a b : Key) (ha : real a) (hb : real b) :
    real (fuse a b) ∧ real (grow a) := by
  obtain ⟨x,rfl⟩ := of_real ha
  obtain ⟨y,rfl⟩ := of_real hb
  rw [fuse_code,grow_code]
  exact ⟨real_code _, real_code _⟩

end Six.Review
