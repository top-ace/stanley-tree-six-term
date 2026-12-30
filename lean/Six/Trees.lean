module
public import StanleyM3.Reroot

@[expose] public section
/-! Root identification, free branch recursion and actual unrooted graph types. -/
noncomputable section
open StanleyM3 StanleyM3.RTree StanleyM3.Cuts SimpleGraph
open scoped Classical

namespace StanleyM3.RTree

theorem children_inj : Function.Injective children :=
  Function.LeftInverse.injective node_children

instance : One RTree := ⟨node 0⟩
instance : Mul RTree := ⟨fun x y => node (x.children + y.children)⟩

theorem mul_node_def (x y : RTree) : x*y = node (x.children+y.children) := rfl
theorem unit_node_def : (1 : RTree) = node 0 := rfl

instance : CommMonoid RTree where
  one_mul x := by simp [unit_node_def, mul_node_def]
  mul_one x := by simp [unit_node_def, mul_node_def]
  mul_assoc x y z := by simp [mul_node_def, add_assoc]
  mul_comm x y := by simp [mul_node_def, add_comm]

@[simp] theorem children_one : (1 : RTree).children = 0 := children_node _
@[simp] theorem children_mul (x y : RTree) : (x*y).children = x.children + y.children :=
  children_node _

def parent (x : RTree) : RTree := node {x}

@[simp] theorem children_parent (x : RTree) : (parent x).children = {x} := children_node _

theorem graftR_eq_mul (x y : RTree) : graftR x y = x * parent y := by
  apply children_inj
  simp [graftR, add_comm]

def wt (x : RTree) : ℕ := total x.children
theorem order_eq (x : RTree) : x.order = x.wt + 1 := by
  simpa only [node_children, RTree.wt] using order_node x.children

@[simp] theorem wt_one : (1 : RTree).wt = 0 := by simp [wt]
@[simp] theorem order_one : (1 : RTree).order = 1 := by simp [order_eq]
@[simp] theorem wt_mul (x y : RTree) : (x*y).wt = x.wt + y.wt := by
  simp [wt, total]
@[simp] theorem wt_parent (x : RTree) : (parent x).wt = x.order := by
  simp [wt, total]

@[simp] theorem order_parent (x : RTree) : (parent x).order = x.order + 1 := by
  rw [order_eq, wt_parent]

theorem node_cons (x : RTree) (s : Multiset RTree) :
    node (x ::ₘ s) = node s * parent x := by
  simpa [graftR] using graftR_eq_mul (node s) x

@[elab_as_elim] theorem branches_induction {P : RTree → Prop}
    (one : P 1) (step : ∀ a b, P a → P b → P (a * parent b)) (x : RTree) : P x := by
  induction x using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => exact one
    | cons b s is =>
      rw [node_cons]
      exact step _ _ (is fun a ha => ih a (Multiset.mem_cons_of_mem ha))
        (ih b (Multiset.mem_cons_self ..))

@[simp] theorem wt_zero_iff (x : RTree) : x.wt = 0 ↔ x = 1 := by
  constructor
  · induction x using branches_induction with
    | one => simp
    | step a b _ _ =>
      have := order_pos b
      rw [wt_mul, wt_parent]
      omega
  rintro rfl
  simp

theorem ReRoot.order {x y : RTree} (h : ReRoot x y) : x.order = y.order := by
  induction h with
  | refl => rfl
  | move => simp [order_graftR, add_comm]
  | trans _ _ a b => exact a.trans b

theorem ReRoot.join (x y : RTree) : ReRoot (x * parent y) (y * parent x) := by
  simpa only [graftR_eq_mul] using ReRoot.move x y

theorem represent_fin (x : RTree) {n : ℕ} (e : x.order = n) :
    ∃ (G : SimpleGraph (Fin n)) (r : Fin n), Represents G r x := by
  obtain ⟨A, h⟩ := exists_model x
  let f := Fintype.equivFinOfCardEq (h.sizes.1.trans e)
  exact ⟨_, _, A, h, Iso.map f (whole A), rfl⟩

instance (n : ℕ) : Finite {x : RTree // x.order = n} := by
  let xs := {x : RTree // x.order = n}
  choose G r h using fun x : xs => represent_fin x.val x.property
  apply Finite.of_injective (fun x : xs => (G x, r x))
  intro x y e
  rcases Prod.mk.inj e with ⟨hg, hr⟩
  apply Subtype.ext
  apply (h x).unique
  rw [hg, hr]
  exact h y

end StanleyM3.RTree

namespace Six

def unrooted : Setoid RTree where
  r := ReRoot
  iseqv := ⟨ReRoot.refl, .symm, .trans⟩

def Tree := Quotient unrooted

def forgetT : RTree → Tree := Quotient.mk unrooted

@[elab_as_elim] theorem tree_induction {P : Tree → Prop} (u : Tree)
    (h : ∀ x, P (forgetT x)) : P u :=
  Quotient.inductionOn u h

theorem forgetT_surj : Function.Surjective forgetT := Quotient.mk_surjective

theorem forgetT_eq {x y : RTree} : forgetT x = forgetT y ↔ ReRoot x y :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := unrooted) h⟩

theorem forgetT_join (x y : RTree) : forgetT (x * parent y) = forgetT (y * parent x) :=
  forgetT_eq.mpr (.join ..)

def Tree.order : Tree → ℕ := Quotient.lift RTree.order (fun _ _ h => ReRoot.order h)

@[simp] theorem order_forgetT (x : RTree) : (forgetT x).order = x.order := rfl

theorem Tree.order_pos (u : Tree) : 0 < u.order := by
  induction u using tree_induction with
  | h x => exact x.order_pos

abbrev Types (n : ℕ) := {t : Tree // t.order = n}

def forgetN (n : ℕ) (x : {x : RTree // x.order = n}) : Types n :=
  ⟨forgetT x.val, x.property⟩

theorem forgetN_surj (n : ℕ) : Function.Surjective (forgetN n) := by
  rintro ⟨t,ht⟩
  obtain ⟨x, rfl⟩ := forgetT_surj t
  exact ⟨⟨x,ht⟩,rfl⟩

instance (n : ℕ) : Finite (Types n) := Finite.of_surjective _ (forgetN_surj n)

theorem iso_iff_forgetT {V W : Type} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {s : W} {x y : RTree} (hx : Represents G r x) (hy : Represents H s y) :
    Nonempty (G ≃g H) ↔ forgetT x = forgetT y :=
  (iso_iff_reroot hx hy).trans forgetT_eq.symm

variable {V : Type} [Fintype V]

def rooted {G : SimpleGraph V} (h : G.IsTree) (r : V) : RTree :=
  (from_graph G r h).choose

theorem represents_rooted {G : SimpleGraph V} (h : G.IsTree) (r : V) :
    Represents G r (rooted h r) :=
  (from_graph G r h).choose_spec

def ofGraph {G : SimpleGraph V} (h : G.IsTree) : Tree :=
  forgetT (rooted h h.connected.nonempty.some)

theorem ofGraph_eq {G : SimpleGraph V} (h : G.IsTree) {r : V} {x : RTree}
    (hx : Represents G r x) : ofGraph h = forgetT x :=
  forgetT_eq.mpr ((represents_rooted h _).reroot hx)

theorem ofGraph_order {G : SimpleGraph V} (h : G.IsTree) :
    (ofGraph h).order = Fintype.card V :=
  (represents_rooted h h.connected.nonempty.some).agrees.2.1.symm

theorem ofGraph_eq_iff {W : Type} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hg : G.IsTree) (hh : H.IsTree) :
    ofGraph hg = ofGraph hh ↔ Nonempty (G ≃g H) :=
  (iso_iff_forgetT (represents_rooted hg _) (represents_rooted hh _)).symm

theorem realizes_all (n : ℕ) (t : Types n) :
    ∃ (G : SimpleGraph (Fin n)) (h : G.IsTree), ofGraph h = t.val := by
  obtain ⟨x, hx⟩ := forgetT_surj t.val
  obtain ⟨G,r,hr⟩ := x.represent_fin (n := n) (by rw [← order_forgetT, hx, t.property])
  exact ⟨G, hr.agrees.1, (ofGraph_eq _ hr).trans hx⟩

end Six
