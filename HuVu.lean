import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# v-Numbers of ordinary powers of edge ideals

An independent formal proof of Theorem 1.1 of the manuscript by Yulin Hu
and Thanh Vu dated 13 December 2026. Target: Lean 4.19.0 and Mathlib v4.19.0.

Entry points: Vnum.theorem_1_1, Vnum.certificate and Vnum.mu_min.
Graph vertices have type V. A capacity records the number of labelled
copies of each vertex. Pack G n a allows repeated edges and unused copies.
In sections 1–10, n is usually t - 1. Section 11 uses t itself.

The proof uses alternating exchange and successive augmentations.
It does not require Gallai–Edmonds or Tutte–Berge as hypotheses.
-/

/-! ## 1. Edge packings, alternating exchange and monomial colon tests -/

namespace Vnum
variable {V : Type} [DecidableEq V]

abbrev Cap (V : Type) := V → Nat

def inc (a : Cap V) (x : V) : Cap V := fun i => a i + if i = x then 1 else 0

theorem commute (a : Cap V) (x y : V) : inc (inc a x) y = inc (inc a y) x := by
  funext i
  simp only [inc]
  omega

theorem cancel {a b : Cap V} {x : V} (h : inc a x = inc b x) : a = b := by
  funext i
  have hi := congrFun h i
  simp only [inc] at hi
  omega

theorem splitAtPos {a : Cap V} {x : V} (h : 0 < a x) : ∃ b, a = inc b x := by
  refine ⟨fun i => if i = x then a i - 1 else a i, ?_⟩
  funext i
  by_cases e : i = x
  · subst i; simp [inc]; omega
  · simp [inc, e]

-- Equality of two extensions, with different added types, has a common base.
theorem diamond {a b : Cap V} {x y : V} (h : inc a x = inc b y) (ne : x ≠ y) :
    ∃ c, a = inc c y ∧ b = inc c x := by
  have hi := congrFun h y
  simp [inc, Ne.symm ne] at hi
  obtain ⟨c, hc⟩ := splitAtPos (a := a) (x := y) (by omega)
  rw [hc, commute] at h
  exact ⟨c, hc, (cancel h).symm⟩

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

variable {G : Graph V} {a b : Cap V} {x y : V} {n m : Nat}

inductive Pack (G : Graph V) : Nat → Cap V → Prop where
  | zero (a) : Pack G 0 a
  | edge {n a x y} : G.adj x y → Pack G n a → Pack G (n+1) (inc (inc a y) x)

theorem Pack.more (p : Pack G n a) (x : V) : Pack G n (inc a x) := by
  induction p with
  | zero => exact .zero _
  | @edge n a u v e _ ih =>
    rw [commute _ u x, commute a v x]
    exact .edge e ih

theorem Pack.less (p : Pack G (n+1) a) : Pack G n a := by
  cases p with
  | edge _ q => exact (q.more _).more _

-- An extra copy is either dispensable or used on an explicitly identified edge.
theorem peel (p : Pack G n (inc a x)) :
    Pack G n a ∨ ∃ k y c, n = k+1 ∧ G.adj x y ∧ a = inc c y ∧ Pack G k c := by
  induction n generalizing a with
  | zero => exact .inl (.zero _)
  | succ n ih =>
    generalize hh : inc a x = d at p
    cases p with
    | @edge _ b u v e q =>
      by_cases xu : x = u
      · subst u
        exact .inr ⟨n, v, b, rfl, e, cancel hh, q⟩
      obtain ⟨c, ac, bc⟩ := diamond hh xu
      by_cases xv : x = v
      · subst v
        exact .inr ⟨n, u, b, rfl, G.symm e, by rw [ac, ← cancel bc], q⟩
      obtain ⟨d, bd, cd⟩ := diamond bc.symm xv
      rw [cd] at q
      rcases ih q with h | ⟨k, y, s, hk, xy, ds, qs⟩
      · rw [ac, bd]; exact .inl (.edge e h)
      · refine .inr ⟨k+1, y, inc (inc s v) u, by omega, xy, ?_, .edge e qs⟩
        rw [ac, bd, ds, commute s y v, commute _ y u]

theorem dropOne (p : Pack G (n+1) (inc a x)) : Pack G n a := by
  rcases peel p with q | ⟨k,y,c,h,_,ac,q⟩
  · exact q.less
  · cases Nat.succ.inj h
    rw [ac]; exact q.more _

-- The four ways alternating exchange can end. A strict inequality at
-- the terminal type is important when endpoints have repeated copies.
inductive Move (G : Graph V) (r s : Nat) (a b : Cap V) (x : V) : Prop where
  | stay : Pack G r a → Move G r s a b x
  | swap (z : V) (c : Cap V) : a z < b z → b = inc c z →
      Pack G r (inc a z) → Pack G s (inc c x) → Move G r s a b x
  | gain (k : Nat) : r = k+1 → Pack G k a →
      Pack G (s+1) (inc b x) → Move G r s a b x
  | jump (k : Nat) (z : V) (c : Cap V) : r = k+1 → b z < a z → a = inc c z →
      Pack G k c → Pack G (s+1) (inc (inc b z) x) → Move G r s a b x

theorem exchange (p : Pack G n (inc a x)) (q : Pack G m b) : Move G n m a b x := by
  suffices aux : ∀ f n m : Nat, ∀ (a b : Cap V) (x : V), n + m < f →
      Pack G n (inc a x) → Pack G m b → Move G n m a b x from
    aux (n+m+1) n m a b x (by omega) p q
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro n m a b x bound p q
    rcases peel p with h | ⟨k,y,c,rfl,xy,rfl,hc⟩
    · exact .stay h
    by_cases h : b y < inc c y y
    · exact .jump k y c rfl h rfl hc (.edge xy q)
    obtain ⟨d,rfl⟩ := splitAtPos (a := b) (x := y) (by simp [inc] at h; omega)
    have recStep := ih m k d c y (by omega) q hc
    cases recStep with
    | stay hd => exact .gain k rfl (hc.more y) (.edge xy hd)
    | swap z f lt eq hdz hfx =>
      subst c
      refine .jump k z (inc f y) rfl ?_ (commute f z y) hfx ?_
      · simp only [inc] at *; omega
      · rw [commute d y z]; exact .edge xy hdz
    | gain j eq _ ha => exact .stay ha
    | jump j z f eq lt eqd hf hz =>
      subst m; subst d
      refine .swap z (inc f y) ?_ (commute f z y) ?_ (.edge xy hf)
      · simp only [inc] at *; omega
      · rw [commute c y z]; exact hz

-- If three additional copies permit a gain of two edges, one copy suffices
-- to gain one edge. The three types need not be distinct.
theorem threeCopies {z : V} (p : Pack G (n+2) (inc (inc (inc a x) y) z))
    (q : Pack G n a) :
    Pack G (n+1) (inc a x) ∨ Pack G (n+1) (inc a y) ∨ Pack G (n+1) (inc a z) := by
  cases exchange p q with
  | stay h => exact .inl (dropOne h)
  | swap w c lt _ _ _ => simp only [inc] at lt; omega
  | gain _ _ _ h => exact .inr (.inr h)
  | jump k w c eq lt ec h _ =>
    have : k = n+1 := by omega
    subst k
    by_cases wy : w = y
    · subst w; rw [← cancel ec] at h; exact .inl h
    · have wx : w = x := by
        apply Classical.byContradiction; intro h'
        simp [inc, wy, h'] at lt
      subst w
      rw [commute a x y] at ec
      rw [← cancel ec] at h
      exact .inr (.inl h)

def Cover (G : Graph V) (W : V → Prop) := ∀ ⦃x y⦄, G.adj x y → W x ∨ W y

def Threshold (G : Graph V) (n : Nat) (a : Cap V) (W : V → Prop) :=
  ∀ x, Pack G (n+1) (inc a x) ↔ W x

variable {W : V → Prop}

-- Key step. A pair outside the cover cannot bypass the individual tests.
theorem noPair (cov : Cover G W) (test : Threshold G n a W)
    (hx : ¬W x) (hy : ¬W y) : ¬Pack G (n+1) (inc (inc a y) x) := by
  intro p
  rcases peel p with e | ⟨k,u,b,hk,xu,eq,pb⟩
  · exact hy ((test y).mp e)
  have wu := (cov xu).resolve_left hx
  have ne : y ≠ u := by intro h; exact hy (h.symm ▸ wu)
  obtain ⟨c,rfl,rfl⟩ := diamond eq ne
  cases Nat.succ.inj hk
  rcases peel pb with pc | ⟨j,v,d,hj,yv,cd,pd⟩
  · exact hx ((test x).mp (.edge xu pc))
  subst c; subst n
  have big := (test u).mpr wu
  rcases threeCopies big pd with q | q | q
  · exact hx ((test x).mp (.edge xu q))
  · apply hy; apply (test y).mp
    rw [commute d v u]; exact .edge yv q
  · apply hy; apply (test y).mp
    rw [commute d v u]; exact .edge yv q

theorem stableStep (cov : Cover G W) (test : Threshold G n a W) (hx : ¬W x) :
    Threshold G n (inc a x) W := by
  intro y
  constructor
  · intro p
    by_cases h : W y
    · exact h
    · exact (noPair cov test h hx p).elim
  · intro wy
    rw [commute]; exact ((test y).mpr wy).more x

-- Lists represent arbitrary monomials, including repeated variables.
def addCopies (a : Cap V) : List V → Cap V
  | [] => a
  | x :: xs => addCopies (inc a x) xs

theorem Pack.extendList (p : Pack G n a) (xs : List V) : Pack G n (addCopies a xs) := by
  induction xs generalizing a with
  | nil => exact p
  | cons x xs ih => exact ih (p.more x)

def Hits (W : V → Prop) (xs : List V) := ∃ x, x ∈ xs ∧ W x

-- A product belongs to the monomial colon iff it has a factor indexed by W.
def Colon (G : Graph V) (n : Nat) (a : Cap V) (W : V → Prop) :=
  ∀ xs, Pack G (n+1) (addCopies a xs) ↔ Hits W xs

theorem colonFromTests (cov : Cover G W) (test : Threshold G n a W)
    (top : ¬Pack G (n+1) a) : Colon G n a W := by
  intro xs
  induction xs generalizing a with
  | nil => simp [addCopies, Hits, top]
  | cons x xs ih =>
    by_cases wx : W x
    · exact ⟨fun _ => ⟨x, List.mem_cons_self, wx⟩,
        fun _ => ((test x).mpr wx).extendList xs⟩
    · have prev := ih (stableStep cov test wx) (fun p => wx ((test x).mp p))
      rw [addCopies, prev]
      constructor
      · rintro ⟨z,h,wz⟩
        exact ⟨z, List.mem_cons_of_mem x h, wz⟩
      · rintro ⟨z,h,wz⟩
        rcases List.mem_cons.mp h with rfl | hz
        · contradiction
        · exact ⟨z,hz,wz⟩

-- 'Exposed' means a packing of size n can leave a copy of type y unused.
def Exposed (G : Graph V) (n : Nat) (a : Cap V) (y : V) :=
  ∃ b, a = inc b y ∧ Pack G n b

def Neighborhood (G : Graph V) (D : V → Prop) (x : V) :=
  ∃ y, G.adj x y ∧ D y

theorem oneCopy (top : ¬Pack G (n+1) a) :
    Pack G (n+1) (inc a x) ↔ Neighborhood G (Exposed G n a) x := by
  constructor
  · intro p
    rcases peel p with h | ⟨k,y,b,e,xy,ab,q⟩
    · contradiction
    · cases Nat.succ.inj e
      exact ⟨y, xy, b, ab, q⟩
  · rintro ⟨y,xy,b,rfl,q⟩
    exact .edge xy q

def Exact (G : Graph V) (n : Nat) (a : Cap V) :=
  Pack G n a ∧ ¬Pack G (n+1) a

-- Lemma 3.1, displayed equivalence in the capacity model, with t = n+1.
theorem colon_iff (edge : ∃ u v, G.adj u v) (cov : Cover G W) :
    Colon G n a W ↔ Exact G n a ∧
      ∀ x, Neighborhood G (Exposed G n a) x ↔ W x := by
  constructor
  · intro col
    have top : ¬Pack G (n+1) a := by
      simpa [addCopies, Hits] using col []
    have test : Threshold G n a W := by
      intro x
      simpa [addCopies, Hits] using col [x]
    obtain ⟨u,v,e⟩ := edge
    have pn : Pack G n a := by
      rcases cov e with hu | hv
      · exact dropOne ((test u).mpr hu)
      · exact dropOne ((test v).mpr hv)
    exact ⟨⟨pn,top⟩, fun x => (oneCopy top).symm.trans (test x)⟩
  · rintro ⟨⟨_,top⟩,h⟩
    exact colonFromTests cov (fun x => (oneCopy top).trans (h x)) top

-- C is empty: every occupied type belongs to D or has a neighbor in D.
-- We do not require a black-box Gallai–Edmonds theorem for this implication.
theorem noC (edge : ∃ u v, G.adj u v) (cov : Cover G W)
    (col : Colon G n a W) (pos : 0 < a x) :
    Exposed G n a x ∨ Neighborhood G (Exposed G n a) x := by
  obtain ⟨⟨pn,top⟩,nbr⟩ := (colon_iff edge cov).mp col
  by_cases wx : W x
  · exact .inr ((nbr x).mpr wx)
  obtain ⟨b,rfl⟩ := splitAtPos pos
  rcases peel pn with pb | ⟨k,y,c,rfl,xy,rfl,pc⟩
  · exact .inl ⟨b,rfl,pb⟩
  have wy := (cov xy).resolve_left wx
  have big := (oneCopy top).mpr ((nbr y).mpr wy)
  rcases threeCopies big pc with q | q | q
  · exact .inl ⟨_,rfl,q⟩
  · exact .inr ⟨y,xy,_,commute c y x,q⟩
  · exact .inl ⟨_,rfl,q⟩

-- Explicit product-of-edges semantics, to check the interface with monomials.
-- The exponent of a product is the count of each endpoint, with multiplicity.
def usage : List (V × V) → Cap V
  | [] => fun _ => 0
  | (x,y) :: es => inc (inc (usage es) y) x

def Divides (b a : Cap V) := ∀ i, b i ≤ a i

def InPower (G : Graph V) (n : Nat) (a : Cap V) :=
  ∃ es : List (V × V), es.length = n ∧
    (∀ e ∈ es, G.adj e.1 e.2) ∧ Divides (usage es) a

theorem Pack.mono (p : Pack G n a) (h : Divides a b) : Pack G n b := by
  induction p generalizing b with
  | zero => exact .zero _
  | @edge n a u v e p ih =>
    have aux : ∀ {s t : Cap V} {i : V}, Divides (inc s i) t →
        ∃ r, t = inc r i ∧ Divides s r := by
      intro s t i d
      have hi := d i
      simp [inc] at hi
      obtain ⟨r,rfl⟩ := splitAtPos (a := t) (x := i) (by omega)
      refine ⟨r,rfl,fun j => ?_⟩
      have hj := d j
      simp only [inc] at hj
      omega
    obtain ⟨r,rfl,hr⟩ := aux h
    obtain ⟨s,rfl,hs⟩ := aux hr
    exact .edge e (ih hs)

theorem pack_iff_divides : Pack G n a ↔ InPower G n a := by
  constructor
  · intro p
    induction p with
    | zero => exact ⟨[],rfl,by simp, fun _ => Nat.zero_le _⟩
    | @edge n a x y e p ih =>
      obtain ⟨es,len,valid,d⟩ := ih
      refine ⟨(x,y)::es, by simp [len], ?_, ?_⟩
      · intro ij h
        rcases List.mem_cons.mp h with rfl | h'
        · exact e
        · exact valid ij h'
      · intro i
        have h := d i
        simp only [usage, inc]; omega
  · rintro ⟨es,rfl,valid,d⟩
    suffices Pack G es.length (usage es) from this.mono d
    clear d
    induction es with
    | nil => exact .zero _
    | cons e es ih =>
      rcases e with ⟨x,y⟩
      exact .edge (valid (x,y) List.mem_cons_self)
        (ih (fun ij h => valid ij (List.mem_cons_of_mem _ h)))

-- A version of the main equivalence without Pack in the colon on the left.
theorem monomial_colon_iff (edge : ∃ u v, G.adj u v) (cov : Cover G W) :
    (∀ xs, InPower G (n+1) (addCopies a xs) ↔ Hits W xs) ↔
      Exact G n a ∧ ∀ x, Neighborhood G (Exposed G n a) x ↔ W x := by
  simp only [← pack_iff_divides]
  exact colon_iff edge cov

-- Isolated types: a copy never contributes to a packed edge, even after
-- multiplying the witness by any other monomial.
theorem pack_isolated (iso : ∀ v, ¬ G.adj x v) :
    Pack G n (inc a x) ↔ Pack G n a := by
  refine ⟨fun p => ?_, fun p => p.more x⟩
  rcases peel p with q | ⟨_,v,_,_,e,_⟩
  · exact q
  · exact (iso v e).elim

theorem pushInc (a : Cap V) (x : V) (xs : List V) :
    addCopies (inc a x) xs = inc (addCopies a xs) x := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih =>
    rw [addCopies, commute, ih, addCopies]

theorem colon_isolated (iso : ∀ v, ¬ G.adj x v) :
    Colon G n (inc a x) W ↔ Colon G n a W := by
  unfold Colon
  simp only [pushInc, pack_isolated iso]

-- Remove all occurrences of one isolated variable from the witness.
theorem erase_isolated (iso : ∀ v, ¬ G.adj x v) :
    ∃ b : Cap V, b x = 0 ∧ (∀ i, i ≠ x → b i = a i) ∧
      (Colon G n b W ↔ Colon G n a W) := by
  generalize he : a x = k
  induction k generalizing a with
  | zero => exact ⟨a,he,fun _ _ => rfl,Iff.rfl⟩
  | succ k ih =>
    obtain ⟨c,rfl⟩ := splitAtPos (a := a) (x := x) (by omega)
    simp [inc] at he
    obtain ⟨b,hb,eq,col⟩ := ih (a := c) he
    refine ⟨b,hb,fun i hi => ?_,col.trans (colon_isolated iso).symm⟩
    simp [eq i hi, inc, hi]

end Vnum

/-! ## 2. Exposed types, simultaneous omissions and deletion -/

namespace Vnum
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {G : Graph V} {a b c : Cap V} {x y z : V} {n m : ℕ}

def Both (G : Graph V) (n : ℕ) (a : Cap V) (x z : V) :=
  ∃ d, a = inc (inc d x) z ∧ Pack G n d

theorem Both.symm (h : Both G n a x y) : Both G n a y x := by
  obtain ⟨d,rfl,p⟩ := h
  exact ⟨d,commute _ _ _,p⟩

theorem apart (top : ¬Pack G (n+1) a) (e : G.adj x y) : ¬Both G n a x y := by
  rintro ⟨d,rfl,p⟩
  exact top (.edge (G.symm e) p)

theorem reroute (top : ¬Pack G (n+1) a) (ey : Exposed G n a y) (h : Both G n a x z) :
    Both G n a x y ∨ Both G n a y z := by
  by_cases eq : y = x
  · subst y; exact .inr h
  by_cases eq' : y = z
  · subst y; exact .inl h
  obtain ⟨d,rfl,p⟩ := h
  obtain ⟨f,hf,q⟩ := ey
  obtain ⟨c,hc,fc⟩ := diamond hf (Ne.symm eq')
  obtain ⟨b,db,cb⟩ := diamond hc (Ne.symm eq)
  subst f; subst c; subst d
  cases exchange p q with
  | stay t =>
    exact .inr ⟨_, by rw [commute b y x], t.more x⟩
  | swap w s hw _ hw' _ =>
    by_cases ew : w = z
    · subst w
      exact .inl ⟨_, by rw [commute b y x, commute _ y z, commute b x z], hw'⟩
    · have ew' : w = x := by
        by_contra ne
        simp [inc,ew,ne] at hw
      subst w
      exact .inr ⟨_, by rw [commute b y x], hw'⟩
  | gain _ _ _ t =>
    apply False.elim; apply top
    rw [commute b y x, commute _ y z]; exact t
  | jump _ w _ _ hw _ _ _ => simp only [inc] at hw; omega

variable [Fintype V]

def mass (a : Cap V) := ∑ i, a i
@[simp] theorem mass_inc (a : Cap V) (x : V) : mass (inc a x) = mass a + 1 := by
  simp [mass,inc,Finset.sum_add_distrib]
omit [DecidableEq V] in
@[simp] theorem mass_add (a b : Cap V) : mass (a+b) = mass a + mass b := by
  simp [mass,Finset.sum_add_distrib]

theorem Pack.bound (p : Pack G n a) : 2*n ≤ mass a := by
  induction p with
  | zero => simp
  | edge _ _ ih => rw [mass_inc,mass_inc]; omega

omit [Fintype V] in
theorem Pack.reduce (p : Pack G n a) (h : m ≤ n) : Pack G m a := by
  induction h with
  | refl => exact p
  | step _ ih => exact ih p.less

omit [Fintype V] in
theorem Exact.bound (e : Exact G n a) (p : Pack G m a) : m ≤ n := by
  by_contra h; exact e.2 (p.reduce (by omega))

omit [Fintype V] in
theorem inc_add (a b : Cap V) (x : V) : inc a x + b = inc (a+b) x := by
  funext i; simp only [inc,Pi.add_apply]; omega

omit [Fintype V] in
theorem Pack.add (p : Pack G n a) (q : Pack G m b) : Pack G (n+m) (a+b) := by
  induction p with
  | zero => rw [zero_add]; exact q.mono (by intro i; simp)
  | @edge n a x y e _ ih =>
    rw [inc_add, inc_add, Nat.succ_add]
    exact .edge e ih

def matched (G : Graph V) (a : Cap V) := by
  classical
  exact Nat.findGreatest (fun n => Pack G n a) (mass a)

theorem exactM (G : Graph V) (a : Cap V) : Exact G (matched G a) a := by
  classical
  unfold matched
  constructor
  · exact Nat.findGreatest_spec (P := fun n => Pack G n a) (Nat.zero_le _) (Pack.zero a)
  · intro p
    have h := Nat.le_findGreatest (P := fun n => Pack G n a) (m := Nat.findGreatest (fun n => Pack G n a) (mass a) + 1) (n := mass a) (by have := p.bound; omega) p
    omega

theorem Exact.eq (e : Exact G n a) : matched G a = n :=
  le_antisymm (e.bound (exactM G a).1) ((exactM G a).bound e.1)

theorem rest (p : Pack G n a) : ∃ b c, a = b+c ∧ mass b = 2*n ∧ Pack G n b := by
  induction p with
  | zero => exact ⟨0,_,(zero_add _).symm,by simp [mass],.zero _⟩
  | @edge n a x y e _ ih =>
    obtain ⟨b,c,rfl,h,q⟩ := ih
    exact ⟨_,c,by rw [inc_add,inc_add],by rw [mass_inc,mass_inc,h];omega,.edge e q⟩

omit [Fintype V] in
theorem posOfEx (e : Exposed G n a x) : 0 < a x := by
  obtain ⟨b,rfl,_⟩ := e; simp [inc]

omit [Fintype V] in
theorem expAdd (p : Pack G n b) (pos : 0 < c x) : Exposed G n (b+c) x := by
  obtain ⟨r,rfl⟩ := splitAtPos pos
  rw [add_comm,inc_add]
  exact ⟨_,rfl,p.mono (by intro; simp)⟩

omit [Fintype V] in
theorem bothAdd (p : Pack G n b) (px : 0 < c x) (py : 0 < c y)
    (h : x = y → 2 ≤ c x) : Both G n (b+c) x y := by
  obtain ⟨r,rfl⟩ := splitAtPos py
  have hx : 0 < r x := by
    by_cases e : x = y
    · specialize h e; simp [inc,e] at h ⊢; omega
    · simpa [inc,e] using px
  obtain ⟨s,rfl⟩ := splitAtPos hx
  rw [add_comm,inc_add,inc_add]
  exact ⟨_,rfl,p.mono (by intro; simp)⟩

-- A vertex forced in maximum packings whose extra copy augments the
-- packing can be removed while preserving the entire exposed set.
omit [Fintype V] in
theorem strip (e : Exact G n (inc a x)) (nx : ¬Exposed G n (inc a x) x)
    (gain : Pack G (n+1) (inc (inc a x) x)) :
    ∃ k, n = k+1 ∧ Exact G k a ∧ Exposed G k a = Exposed G n (inc a x) := by
  have na : ¬Pack G n a := fun h => nx ⟨a,rfl,h⟩
  cases n with
  | zero => exact (na (.zero a)).elim
  | succ n =>
    refine ⟨n,rfl,⟨dropOne e.1,na⟩,?_⟩
    funext y; apply propext
    constructor
    · rintro ⟨b,rfl,p⟩
      rcases threeCopies gain p with h | h | h
      · contradiction
      · exact ⟨_,commute _ _ _,h⟩
      · exact ⟨_,commute _ _ _,h⟩
    · rintro ⟨b,eq,p⟩
      have ne : x ≠ y := by rintro rfl; exact na ((cancel eq).symm ▸ p)
      obtain ⟨d,rfl,rfl⟩ := diamond eq ne
      exact ⟨_,rfl,dropOne p⟩

end
end Vnum

/-! ## 3. Components and projections of maximum packings -/

namespace Vnum
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {a b c : Cap V} {x y z : V} {n m : ℕ} {U : Finset V}

-- Components, using paths in U with a prescribed step relation.
def Near (G : Graph V) (x y : V) := G.adj x y ∨ ∃ w, G.adj x w ∧ G.adj y w

inductive Walk (R : V → V → Prop) (U : Finset V) (x : V) : V → Prop
  | start : x ∈ U → Walk R U x x
  | step {y z} : Walk R U x y → z ∈ U → R y z → Walk R U x z
variable {R : V → V → Prop}

omit [DecidableEq V] [Fintype V] in
theorem Walk.last (h : Walk R U x y) : y ∈ U := by cases h <;> assumption

omit [DecidableEq V] [Fintype V] in
theorem Walk.trans (h : Walk R U x y) (h' : Walk R U y z) : Walk R U x z := by
  induction h' with
  | start => exact h
  | step _ hz r ih => exact .step ih hz r

def block (R : V → V → Prop) (U : Finset V) (x : V) :=
  U.filter (fun y => Walk R U x y)

def parts (R : V → V → Prop) (U : Finset V) := U.image (block R U)

omit [DecidableEq V] [Fintype V] in
theorem selfBlock (R : V → V → Prop) (hx : x ∈ U) : x ∈ block R U x :=
  mem_filter.mpr ⟨hx,.start hx⟩

omit [DecidableEq V] [Fintype V] in
theorem along (s : ∀ {x y}, R x y → R y x) (hx : x ∈ U) (hy : y ∈ U)
    (e : R x y) : block R U x = block R U y := by
  ext z
  simp only [block,mem_filter]
  exact and_congr_right fun _ => ⟨fun h => (Walk.step (.start hy) hx (s e)).trans h,
    fun h => (Walk.step (.start hx) hy e).trans h⟩

omit [Fintype V] in
theorem blockEq (s : ∀ {x y}, R x y → R y x) {B : Finset V}
    (h : B ∈ parts R U) (hx : x ∈ B) : x ∈ U ∧ block R U x = B := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  have w := (mem_filter.mp hx).2
  refine ⟨w.last,?_⟩
  clear hx
  induction w with
  | start => rfl
  | step h hz r ih => exact (along s h.last hz r).symm.trans ih

omit [Fintype V] in
theorem member {B : Finset V} (h : B ∈ parts R U) :
    ∃ x ∈ U, x ∈ B ∧ block R U x = B := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ⟨x,hx,selfBlock _ hx,rfl⟩

omit [DecidableEq V] [Fintype V] in
theorem nearSymm {x y : V} : Near G x y → Near G y x := by
  rintro (e|⟨w,h,k⟩)
  · exact .inl (G.symm e)
  · exact .inr ⟨w,k,h⟩

-- Inseparability of exposed types propagates along a path.
omit [Fintype V] in
theorem propagate (e : Exact G n a) (ex : ∀ x ∈ U, Exposed G n a x)
    (base : ¬Both G n a x x)
    (link : ∀ u ∈ U, ∀ v ∈ U, R u v → ¬Both G n a u v)
    (h : Walk R U x y) : ¬Both G n a x y := by
  induction h with
  | start => exact base
  | @step u v w hv r ih =>
    intro p
    exact link u w.last v hv r ((reroute e.2 (ex u w.last) p).resolve_left ih)

-- If all exposed types in the same class are in conflict, at most one
-- unit of unused capacity can lie in each class.
theorem slackBound (e : Exact G n a) (ex : ∀ x, Exposed G n a x → x ∈ U)
    (bad : ∀ x ∈ U, ∀ y ∈ U, block R U x = block R U y → ¬Both G n a x y) :
    mass a ≤ 2*n + (parts R U).card := by
  obtain ⟨b,c,rfl,mb,p⟩ := rest e.1
  let T := univ.filter (fun x => 0 < c x)
  have tc : ∀ x ∈ T, 0 < c x := fun x h => (mem_filter.mp h).2
  have tu : ∀ x ∈ T, x ∈ U := fun x h => ex x (expAdd p (tc x h))
  have inj : Set.InjOn (block R U) ↑T := by
    intro x hx y hy eq
    by_contra ne
    exact bad x (tu x hx) y (tu y hy) eq (bothAdd p (tc x hx) (tc y hy) (fun t => (ne t).elim))
  have card : T.card ≤ (parts R U).card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_mono (block R U) (show T ⊆ U from fun {x} => tu x))
  have mc : mass c = T.card := by
    unfold mass
    rw [← sum_subset (subset_univ T) (fun j _ hj => by
      have : ¬0 < c j := fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
      omega)]
    have ones : ∀ x ∈ T, c x = 1 := by
      intro x hx
      have h := tc x hx
      have : ¬2 ≤ c x := fun t => bad x (tu x hx) x (tu x hx) rfl (bothAdd p h h (fun _ => t))
      omega
    rw [sum_congr rfl ones]; simp
  rw [mass_add,mb,mc]; omega

variable {I : Type} [DecidableEq I] {S : Finset I} {L : V → I}

def piece (L : V → I) (i : I) (a : Cap V) : Cap V := fun x => if L x = i then a x else 0

omit [DecidableEq V] [Fintype V] in
theorem evalsum (S : Finset I) (f : I → Cap V) (x : V) : (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Pi.add_apply,ih]

omit [DecidableEq V] [Fintype V] in
theorem pieceSum (h : ∀ x, 0 < a x → L x ∈ S) : ∑ i ∈ S, piece L i a = a := by
  funext x; rw [evalsum]
  by_cases p : 0 < a x
  · simp [piece,h x p]
  · simp [piece,Nat.eq_zero_of_not_pos p]

omit [DecidableEq V] in
theorem massSum (S : Finset I) (f : I → Cap V) :
    mass (∑ i ∈ S, f i) = ∑ i ∈ S, mass (f i) := by
  simp only [mass,evalsum]; rw [sum_comm]

omit [Fintype V] in
theorem packSum {f : I → Cap V} {r : I → ℕ} (hp : ∀ i ∈ S, Pack G (r i) (f i)) :
    Pack G (∑ i ∈ S, r i) (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp; exact .zero _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hp i (by simp)).add (ih fun j hj => hp j (mem_insert_of_mem hj))

omit [Fintype V] in
theorem pieceInc (L : V → I) (i : I) (a : Cap V) (x : V) :
    piece L i (inc a x) = if L x = i then inc (piece L i a) x else piece L i a := by
  funext y
  by_cases he : y = x
  · subst y; by_cases h : L x = i <;> simp [h,piece,inc]
  · by_cases h : L x = i <;> simp [h,piece,inc,he]

def Aligned (G : Graph V) (L : V → I) (n : ℕ) (a : Cap V) :=
  ∀ (x y : V) (k : ℕ) (d : Cap V), n = k+1 → a = inc (inc d y) x →
    G.adj x y → Pack G k d → L x = L y

omit [Fintype V] in
theorem project (p : Pack G n a) (h : ∀ x, 0 < a x → L x ∈ S) (al : Aligned G L n a) :
    ∃ r : I → ℕ, ∑ i ∈ S, r i = n ∧ ∀ i ∈ S, Pack G (r i) (piece L i a) := by
  induction p with
  | zero => exact ⟨fun _ => 0,by simp,fun _ _ => .zero _⟩
  | @edge n a x y e p ih =>
    have eq := al x y n a rfl rfl e p
    have hy := h x (by simp [inc])
    have sub : Aligned G L n a := by
      rintro u v k d rfl rfl uv pd
      refine al u v (k+1) (inc (inc d y) x) rfl ?_ uv (.edge e pd)
      rw [commute _ u y,commute _ u x,commute d v y,commute _ v x]
    obtain ⟨r,rs,pr⟩ := ih (fun u hu => h u (by simp only [inc];omega)) sub
    refine ⟨fun i => r i + if L x = i then 1 else 0, by simp [sum_add_distrib,rs,hy],?_⟩
    intro i hi
    have t := pr i hi
    rw [pieceInc,pieceInc]
    by_cases hx : L x = i
    · simpa [←eq,hx] using (Pack.edge e t)
    · simpa [←eq,hx] using t

theorem decompose (e : Exact G n a) (h : ∀ x, 0 < a x → L x ∈ S) (al : Aligned G L n a) :
    (∑ i ∈ S, matched G (piece L i a)) = n ∧
    ∀ x, Exposed G n a x →
      Exposed G (matched G (piece L (L x) a)) (piece L (L x) a) x := by
  have eq : (∑ i ∈ S, matched G (piece L i a)) = n := by
    apply le_antisymm
    · apply e.bound
      have p := packSum (S := S) (f := fun i => piece L i a)
        (r := fun i => matched G (piece L i a)) (fun i _ => (exactM G _).1)
      rw [pieceSum h] at p; exact p
    · obtain ⟨r,rs,pr⟩ := project e.1 h al
      exact rs ▸ (show (∑ i ∈ S, r i) ≤ ∑ i ∈ S, matched G (piece L i a) from
        sum_le_sum (fun i hi => (exactM G _).bound (pr i hi)))
  refine ⟨eq,?_⟩
  rintro x ⟨d,rfl,p⟩
  have sub : Aligned G L n d := by
    rintro u v k b rfl rfl uv pb
    refine al u v k (inc b x) rfl ?_ uv (pb.more x)
    rw [commute _ u x,commute b v x]
  obtain ⟨r,rs,pr⟩ := project p (S:=S) (fun u hu => h u (by simp only [inc];omega)) sub
  have le : ∀ i ∈ S, r i ≤ matched G (piece L i (inc d x)) := by
    intro i hi; apply (exactM G _).bound
    rw [pieceInc]; split
    · exact (pr i hi).more _
    · exact pr i hi
  have mem := h x (by simp [inc])
  have rx : r (L x) = matched G (piece L (L x) (inc d x)) := by
    by_contra ne
    have t := sum_lt_sum le ⟨L x,mem,lt_of_le_of_ne (le _ mem) ne⟩
    omega
  rw [← rx,pieceInc,if_pos rfl]
  exact ⟨_,rfl,pr _ mem⟩

end
end Vnum

/-! ## 4. The lower bound (Lemma 3.2) -/

namespace Vnum
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {a b c : Cap V} {x y z : V} {n m : ℕ} {U : Finset V}

-- A full-support replica on B with a perfect matching after deleting
-- any one copy. Its order is 2*r+1; r is the quantity minimized in μ*.
def Critical (G : Graph V) (B : Finset V) (r : ℕ) (a : Cap V) :=
  (∀ x, 0 < a x ↔ x ∈ B) ∧ mass a = 2*r+1 ∧ ∀ x ∈ B, Exposed G r a x

def Admits (G : Graph V) (B : Finset V) := ∃ r a, Critical G B r a

def mu (G : Graph V) (B : Finset V) := if h : Admits G B then Nat.find h else 0

theorem realizes {B : Finset V} (h : Admits G B) : ∃ a, Critical G B (mu G B) a := by
  unfold mu; rw [dif_pos h]; exact Nat.find_spec h

theorem mu_le {B : Finset V} (h : Critical G B n a) : mu G B ≤ n := by
  have t : Admits G B := ⟨_,_,h⟩
  unfold mu; rw [dif_pos t]; exact Nat.find_min' t ⟨_,h⟩

def price (G : Graph V) (U : Finset V) := ∑ B ∈ parts G.adj U, mu G B

def Nb (G : Graph V) (U : Finset V) := Neighborhood G (fun x => x ∈ U)

def Feasible (G : Graph V) (n : ℕ) (U : Finset V) :=
  Cover G (Nb G U) ∧ (∀ B ∈ parts G.adj U, Admits G B) ∧ price G U ≤ n

def score (G : Graph V) (n : ℕ) (U : Finset V) :=
  max (2*n + (parts (Near G) U).card) (n + price G U + (parts G.adj U).card)

def Dset (G : Graph V) (n : ℕ) (a : Cap V) := univ.filter (Exposed G n a)
@[simp] theorem memD : x ∈ Dset G n a ↔ Exposed G n a x := by simp [Dset]

omit [Fintype V] in
theorem uniqueBlock {B : Finset V} (h : B ∈ parts G.adj U) (hx : x ∈ B)
    (no : ∀ y ∈ B, ¬ G.adj x y) : ∀ y ∈ B, y = x := by
  have eq := (blockEq G.symm h hx).2
  intro y hy
  rw [←eq] at hy
  have w := (mem_filter.mp hy).2
  clear hy
  induction w with
  | start => rfl
  | @step u v hw hv e ih =>
    have hv' : v ∈ B := eq ▸ (show v ∈ block G.adj U x from mem_filter.mpr ⟨hv,.step hw hv e⟩)
    exact (no v hv' (ih ▸ e)).elim

omit [Fintype V] in
theorem noTwo (e : Exact G n a) (ex : Exposed G n a y) (xy : G.adj x y) :
    ¬Both G n a x x := by
  intro h
  rcases reroute e.2 ex h with h'|h'
  · exact apart e.2 xy h'
  · exact apart e.2 (G.symm xy) h'

theorem coreComponent {B : Finset V} (h : B ∈ parts G.adj U)
    (e : Exact G n a) (support : ∀ x, 0 < a x ↔ x ∈ B)
    (exp : ∀ x ∈ B, Exposed G n a x) :
    Admits G B ∧ mu G B ≤ n ∧ 2*n+1 ≤ mass a := by
  obtain ⟨x,_,hx,_⟩ := member h
  have lo : 2*n+1 ≤ mass a := by
    obtain ⟨b,rfl,p⟩ := exp x hx
    rw [mass_inc]; have := p.bound; omega
  by_cases single : ∀ y ∈ B, y = x
  · have t : Critical G B 0 (inc 0 x) := by
      refine ⟨?_,by rw [mass_inc]; simp [mass],?_⟩
      · intro y
        simp only [inc, Pi.zero_apply,zero_add]
        by_cases eq : y = x
        · subst y; simp [hx]
        · simp [eq, show y ∉ B from fun hy => eq (single y hy)]
      · intro y hy; rw [single y hy]; exact ⟨_,rfl,.zero _⟩
    exact ⟨⟨_,_,t⟩,le_trans (mu_le t) (Nat.zero_le _),lo⟩
  have bad : ∀ u ∈ B, ∀ v ∈ B, ¬Both G n a u v := by
    intro u hu v hv
    have base : ¬Both G n a u u := by
      by_contra pair
      have all := uniqueBlock h hu (fun y hy uy => noTwo e (exp y hy) uy pair)
      exact single (fun y hy => (all y hy).trans (all x hx).symm)
    have eq := (blockEq G.symm h hu).2
    have w := (mem_filter.mp (show v ∈ block G.adj U u from eq.symm ▸ hv)).2
    clear hv
    induction w with
    | start => exact base
    | @step y z wy hz yz ih =>
      intro t
      have hy : y ∈ B := eq ▸ (show y ∈ block G.adj U u from mem_filter.mpr ⟨wy.last,wy⟩)
      exact apart e.2 yz ((reroute e.2 (exp y hy) t).resolve_left ih)
  -- A universal step relation has just one class on this nonempty block.
  let R : V → V → Prop := fun _ _ => True
  have hs : parts R B ⊆ {B} := by
    intro C hc
    obtain ⟨u,hu,_,rfl⟩ := member hc
    rw [mem_singleton]
    ext y; simp only [block,mem_filter]
    exact ⟨fun k => k.1,fun k => ⟨k,.step (.start hu) k trivial⟩⟩
  have bound := slackBound (R:=R) e (fun u eu => (support u).mp (posOfEx eu))
    (fun u hu v hv _ => bad u hu v hv)
  have one := card_le_card hs
  rw [card_singleton] at one
  have t : Critical G B n a := ⟨support,by omega,exp⟩
  exact ⟨⟨_,_,t⟩,mu_le t,lo⟩

theorem peeled (edge : ∃ u v, G.adj u v) (e : Exact G n a)
    (cov : Cover G (Nb G (Dset G n a))) :
    ∃ b k, Exact G k b ∧ Dset G k b = Dset G n a ∧
      (∀ x, 0 < b x ↔ x ∈ Dset G k b) ∧ k ≤ n ∧ mass a + k = mass b + n := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
  by_cases all : ∀ x, 0 < a x → Exposed G n a x
  · exact ⟨a,n,e,rfl,fun x => by rw [memD];exact ⟨all x,posOfEx⟩,le_rfl,rfl⟩
  push_neg at all
  obtain ⟨x,pos,nx⟩ := all
  have eq : ∀ y, Neighborhood G (Exposed G n a) y ↔ Nb G (Dset G n a) y := by
    intro y; simp [Nb,Neighborhood]
  have col := (colon_iff edge cov).mpr ⟨e,eq⟩
  have gain := (oneCopy e.2).mpr ((noC edge cov col pos).resolve_left nx)
  obtain ⟨c,rfl⟩ := splitAtPos pos
  obtain ⟨k,rfl,ec,ex⟩ := strip e nx gain
  have same : Dset G k c = Dset G (k+1) (inc c x) := by ext; simp [ex]
  rw [← same] at cov
  obtain ⟨b,j,eb,ed,hs,le,eq'⟩ := ih k (by omega) ec cov
  exact ⟨b,j,eb,ed.trans same,hs,by omega,by rw [mass_inc];omega⟩

theorem firstBound (e : Exact G n a) (du : Dset G n a = U) (su : ∀ x, 0 < a x ↔ x ∈ U) :
    (∀ B ∈ parts G.adj U, Admits G B) ∧ price G U ≤ n ∧
      n + price G U + (parts G.adj U).card ≤ mass a := by
  let L := block G.adj U
  let S := parts G.adj U
  have h : ∀ x, 0 < a x → L x ∈ S := fun x p => mem_image_of_mem _ ((su x).mp p)
  have al : Aligned G L n a := by
    rintro u v k d _ rfl uv _
    exact along G.symm ((su u).mp (by simp [inc])) ((su v).mp (by simp [inc])) uv
  obtain ⟨sum,localExp⟩ := decompose e h al
  have each : ∀ B ∈ S, Admits G B ∧ mu G B ≤ matched G (piece L B a) ∧
      2*matched G (piece L B a)+1 ≤ mass (piece L B a) := by
    intro B hb; apply coreComponent hb (exactM G _)
    · intro x
      by_cases eq : L x = B
      · simp only [piece,if_pos eq,su]
        exact ⟨fun hx => eq ▸ selfBlock G.adj hx,fun hx => (blockEq G.symm hb hx).1⟩
      · simp [piece,eq,show x ∉ B from fun hx => eq (blockEq G.symm hb hx).2]
    · intro x hx
      obtain ⟨xu,xb⟩ := blockEq G.symm hb hx
      have t := localExp x (memD.mp (du.symm ▸ xu))
      change L x = B at xb
      rw [xb] at t;exact t
  have pb : price G U ≤ n := by
    rw [←sum]; exact sum_le_sum (fun i hi => (each i hi).2.1)
  have lo := sum_le_sum (s:=S) (fun i hi => (each i hi).2.2)
  rw [sum_add_distrib,←mul_sum,sum,←massSum,pieceSum h] at lo
  simp at lo
  exact ⟨fun i hi => (each i hi).1,pb, by change n + price G U + S.card ≤ _;omega⟩

-- Each type outside D with positive capacity has a neighbor in D.
-- Its partners in maximum packings must also be in D.
theorem secondBound (edge : ∃ u v, G.adj u v) (e : Exact G n a)
    (du : Dset G n a = U) (cov : Cover G (Nb G U)) :
    2*n + (parts (Near G) U).card ≤ mass a := by
  have dx : ∀ i, i ∈ U ↔ Exposed G n a i := by intro i; rw [←du,memD]
  have eq : ∀ y, Neighborhood G (Exposed G n a) y ↔ Nb G U y := by
    intro y; simp [Nb,Neighborhood,dx]
  have col := (colon_iff edge cov).mpr ⟨e,eq⟩
  let f := fun x => if p : Nb G U x then Classical.choose p else x
  let root := fun x => if x ∈ U then x else f x
  have rootout : ∀ x, 0 < a x → x ∉ U → G.adj x (root x) ∧ root x ∈ U := by
    intro x pos nx
    have p := (eq x).mp ((noC edge cov col pos).resolve_left (fun h => nx ((dx x).mpr h)))
    simp only [root,if_neg nx,f,dif_pos p]
    exact Classical.choose_spec p
  let L := fun x => block (Near G) U (root x)
  let S := parts (Near G) U
  have inside : ∀ x ∈ U, L x = block (Near G) U x := by
    intro i hi; simp [L,root,hi]
  have labels : ∀ x, 0 < a x → L x ∈ S := by
    intro i pos; apply mem_image_of_mem
    by_cases hi : i ∈ U
    · simp [root,hi]
    · exact (rootout i pos hi).2
  have toward : ∀ u v, 0 < a u → v ∈ U → G.adj u v → L u = L v := by
    intro u v up hv uv; rw [inside v hv]
    by_cases hu : u ∈ U
    · rw [inside u hu]; exact along nearSymm hu hv (.inl uv)
    · obtain ⟨h,k⟩ := rootout u up hu
      exact along nearSymm k hv (.inr ⟨u,G.symm h,G.symm uv⟩)
  have al : Aligned G L n a := by
    intro u v k d hk ha uv p
    have up : 0 < a u := by rw [ha];simp [inc]
    have vp : 0 < a v := by rw [ha];simp [inc]
    by_cases hu : u ∈ U
    · exact (toward v u vp hu (G.symm uv)).symm
    apply toward u v up _ uv
    have gain := (oneCopy e.2).mpr ((noC edge cov col up).resolve_left (fun t => hu ((dx u).mpr t)))
    rw [hk,ha] at gain
    apply (dx v).mpr
    rw [hk,ha]
    rcases threeCopies gain p with h|h|h
    · apply False.elim; apply hu; apply (dx u).mpr; rw [hk,ha]; exact ⟨_,rfl,h⟩
    · exact ⟨_,commute _ _ _,h⟩
    · exact ⟨_,commute _ _ _,h⟩
  obtain ⟨sum,exp⟩ := decompose e labels al
  have each : ∀ B ∈ S, 2*matched G (piece L B a)+1 ≤ mass (piece L B a) := by
    intro B hb
    obtain ⟨u,hu,_,rfl⟩ := member hb
    have t := exp u ((dx u).mp hu)
    rw [inside u hu] at t
    obtain ⟨b,eqb,p⟩ := t
    have t' := p.bound
    conv_rhs => rw [eqb,mass_inc]
    omega
  have lo := sum_le_sum each
  rw [sum_add_distrib,←mul_sum,sum,←massSum,pieceSum labels] at lo
  simpa [S] using lo

theorem lower (edge : ∃ u v, G.adj u v) {W : V → Prop} (cov : Cover G W)
    (col : Colon G n a W) :
    ∃ U, Feasible G n U ∧ score G n U ≤ mass a ∧ Nb G U = W := by
  obtain ⟨e,hw⟩ := (colon_iff edge cov).mp col
  have we : Nb G (Dset G n a) = W := by
    funext x; apply propext; rw [←hw x]; simp [Nb,Neighborhood]
  rw [←we] at cov
  have sq := secondBound edge e rfl cov
  obtain ⟨b,k,eb,ed,hs,le,eq⟩ := peeled edge e cov
  rw [ed] at hs
  obtain ⟨adm,pb,lb⟩ := firstBound eb ed hs
  exact ⟨_,⟨cov,adm,le_trans pb le⟩,max_le sq (by omega),we⟩

end
end Vnum

/-! ## 5. Constructing a witness (Lemma 3.3) -/

namespace Vnum
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {a b c : Cap V} {x y z : V} {n m : ℕ} {U : Finset V}

def State (G : Graph V) (U : Finset V) (n : ℕ) (a : Cap V) :=
  Exact G n a ∧ (∀ x, Exposed G n a x ↔ x ∈ U) ∧
    ∀ x ∈ U, (∀ y ∈ U, ¬G.adj x y) → a x ≤ 1

theorem baseState (ad : ∀ B ∈ parts G.adj U, Admits G B) :
    ∃ a, State G U (price G U) a ∧ mass a = 2*price G U + (parts G.adj U).card := by
  let S := parts G.adj U
  let L := block G.adj U
  let f := fun B => if h : B ∈ S then Classical.choose (realizes (ad B h)) else (0 : Cap V)
  have cert : ∀ B ∈ S, Critical G B (mu G B) (f B) := by
    intro B hb; simp only [f,dif_pos hb]; exact Classical.choose_spec (realizes (ad B hb))
  have packs : ∀ B ∈ S, Pack G (mu G B) (f B) := by
    intro B hb
    obtain ⟨x,_,hx,_⟩ := member hb
    obtain ⟨d,eq,p⟩ := (cert B hb).2.2 x hx
    rw [eq]; exact p.more _
  let a := ∑ B ∈ S, f B
  have pd : ∀ B ∈ S, ∀ x, 0 < f B x → L x = B :=
    fun B hb x p => (blockEq G.symm hb (((cert B hb).1 x).mp p)).2
  have valA : ∀ x, a x = f (L x) x := by
    intro x; unfold a; rw [evalsum]
    apply sum_eq_single (L x)
    · intro B hb ne; exact Nat.eq_zero_of_not_pos (fun p => ne (pd B hb x p).symm)
    · intro h; simp [f,h]
  have su : ∀ x, 0 < a x ↔ x ∈ U := by
    intro x; rw [valA]
    by_cases h : L x ∈ S
    · rw [(cert _ h).1]; exact ⟨fun hx => (blockEq G.symm h hx).1,selfBlock _⟩
    · have hx : x ∉ U := fun hx => h (mem_image_of_mem _ hx)
      simp [f,h,hx]
  have pc : ∀ B ∈ S, piece L B a = f B := by
    intro B hb; funext x; rw [piece,valA]
    by_cases eq : L x = B
    · simp [eq]
    · rw [if_neg eq]; exact (Nat.eq_zero_of_not_pos (fun t => eq (pd B hb x t))).symm
  have top : Exact G (price G U) a := by
    refine ⟨packSum packs,?_⟩
    intro too
    have al : Aligned G L (price G U + 1) a := by
      intro x y k b _ h xy _
      exact along G.symm ((su x).mp (by rw [h];simp [inc])) ((su y).mp (by rw [h];simp [inc])) xy
    obtain ⟨r,rs,pr⟩ := project too (S:=S) (fun x p => mem_image_of_mem _ ((su x).mp p)) al
    have l : ∀ B ∈ S, r B ≤ mu G B := by
      intro B hb; have hi := (pr B hb).bound; rw [pc B hb,(cert B hb).2.1] at hi; omega
    have bad : (∑ B ∈ S, r B) ≤ price G U := sum_le_sum l
    omega
  refine ⟨a,⟨top,?_,?_⟩,?_⟩
  · intro x; refine ⟨fun h => (su x).mp (posOfEx h),?_⟩
    intro hx
    have hb : L x ∈ S := mem_image_of_mem _ hx
    obtain ⟨b,hb',pb⟩ := (cert _ hb).2.2 x (selfBlock _ hx)
    have t := packSum (r:=mu G) (f:=f) (S:=S.erase (L x)) (fun i hi => packs i (mem_of_mem_erase hi))
    change Exposed G (∑ i ∈ S, mu G i) (∑ i ∈ S, f i) x
    rw [← add_sum_erase S _ hb,← add_sum_erase S f hb,hb',inc_add]
    exact ⟨_,rfl,pb.add t⟩
  · intro x hx no
    have hb : L x ∈ S := mem_image_of_mem _ hx
    have only := uniqueBlock hb (selfBlock G.adj hx)
      (fun y hy => no y ((blockEq G.symm hb hy).1))
    obtain ⟨b,eq,p⟩ := (cert _ hb).2.2 x (selfBlock _ hx)
    have noedge : mu G (L x) = 0 := by
      generalize mu G (L x) = k at p ⊢
      cases k with
      | zero => rfl
      | succ k =>
        cases p with
        | @edge k d u v e _ =>
          have h1 := only u (((cert _ hb).1 u).mp (by rw [eq];simp [inc]))
          have h2 := only v (((cert _ hb).1 v).mp (by rw [eq];simp [inc]))
          rw [h1,h2] at e; exact (G.loopless x e).elim
    have m := (cert _ hb).2.1
    rw [noedge,eq,mass_inc] at m
    have h : b x ≤ mass b := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [valA,eq]; simp [inc];omega
  · unfold a
    rw [massSum, sum_congr rfl (fun B hb => (cert B hb).2.1),sum_add_distrib,← mul_sum]
    simp [price,S]

theorem merge (st : State G U n a) (large : 2*n+(parts (Near G) U).card < mass a) :
    ∃ b, State G U (n+1) b ∧ mass b = mass a + 1 := by
  obtain ⟨e,ex,thin⟩ := st
  have base : ∀ x ∈ U, ¬Both G n a x x := by
    intro x hx both
    have t := thin x hx (fun y hy xy => noTwo e ((ex y).mpr hy) xy both)
    obtain ⟨d,hd,_⟩ := both
    rw [hd] at t; simp [inc] at t
  have joint : ∃ x ∈ U, ∃ y ∈ U, Near G x y ∧ Both G n a x y := by
    by_contra h
    push_neg at h
    apply Nat.not_le_of_lt large
    apply slackBound e (fun x he => (ex x).mp he)
    intro x hx y hy eq
    have w := (mem_filter.mp (show y ∈ block (Near G) U x from eq.symm ▸ selfBlock _ hy)).2
    exact propagate e (fun i u => (ex i).mpr u) (base x hx) h w
  obtain ⟨x,hx,y,hy,r|⟨w,xw,yw⟩,both⟩ := joint
  · exact (apart e.2 r both).elim
  have out : w ∉ U := by
    intro hw
    exact apart e.2 (G.symm yw) ((reroute e.2 ((ex w).mpr hw) both).resolve_left (apart e.2 xw))
  have aug := (oneCopy e.2).mpr (show Neighborhood G (Exposed G n a) w from
    ⟨x,G.symm xw,(ex x).mpr hx⟩)
  refine ⟨inc a w,⟨⟨aug,fun h => e.2 (dropOne h)⟩,?_,?_⟩,mass_inc _ _⟩
  · intro z
    constructor
    · rintro ⟨d,h,p⟩
      by_cases h' : w = z
      · subst z; exact (e.2 (by rw [cancel h]; exact p)).elim
      obtain ⟨c,rfl,rfl⟩ := diamond h h'
      exact (ex z).mp ⟨_,rfl,dropOne p⟩
    · intro hz
      rcases reroute e.2 ((ex z).mpr hz) both with ⟨d,rfl,p⟩|b
      · exact ⟨_,commute _ _ _,.edge (G.symm xw) p⟩
      · obtain ⟨d,rfl,p⟩ := b.symm
        exact ⟨_,commute _ _ _,.edge (G.symm yw) p⟩
  · intro z hz isolated
    have ne : z ≠ w := by rintro rfl; contradiction
    simpa [inc,ne] using thin z hz isolated

omit [Fintype V] in
theorem exMore (h : Exposed G n a x) (z : V) : Exposed G n (inc a z) x := by
  obtain ⟨b,rfl,p⟩ := h; exact ⟨_,commute _ _ _,p.more _⟩

-- Add an edge to a component that already has two exposed adjacent types.
omit [Fintype V] in
theorem pairBound (e : Exact G n a) (hx : Exposed G n a x) (hy : Exposed G n a y)
    (xy : G.adj x y) : ¬Pack G (n+2) (inc (inc a y) x) := by
  intro p
  obtain ⟨b,rfl,q⟩ := hy
  rcases threeCopies p q with h|h|h
  · exact e.2 h
  · exact e.2 h
  · obtain ⟨u,xu,c,rfl,pc⟩ := (oneCopy (G:=G) (n:=n) (a:=b)
      (fun h => e.2 (h.more y))).mp h
    rcases reroute e.2 hx (show Both G n (inc (inc c u) y) u y from ⟨_,rfl,pc⟩) with a'|a'
    · exact apart e.2 (G.symm xu) a'
    · exact apart e.2 xy a'

theorem padding (edge : ∃ u v, G.adj u v) {W : V → Prop} (cov : Cover G W)
    (col : Colon G n a W) : ∃ b, Colon G (n+1) b W ∧ mass b = mass a + 2 := by
  obtain ⟨e,eq⟩ := (colon_iff edge cov).mp col
  have t : Threshold G n a W := fun x => (oneCopy e.2).trans (eq x)
  obtain ⟨x,y,xy,opts⟩ : ∃ x y, G.adj x y ∧
      (¬W y ∨ (Exposed G n a x ∧ Exposed G n a y)) := by
    obtain ⟨u,v,h⟩ := edge
    have someW : ∃ w, W w := (cov h).elim (fun t => ⟨u,t⟩) (fun t => ⟨v,t⟩)
    obtain ⟨w,hw⟩ := someW
    obtain ⟨y,wy,ey⟩ := (eq w).mpr hw
    by_cases h : W y
    · obtain ⟨x,yx,ex⟩ := (eq y).mpr h
      exact ⟨x,y,G.symm yx,.inr ⟨ex,ey⟩⟩
    · exact ⟨w,y,wy,.inl h⟩
  refine ⟨inc (inc a y) x,colonFromTests cov ?_ ?_,by rw [mass_inc,mass_inc]⟩
  · intro z; rw [commute _ x z,commute a y z]
    constructor
    · intro p
      apply Classical.byContradiction; intro hz
      rcases opts with ny|⟨ex,ey⟩
      · exact noPair cov t ny hz (dropOne p)
      · have ez : Exact G n (inc a z) := ⟨e.1.more _,fun q => hz ((t z).mp q)⟩
        exact pairBound ez (exMore ex z) (exMore ey z) xy p
    · exact fun wz => .edge xy ((t z).mpr wz)
  · rcases opts with ny|⟨ex,ey⟩
    · exact fun p => ny ((t y).mp (dropOne p))
    · exact pairBound e ex ey xy

theorem padTo (edge : ∃ u v, G.adj u v) {W : V → Prop} (cov : Cover G W)
    (col : Colon G m a W) (le : m ≤ n) :
    ∃ b, Colon G n b W ∧ mass b + 2*m = mass a + 2*n := by
  induction le with
  | refl => exact ⟨_,col,rfl⟩
  | step _ ih =>
    obtain ⟨b,h,mb⟩ := ih
    obtain ⟨c,t,mc⟩ := padding edge cov h
    exact ⟨_,t,by omega⟩

omit [Fintype V] in
theorem stateCol (edge : ∃ u v, G.adj u v) (cov : Cover G (Nb G U))
    (st : State G U n a) : Colon G n a (Nb G U) := by
  apply (colon_iff edge cov).mpr
  exact ⟨st.1,by intro x; simp only [Nb,Neighborhood,st.2.1]⟩

theorem upperAux (edge : ∃ u v, G.adj u v) (cov : Cover G (Nb G U))
    (st : State G U m a) (le : m ≤ n) :
    ∃ b, Colon G n b (Nb G U) ∧
      mass b = max (2*n+(parts (Near G) U).card) (mass a + (n-m)) := by
  have aux : ∀ k m a, n = m+k → State G U m a →
      ∃ b, Colon G n b (Nb G U) ∧
        mass b = max (2*n+(parts (Near G) U).card) (mass a + (n-m)) := by
    intro k; induction k with
    | zero =>
      rintro m a hm s
      have col := stateCol edge cov s
      have deq : Dset G m a = U := by ext; simp [s.2.1]
      have lo := secondBound edge s.1 deq cov
      rw [hm]; exact ⟨_,col,by omega⟩
    | succ k ih =>
      intro m a hm s
      by_cases large : 2*m+(parts (Near G) U).card < mass a
      · obtain ⟨b,t,mb⟩ := merge s large
        obtain ⟨c,cc,mc⟩ := ih (m+1) b (by omega) t
        exact ⟨_,cc,by omega⟩
      · have deq : Dset G m a = U := by ext; simp [s.2.1]
        have lo := secondBound edge s.1 deq cov
        obtain ⟨b,t,mb⟩ := padTo edge cov (stateCol edge cov s) (show m ≤ n by omega)
        exact ⟨_,t,by omega⟩
  exact aux (n-m) m a (by omega) st

theorem upper (edge : ∃ u v, G.adj u v) (f : Feasible G n U) :
    ∃ a, Colon G n a (Nb G U) ∧ mass a = score G n U := by
  obtain ⟨b,s,mb⟩ := baseState f.2.1
  obtain ⟨a,col,ma⟩ := upperAux edge f.1 s f.2.2
  have le := f.2.2
  exact ⟨_,col,by unfold score; omega⟩

end
end Vnum

/-! ## 6. Existence of feasible sets and of a minimum -/

namespace Vnum
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {a b c : Cap V} {x y z : V} {n m : ℕ} {U : Finset V}

def Independent (G : Graph V) (U : Finset V) :=
  ∀ x ∈ U, ∀ y ∈ U, ¬G.adj x y

theorem feasible_exists (G : Graph V) (n : ℕ) : ∃ U, Feasible G n U := by
  let S := Finset.univ.filter (Independent G)
  have sn : S.Nonempty := ⟨∅,by simp [S, Independent]⟩
  obtain ⟨U,hu,mx⟩ := exists_max_image S Finset.card sn
  have ind := (mem_filter.mp hu).2
  have outside : ∀ x, ¬Nb G U x → x ∈ U := by
    intro x h
    by_contra nx
    have t : insert x U ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact G.loopless _ ij
      · exact h ⟨_,ij,b⟩
      · exact h ⟨_,G.symm ij,a⟩
      · exact ind _ a _ b ij
    have lt := mx _ t
    rw [card_insert_of_not_mem nx] at lt;omega
  have cov : Cover G (Nb G U) := by
    intro u v uv; by_cases h : Nb G U u
    · exact .inl h
    · exact .inr ⟨_,G.symm uv,outside u h⟩
  have each : ∀ B ∈ parts G.adj U, Admits G B ∧ mu G B = 0 := by
    intro B hb
    obtain ⟨x,hx,xb,_⟩ := member hb
    have only := uniqueBlock hb xb (fun y yb => ind x hx y (blockEq G.symm hb yb).1)
    have c : Critical G B 0 (inc 0 x) := by
      refine ⟨?_,by rw [mass_inc];simp [mass],?_⟩
      · intro i; by_cases h : i = x
        · subst i; simp [inc,xb]
        · simp [inc,h,show i ∉ B from fun t => h (only i t)]
      · intro i hi; rw [only i hi];exact ⟨_,rfl,.zero _⟩
    exact ⟨⟨_,_,c⟩,Nat.eq_zero_of_le_zero (mu_le c)⟩
  exact ⟨U,cov,fun i hi => (each i hi).1,by
    unfold price;rw [sum_eq_zero fun i hi => (each i hi).2];omega⟩

-- The right side of Theorem 1.1, with t = n + 1.
theorem attained (G : Graph V) (n : ℕ) : ∃ d, ∃ U, Feasible G n U ∧ score G n U = d := by
  obtain ⟨U,h⟩ := feasible_exists G n; exact ⟨_,U,h,rfl⟩

def optimum (G : Graph V) (n : ℕ) := Nat.find (attained G n)

theorem optimum_spec (G : Graph V) (n : ℕ) :
    ∃ U, Feasible G n U ∧ score G n U = optimum G n := by
  unfold optimum; exact Nat.find_spec (attained G n)

theorem optimum_le (f : Feasible G n U) : optimum G n ≤ score G n U := by
  unfold optimum; exact Nat.find_min' _ ⟨_,f,rfl⟩

theorem cap_list (a b : Cap V) : ∃ xs, addCopies a xs = b+a ∧
    ∀ x, x ∈ xs ↔ 0 < b x := by
  generalize eq : mass b = n
  induction n generalizing b with
  | zero =>
    have bz : b = 0 := by
      funext x
      have t : b x ≤ mass b := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ x)
      simp only [Pi.zero_apply];omega
    exact ⟨[],by simp [addCopies,bz],by simp [bz]⟩
  | succ n ih =>
    have pos : ∃ x, 0 < b x := by
      by_contra h; push_neg at h
      have t : mass b = 0 := sum_eq_zero fun x _ => Nat.eq_zero_of_le_zero (h x)
      omega
    obtain ⟨x,hx⟩ := pos
    obtain ⟨c,rfl⟩ := splitAtPos hx
    rw [mass_inc] at eq
    obtain ⟨xs,h,mem⟩ := ih c (by omega)
    refine ⟨x::xs,by rw [addCopies,pushInc,h,inc_add],?_⟩
    intro y;by_cases e : y = x <;> simp [inc,e,mem]

end
end Vnum

/-! ## 7. The non-bipartite component criterion -/

namespace Vnum
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {a b c : Cap V} {x y z : V} {n m : ℕ} {U : Finset V}

-- A non-bipartite component is one with no proper two-coloring.
def Bip (G : Graph V) (B : Finset V) :=
  ∃ c : V → Prop, ∀ x ∈ B, ∀ y ∈ B, G.adj x y → (c x ↔ ¬c y)

def Small (B : Finset V) := ∀ x ∈ B, ∀ y ∈ B, x = y

variable {B : Finset V}

def Inside (a : Cap V) (B : Finset V) := ∀ i, 0 < a i → i ∈ B

def Whole (G : Graph V) (B : Finset V) (n : ℕ) (a : Cap V) :=
  Pack G n a ∧ mass a = 2*n ∧ Inside a B

theorem wholeAdd (p : Whole G B n a) (q : Whole G B m b) : Whole G B (n+m) (a+b) := by
  refine ⟨p.1.add q.1, by rw [mass_add,p.2.1,q.2.1];omega,?_⟩
  intro i h; rw [Pi.add_apply] at h
  by_cases v : 0 < a i
  · exact p.2.2 i v
  · exact q.2.2 i (by omega)

-- An exchange of the unmatched vertex along an even walk.
def Shift (G : Graph V) (B : Finset V) (x y : V) :=
  ∃ n a b, Whole G B n a ∧ Whole G B n b ∧ inc a x = inc b y

theorem shiftRefl (x : V) : Shift G B x x := by
  have w : Whole G B 0 0 := ⟨.zero _,by simp [mass],by intro i; simp⟩
  exact ⟨_,_,_,w,w,rfl⟩

theorem Shift.symm (p : Shift G B x y) : Shift G B y x := by
  obtain ⟨_,_,_,u,v,h⟩ := p; exact ⟨_,_,_,v,u,h.symm⟩

theorem Shift.trans (p : Shift G B x y) (q : Shift G B y z) : Shift G B x z := by
  obtain ⟨n,a,b,u,v,h⟩ := p
  obtain ⟨m,c,d,r,s,k⟩ := q
  refine ⟨_,_,_,wholeAdd u r,wholeAdd v s,?_⟩
  rw [← inc_add,h,inc_add,add_comm b c,← inc_add,k,
    inc_add,add_comm d b]

theorem doubleStep (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : G.adj x y) (zy : G.adj z y) : Shift G B x z := by
  have unit : ∀ u ∈ B, G.adj u y → Whole G B 1 (inc (inc 0 y) u) := by
    intro u hu e
    refine ⟨.edge e (.zero _),by rw [mass_inc,mass_inc];simp [mass],?_⟩
    intro i h
    by_cases v : i = u
    · exact v.symm ▸ hu
    by_cases w : i = y
    · exact w.symm ▸ hy
    simp [inc,v,w] at h
  exact ⟨_,_,_,unit z hz zy,unit x hx xy,commute _ _ _⟩

theorem shiftAll (hb : B ∈ parts G.adj U) (non : ¬ Bip G B) (x : V) (hx : x ∈ B) :
    ∀ y ∈ B, Shift G B x y := by
  obtain ⟨u,hu,v,hv,uv,s⟩ : ∃ u ∈ B, ∃ v ∈ B, G.adj u v ∧ Shift G B u v := by
    by_contra miss
    push_neg at miss
    apply non
    refine ⟨Shift G B x,?_⟩
    have eq := (blockEq G.symm hb hx).2
    have parity : ∀ y ∈ B, Shift G B x y ∨ ∃ t ∈ B, G.adj t y ∧ Shift G B x t := by
      intro y hy
      have w := (mem_filter.mp (show y ∈ block G.adj U x from eq.symm ▸ hy)).2
      clear hy
      induction w with
      | start => exact .inl (shiftRefl _)
      | @step i j w hj ij ih =>
        have ib : i ∈ B := eq ▸ (show i ∈ block G.adj U x from mem_filter.mpr ⟨w.last,w⟩)
        have jb : j ∈ B := eq ▸ (show j ∈ block G.adj U x from mem_filter.mpr ⟨hj,.step w hj ij⟩)
        rcases ih with q|⟨t,ht,ti,q⟩
        · exact .inr ⟨_,ib,ij,q⟩
        · exact .inl (q.trans (doubleStep ht ib jb ti (G.symm ij)))
    intro i hi j hj ij
    refine ⟨fun a b => miss i hi j hj ij (a.symm.trans b),fun nj => ?_⟩
    obtain ⟨t,ht,tj,q⟩ := (parity j hj).resolve_left nj
    exact q.trans (doubleStep ht hj hi tj ij)
  have eq := (blockEq G.symm hb hu).2
  have reach : ∀ y ∈ B, Shift G B u y := by
    intro y hy
    have w := (mem_filter.mp (show y ∈ block G.adj U u from eq.symm ▸ hy)).2
    suffices z : Shift G B u y ∧ ∃ t ∈ B, G.adj t y ∧ Shift G B u t from z.1
    clear hy
    induction w with
    | start => exact ⟨shiftRefl _,v,hv,G.symm uv,s⟩
    | @step i j w hj ij ih =>
      have ib : i ∈ B := eq ▸ (show i ∈ block G.adj U u from mem_filter.mpr ⟨w.last,w⟩)
      have jb : j ∈ B := eq ▸ (show j ∈ block G.adj U u from mem_filter.mpr ⟨hj,.step w hj ij⟩)
      obtain ⟨q,t,ht,ti,r⟩ := ih
      exact ⟨r.trans (doubleStep ht ib jb ti (G.symm ij)),i,ib,ij,q⟩
  exact fun y hy => (reach x hx).symm.trans (reach y hy)

theorem admitsOfShift (hx : x ∈ B) (rel : ∀ y ∈ B, Shift G B x y) : Admits G B := by
  have glue : ∀ T : Finset V, T ⊆ B → ∃ n a, Whole G B n a ∧
      ∀ y ∈ T, Exposed G n (inc a x) y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0,0,⟨.zero _,by simp [mass],by intro; simp⟩,by simp⟩
    | @insert i T hi ih =>
      intro sub
      obtain ⟨n,a,w,h⟩ := ih (fun _ ht => sub (mem_insert_of_mem ht))
      obtain ⟨m,b,c,p,q,k⟩ := rel i (sub (mem_insert_self _ _))
      refine ⟨_,_,wholeAdd w p,?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | yt
      · refine ⟨a+c,?_,w.1.add q.1⟩
        rw [add_comm a b,←inc_add,k,inc_add,add_comm c a]
      · obtain ⟨d,e,t⟩ := h y yt
        exact ⟨d+b,by rw [←inc_add,e,inc_add],t.add p.1⟩
  obtain ⟨n,a,w,h⟩ := glue B (by exact fun _ t => t)
  refine ⟨n,inc a x,?_,by rw [mass_inc,w.2.1],h⟩
  intro y
  by_cases eq : y = x
  · subst y; simp [inc,hx]
  · exact ⟨fun t => w.2.2 _ (by simpa [inc,eq] using t),fun t => posOfEx (h _ t)⟩

def colorMass (c : V → Prop) (a : Cap V) := ∑ i, if c i then a i else 0

theorem colorInc (c : V → Prop) (a : Cap V) (x : V) :
    colorMass c (inc a x) = colorMass c a + if c x then 1 else 0 := by
  have eq : ∀ i : V, (if c i then inc a x i else 0) =
      (if c i then a i else 0) + (if i = x then (if c x then 1 else 0) else 0) := by
    intro i; by_cases v : i = x
    · subst i; by_cases f : c x <;> simp [inc,f]
    · simp [inc,v]
  unfold colorMass; simp only [eq,sum_add_distrib]; simp

theorem balanced {c : V → Prop}
    (col : ∀ x ∈ B, ∀ y ∈ B, G.adj x y → (c x ↔ ¬ c y))
    (p : Pack G n a) (size : mass a = 2*n) (inside : Inside a B) :
    colorMass c a = n := by
  induction p with
  | zero a =>
    have h : colorMass c a ≤ mass a := by
      apply sum_le_sum;intro i _; split <;> simp
    omega
  | @edge n a x y e _ ih =>
    rw [mass_inc,mass_inc] at size
    have t := ih (by omega) (fun i hi => inside i (by simp only [inc];omega))
    have h := col x (inside _ (by simp [inc])) y (inside _ (by simp [inc])) e
    rw [colorInc,colorInc,t,h]
    by_cases cy : c y <;> simp [cy]

theorem componentCriterion (hb : B ∈ parts G.adj U) :
    Admits G B ↔ Small B ∨ ¬Bip G B := by
  obtain ⟨x,_,hx,_⟩ := member hb
  constructor
  · rintro ⟨n,a,supp,sz,ex⟩
    apply or_iff_not_imp_left.mpr
    intro big
    rintro ⟨c,col⟩
    have counts : ∀ i ∈ B, colorMass c a = n + (if c i then 1 else 0) := by
      intro i hi
      obtain ⟨b,eq,t⟩ := ex i hi
      rw [eq,colorInc]
      have h : mass b = 2*n := by rw [eq,mass_inc] at sz;omega
      rw [balanced col t h (fun v p => (supp _).mp (by rw [eq];simp only [inc];omega))]
    have no : ∀ y ∈ B, ¬G.adj x y := by
      intro y hy xy
      have h := (counts x hx).symm.trans (counts y hy)
      rw [col x hx y hy xy] at h
      by_cases cy : c y <;> simp [cy] at h
    have sing := uniqueBlock hb hx no
    exact big (fun u hu v hv => (sing u hu).trans (sing v hv).symm)
  · intro h; apply admitsOfShift hx
    rcases h with sing|non
    · intro y hy;rw [sing y hy x hx]; exact shiftRefl _
    · exact shiftAll hb non x hx

end
end Vnum

/-! ## 8. Labelled replica graphs and matchings -/

namespace Vnum
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {a b c : Cap V} {x y z : V} {n m : ℕ} {U : Finset V}

-- Concrete labelled copies. Numbers start at zero and two slots are
-- adjacent exactly when their original vertices are adjacent.

abbrev Slot (V : Type) := V × ℕ

def copies (a : Cap V) : Finset (Slot V) :=
  univ.biUnion fun x => (range (a x)).image (fun k => (x,k))

def tally (S : Finset (Slot V)) : Cap V := fun x => (S.filter fun i => i.1 = x).card
variable {S : Finset (Slot V)} {p q : Slot V}

@[simp] theorem memCopies : p ∈ copies a ↔ p.2 < a p.1 := by
  rcases p with ⟨x,k⟩; simp [copies]

theorem tallyCopies (a : Cap V) : tally (copies a) = a := by
  funext x
  have eq : ((copies a).filter fun i => i.1 = x) =
      (range (a x)).image (fun k => (x,k)) := by
    ext ⟨y,i⟩; by_cases h : y = x
    · subst y; simp
    · simp [h,Ne.symm h]
  rw [tally,eq,card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj h).2),card_range]

omit [Fintype V] in
theorem tallyInsert (h : p ∉ S) : tally (insert p S) = inc (tally S) p.1 := by
  funext x; by_cases hx : p.1 = x
  · subst x; simp [tally,inc,filter_insert,h]
  · simp [tally,inc,filter_insert,hx,Ne.symm hx]

omit [Fintype V] in
theorem tallyErase (h : p ∈ S) : tally S = inc (tally (S.erase p)) p.1 := by
  have t := tallyInsert (S:=S.erase p) (p:=p) (not_mem_erase _ _)
  rw [insert_erase h] at t; exact t

omit [Fintype V] in
theorem tallyPos (h : 0 < tally S x) : ∃ p ∈ S, p.1 = x := by
  obtain ⟨p,hp⟩ := card_pos.mp h
  exact ⟨p,mem_filter.mp hp⟩

theorem massTally (S : Finset (Slot V)) : mass (tally S) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [tally,mass]
  | insert p S h ih => rw [tallyInsert h,mass_inc,ih,card_insert_of_not_mem h]

-- Recursive selection of n disjoint edges among the available slots.
inductive Matching (G : Graph V) : ℕ → Finset (Slot V) → Prop
  | empty (S) : Matching G 0 S
  | pick {S n p q} : p ∈ S → q ∈ S.erase p → G.adj p.1 q.1 →
      Matching G n ((S.erase p).erase q) → Matching G (n+1) S

omit [Fintype V] in
theorem matching_iff : Matching G n S ↔ Pack G n (tally S) := by
  constructor
  · intro h; induction h with
    | empty => exact .zero _
    | pick hp hq e _ ih =>
      rw [tallyErase hp,tallyErase hq]
      exact .edge e ih
  · intro h
    generalize he : tally S = a at h
    induction h generalizing S with
    | zero => exact .empty _
    | @edge n a x y e _ ih =>
      obtain ⟨p,hp,px⟩ := tallyPos (S:=S) (x:=x) (by rw [he];simp [inc])
      subst x
      rw [tallyErase hp] at he
      have h' := cancel he
      obtain ⟨q,hq,qy⟩ := tallyPos (S:=S.erase p) (x:=y) (by rw [h'];simp [inc])
      subst y
      rw [tallyErase hq] at h'
      exact .pick hp hq e (ih (cancel h'))

theorem matchingCopies : Matching G n (copies a) ↔ Pack G n a := by
  rw [matching_iff,tallyCopies]

def Perfect (G : Graph V) (S : Finset (Slot V)) :=
  ∃ r, S.card = 2*r ∧ Matching G r S

def FactorCritical (G : Graph V) (S : Finset (Slot V)) :=
  ∀ p ∈ S, Perfect G (S.erase p)

theorem critical_iff {B : Finset V} :
    Critical G B n a ↔ (∀ x, 0 < a x ↔ x ∈ B) ∧
      (copies a).card = 2*n+1 ∧ FactorCritical G (copies a) := by
  have card : (copies a).card = mass a := by rw [← massTally,tallyCopies]
  rw [card]
  constructor
  · rintro ⟨su,sz,ex⟩
    refine ⟨su,sz,?_⟩
    intro p hp
    obtain ⟨d,hd,t⟩ := ex p.1 ((su _).mp (by have := memCopies.mp hp;omega))
    have eq := tallyErase hp
    rw [tallyCopies] at eq; have eq := hd.symm.trans eq
    exact ⟨n,by rw [card_erase_of_mem hp,card,sz];omega,
      matching_iff.mpr (by rw [←cancel eq]; exact t)⟩
  · rintro ⟨su,sz,fc⟩
    refine ⟨su,sz,?_⟩
    intro x hx
    have mem : (x,0) ∈ copies a := memCopies.mpr ((su x).mpr hx)
    obtain ⟨k,kc,m⟩ := fc _ mem
    rw [card_erase_of_mem mem,card,sz] at kc
    have eq : k = n := by omega
    subst k
    have h := tallyErase mem; rw [tallyCopies] at h
    exact ⟨_,h,matching_iff.mp m⟩

end
end Vnum

/-! ## 9. The polynomial ring, edge ideal and prime colons -/

namespace Vnum
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {a b c : Cap V} {x y z : V} {n m : ℕ} {U : Finset V}

open MvPolynomial
open scoped Pointwise
variable {K : Type} [Field K]

abbrev Poly (V K : Type) [Field K] := MvPolynomial V K

def expVec (a : Cap V) : V →₀ ℕ := Finsupp.equivFunOnFinite.symm a
omit [DecidableEq V] in
@[simp] theorem vecApply (a : Cap V) (x : V) : expVec a x = a x := rfl

theorem vecInc (a : Cap V) (x : V) :
    expVec (inc a x) = expVec a + Finsupp.single x 1 := by
  ext i; simp [inc,Finsupp.single_apply,eq_comm]

omit [DecidableEq V] in
theorem vecDeg (s : V →₀ ℕ) : s.degree = mass (V:=V) s := by
  unfold Finsupp.degree mass
  exact sum_subset (subset_univ _) fun i _ hi => Finsupp.not_mem_support_iff.mp hi

def EdgeSet (K : Type) [Field K] (G : Graph V) : Set (Poly V K) :=
  {f | ∃ x y, G.adj x y ∧ f = X x * X y}

def edgeIdeal (K : Type) [Field K] (G : Graph V) := Ideal.span (EdgeSet K G)

def gens (G : Graph V) (n : ℕ) : Set (V →₀ ℕ) :=
  {s | ∃ es : List (V × V), es.length = n ∧ (∀ e ∈ es, G.adj e.1 e.2) ∧ s = expVec (usage es)}

def terms (K : Type) [Field K] (G : Graph V) (n : ℕ) : Set (Poly V K) :=
  (fun s => monomial s (1:K)) '' gens G n

theorem consTerm (x y : V) (es : List (V × V)) :
    monomial (expVec (usage ((x,y)::es))) (1:K) =
      monomial (expVec (usage es)) 1 * (X x * X y) := by
  rw [usage,vecInc,vecInc]
  change _ = _ * (monomial (Finsupp.single x 1) 1 * monomial (Finsupp.single y 1) 1)
  rw [monomial_mul,monomial_mul,add_assoc,add_comm (Finsupp.single y 1)]
  simp

theorem termSucc (K : Type) [Field K] (G : Graph V) (n : ℕ) :
    terms K G (n+1) = terms K G n * EdgeSet K G := by
  ext f; constructor
  · rintro ⟨s,⟨es,he,valid,rfl⟩,rfl⟩
    cases es with
    | nil => simp at he
    | cons e es =>
      rcases e with ⟨u,v⟩
      apply Set.mem_mul.mpr
      refine ⟨_,⟨_,⟨es,by simpa using he,fun e h => valid _ (List.mem_cons_of_mem _ h),rfl⟩,rfl⟩,
        _,⟨u,v,valid (u,v) List.mem_cons_self,rfl⟩,(consTerm u v es).symm⟩
  · intro h
    obtain ⟨_,⟨_,⟨es,he,valid,rfl⟩,rfl⟩,_,⟨u,v,uv,rfl⟩,rfl⟩ := Set.mem_mul.mp h
    refine ⟨_,⟨(u,v)::es,by simp [he],?_,rfl⟩,consTerm _ _ _⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|ht
    · exact uv
    · exact valid _ ht

theorem powSpan (K : Type) [Field K] (G : Graph V) (n : ℕ) :
    (edgeIdeal K G)^n = Ideal.span (terms K G n) := by
  induction n with
  | zero =>
    have t : terms K G 0 = {1} := by
      have e0 : expVec (usage ([] : List (V × V))) = 0 := by ext; simp [usage]
      ext f
      simp [terms,gens,e0,monomial_zero',eq_comm]
    rw [t,Ideal.span_singleton_one,pow_zero,Ideal.one_eq_top]
  | succ n ih => rw [pow_succ,ih,edgeIdeal,Ideal.span_mul_span',termSucc]

theorem inPow {p : Poly V K} :
    p ∈ (edgeIdeal K G)^n ↔ ∀ s ∈ p.support, Pack G n s := by
  rw [powSpan,terms,mem_ideal_span_monomial_image]
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  rw [pack_iff_divides]
  constructor
  · rintro ⟨u,⟨es,h,t,rfl⟩,le⟩
    exact ⟨es,h,t,fun i => le i⟩
  · rintro ⟨es,h,t,le⟩
    exact ⟨_,⟨es,h,t,rfl⟩,fun i => le i⟩

-- The annihilator of the class of f in R / I.
def quotientBy (J : Ideal (Poly V K)) (f : Poly V K) : Ideal (Poly V K) :=
  J.colon (Ideal.span {f})

def witness (J : Ideal (Poly V K)) (d : ℕ) :=
  ∃ f : Poly V K, IsHomogeneous f d ∧ (quotientBy J f).IsPrime

omit [DecidableEq V] [Fintype V] in
theorem coordPrime (W : Set V) :
    (Ideal.span (X '' W : Set (Poly V K))).IsPrime := by
  let J := Ideal.span (X '' W : Set (Poly V K))
  let g := fun i => if i ∈ W then 0 else (X i : Poly V K)
  let F : Poly V K →ₐ[K] Poly V K := aeval g
  have eq : J = RingHom.ker F := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change F (X i) = 0
      simp [F,aeval_X,g,hi]
    · intro p hp
      have diff : p - F p ∈ J := by
        clear hp
        induction p using MvPolynomial.induction_on with
        | C r => simp [F,aeval_C]
        | add p q ih jh =>
          rw [map_add, add_sub_add_comm]; exact J.add_mem ih jh
        | mul_X p i ih =>
          rw [map_mul]
          by_cases hi : i ∈ W
          · have z : F (X i) = 0 := by simp [F,g,hi]
            rw [z,mul_zero,sub_zero]
            exact J.mul_mem_left p (Ideal.subset_span ⟨i,hi,rfl⟩)
          · have z : F (X i) = X i := by simp [F,g,hi]
            rw [z,← sub_mul]; exact J.mul_mem_right _ ih
      rw [show F p = 0 from hp,sub_zero] at diff; exact diff
  change J.IsPrime
  rw [eq]; exact RingHom.ker_isPrime F

omit [DecidableEq V] [Fintype V] in
theorem shifted {p : Poly V K} {s : V →₀ ℕ} (hs : s ∈ p.support) (t : V →₀ ℕ) :
    s+t ∈ (p * monomial t (1:K)).support := by
  rw [mem_support_iff,coeff_mul_monomial,mul_one]
  exact mem_support_iff.mp hs

theorem realizeColon (K : Type) [Field K] {W : V → Prop}
    (c : Colon G n a W) :
    quotientBy (edgeIdeal K G ^ (n+1)) (monomial (expVec a) 1) =
      Ideal.span (X '' {x | W x}) := by
  ext p
  rw [quotientBy,Ideal.mem_colon_singleton,inPow,mem_ideal_span_X_image]
  have test : ∀ s : V →₀ ℕ, Pack G (n+1) (s + expVec a : V →₀ ℕ) ↔
      ∃ i, W i ∧ s i ≠ 0 := by
    intro s
    obtain ⟨xs,h,mem⟩ := cap_list a s
    have test := c xs
    rw [h] at test
    simpa only [Hits,mem,Nat.pos_iff_ne_zero,and_comm] using test
  constructor
  · exact fun h s hs => (test s).mp (h _ (shifted hs _))
  · intro h s hs
    have t := support_mul p (monomial (expVec a) 1) hs
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp t
    simp [support_monomial] at hv
    subst v; exact (test u).mpr (h u hu)

theorem fromColon (K : Type) [Field K] {W : V → Prop}
    (c : Colon G n a W) : witness (edgeIdeal K G ^ (n+1)) (mass a) := by
  refine ⟨monomial (expVec a) 1,isHomogeneous_monomial _ (vecDeg _),?_⟩
  rw [realizeColon K c]
  exact coordPrime _

-- A product outside a prime P can simultaneously kill any finite
-- family of terms, provided each is killed by some multiplier outside P.
omit [Fintype V] in
theorem avoid {J P : Ideal (Poly V K)} (hp : P.IsPrime) (p : Poly V K)
    (S : Finset (V →₀ ℕ))
    (h : ∀ s ∈ S, ∃ g : Poly V K, g ∉ P ∧ g * monomial s (coeff s p) ∈ J) :
    ∃ g : Poly V K, g ∉ P ∧ ∀ s ∈ S, g * monomial s (coeff s p) ∈ J := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h),by simp⟩
  | @insert t S ht ih =>
    obtain ⟨f,hf,q⟩ := h t (mem_insert_self _ _)
    obtain ⟨g,hg,r⟩ := ih (fun s hs => h s (mem_insert_of_mem hs))
    refine ⟨f*g,hp.mul_not_mem hf hg,?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|h'
    · rw [mul_comm f g,mul_assoc]; exact J.mul_mem_left _ q
    · rw [mul_assoc];exact J.mul_mem_left _ (r s h')

theorem extract {p : Poly V K} (hp : (quotientBy (edgeIdeal K G ^ (n+1)) p).IsPrime) :
    ∃ s ∈ p.support, ∃ W, Cover G W ∧ Colon G n s W := by
  let J := edgeIdeal K G ^ (n+1)
  let P := quotientBy J p
  let W := fun x => X x ∈ P
  have cov : Cover G W := by
    intro x y e
    have hxy : X x * X y ∈ edgeIdeal K G := Ideal.subset_span ⟨x,y,e,rfl⟩
    apply hp.mem_or_mem
    apply hp.mem_of_pow_mem (n+1)
    rw [quotientBy,Ideal.mem_colon_singleton]
    -- Membership follows because the power of an edge lies in the ideal power.
    exact J.mul_mem_right _ (Ideal.pow_mem_pow hxy (n+1))
  have good : ∃ s ∈ p.support, ∀ g : Poly V K, g * monomial s (coeff s p) ∈ J → g ∈ P := by
    by_contra h
    push_neg at h
    obtain ⟨g,hg,t⟩ := avoid (J:=J) hp p p.support (by
      intro s hs
      obtain ⟨f,hf,non⟩ := h s hs
      exact ⟨f,non,hf⟩)
    apply hg; rw [quotientBy,Ideal.mem_colon_singleton]
    rw [p.as_sum,Finset.mul_sum]
    exact J.sum_mem t
  obtain ⟨s,hs,kill⟩ := good
  have top : ¬Pack G (n+1) s := by
    intro t
    have q : monomial s (coeff s p) ∈ J := by
      apply inPow.mpr
      intro i hi; simp [support_monomial,mem_support_iff.mp hs] at hi
      subst i;exact t
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (kill 1 (by simpa using q)))
  refine ⟨s,hs,W,cov,colonFromTests cov ?_ top⟩
  intro x
  have ev : (⇑(s + Finsupp.single x 1 : V →₀ ℕ) : Cap V) = inc s x := by
    funext i; simp [inc,Finsupp.single_apply,eq_comm]
  constructor
  · intro h
    apply kill
    change monomial (Finsupp.single x 1) (1:K) * _ ∈ J
    rw [monomial_mul,one_mul,add_comm]
    apply inPow.mpr
    intro i hi; simp [support_monomial,mem_support_iff.mp hs] at hi
    subst i; rw [ev];exact h
  · intro wx
    have t : X x * p ∈ J := Ideal.mem_colon_singleton.mp wx
    rw [mul_comm] at t
    rw [←ev]
    exact inPow.mp t _ (shifted hs (Finsupp.single x 1))

end
end Vnum

/-! ## 10. Equality of the two minima in the packing model -/

namespace Vnum
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {a b c : Cap V} {x y z : V} {n m : ℕ} {U : Finset V}

open MvPolynomial
variable {K : Type} [Field K]

-- Global v-number. Prime annihilators of classes of homogeneous
-- polynomials are automatically associated primes. Existence for edge
-- ideal powers is proved below, so the default branch cannot be used.
def vNumber (J : Ideal (Poly V K)) :=
  if h : ∃ d, witness J d then Nat.find h else 0

theorem atOptimum (K : Type) [Field K] (edge : ∃ u v, G.adj u v) (n : ℕ) :
    witness (edgeIdeal K G ^ (n+1)) (optimum G n) := by
  obtain ⟨U,f,eq⟩ := optimum_spec G n
  obtain ⟨a,c,ha⟩ := upper edge f
  rw [← eq,← ha]
  exact fromColon K c

theorem belowEveryWitness (edge : ∃ u v, G.adj u v) {d : ℕ}
    (w : witness (edgeIdeal K G ^ (n+1)) d) : optimum G n ≤ d := by
  obtain ⟨p,hom,hp⟩ := w
  obtain ⟨s,hs,W,hW,c⟩ := extract hp
  obtain ⟨U,f,lo,_⟩ := lower edge hW c
  have eq : s.degree = d := by
    by_contra h;exact (mem_support_iff.mp hs) (hom.coeff_eq_zero h)
  rw [vecDeg] at eq
  exact le_trans (optimum_le f) (le_trans lo (le_of_eq eq))

theorem equality (K : Type) [Field K] (edge : ∃ u v, G.adj u v) (n : ℕ) :
    vNumber (edgeIdeal K G ^ (n+1)) = optimum G n := by
  have h : ∃ d, witness (edgeIdeal K G ^ (n+1)) d := ⟨_,atOptimum K edge n⟩
  rw [vNumber, dif_pos h]
  exact le_antisymm (Nat.find_min' h (atOptimum K edge n))
    (belowEveryWitness edge (Nat.find_spec h))

end
end Vnum

/-! ## 11. Theorem 1.1 and axiom reports -/

namespace Vnum
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {U B : Finset V} {t : ℕ}

def admissible (G : Graph V) (t : ℕ) (U : Finset V) :=
  Cover G (Nb G U) ∧
  (∀ B ∈ parts G.adj U, Small B ∨ ¬Bip G B) ∧
  (∑ B ∈ parts G.adj U, mu G B) < t

def values (G : Graph V) (t : ℕ) : Set ℕ :=
  {d | ∃ U, admissible G t U ∧
    max (2*t-2 + (parts (Near G) U).card)
      (t-1 + (∑ B ∈ parts G.adj U, mu G B) + (parts G.adj U).card) = d}

theorem admissible_iff : admissible G (t+1) U ↔ Feasible G t U := by
  unfold admissible Feasible price
  refine and_congr_right fun _ => and_congr ?_ (Nat.lt_succ_iff)
  exact forall_congr' fun B => forall_congr' fun hb => (componentCriterion hb).symm

theorem mu_min (hu : admissible G t U) (hb : B ∈ parts G.adj U) :
    IsLeast {r : ℕ | ∃ a : Cap V, (∀ x, 0 < a x ↔ x ∈ B) ∧
      (copies a).card = 2*r+1 ∧ FactorCritical G (copies a)} (mu G B) := by
  have adm := (componentCriterion hb).mpr (hu.2.1 B hb)
  obtain ⟨a,ha⟩ := realizes adm
  refine ⟨⟨a,critical_iff.mp ha⟩,?_⟩
  rintro k ⟨b,hb'⟩
  exact mu_le (critical_iff.mpr hb')

theorem min_attained (G : Graph V) (n : ℕ) : IsLeast (values G (n+1)) (optimum G n) := by
  have val : ∀ d, d ∈ values G (n+1) ↔ ∃ U, Feasible G n U ∧ score G n U = d := by
    intro d
    simp only [values,Set.mem_setOf_eq,admissible_iff,score,price,
      show 2*(n+1)-2=2*n by omega, Nat.add_sub_cancel]
  obtain ⟨U,h,eq⟩ := optimum_spec G n
  refine ⟨(val _).mpr ⟨_,h,eq⟩,?_⟩
  intro d hd
  obtain ⟨S,f,rfl⟩ := (val _).mp hd
  exact optimum_le f

/-- Both the polynomial minimum and the graph minimum exist, and agree. -/
theorem certificate (K : Type) [Field K] (edge : ∃ u v, G.adj u v) (ht : 1 ≤ t) :
    IsLeast {d | witness (edgeIdeal K G ^ t) d} (vNumber (edgeIdeal K G ^ t)) ∧
    IsLeast (values G t) (vNumber (edgeIdeal K G ^ t)) := by
  cases t with
  | zero => omega
  | succ n =>
    rw [equality K edge n]
    exact ⟨⟨atOptimum K edge n,fun _ hd => belowEveryWitness edge hd⟩,min_attained G n⟩

/-- Hu–Vu, Theorem 1.1 (13 December 2026). -/
theorem theorem_1_1 (K : Type) [Field K] (G : Graph V)
    (edge : ∃ u v, G.adj u v) (t : ℕ) (ht : 1 ≤ t) :
    vNumber (edgeIdeal K G ^ t) =
      sInf {d : ℕ | ∃ U, admissible G t U ∧
        max (2*t-2 + (parts (Near G) U).card)
          (t-1 + (∑ B ∈ parts G.adj U, mu G B) + (parts G.adj U).card) = d} := by
  exact (certificate K edge ht).2.csInf_eq.symm

end
end Vnum


/-! ## 12. A check for all powers of a single edge, allowing isolated vertices -/

namespace Vnum
noncomputable section
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V}

theorem oneVertexCover (K : Type) [Field K] (edge : ∃ u v, G.adj u v)
    {x : V} (h : Cover G (fun y => G.adj y x)) (t : ℕ) (ht : 1 ≤ t) :
    vNumber (edgeIdeal K G ^ t) = 2*t-1 := by
  classical
  cases t with
  | zero => omega
  | succ n =>
    rw [equality K edge n]
    apply le_antisymm
    · have sing (R : V → V → Prop) : parts R {x} = {{x}} := by
        have e : block R {x} x = {x} := by
          ext y
          exact ⟨fun k => (mem_filter.mp k).1,fun k => by
            rw [mem_singleton.mp k]; exact selfBlock _ (mem_singleton_self x)⟩
        simp [parts,e]
      have c : Critical G {x} 0 (inc 0 x) := by
        refine ⟨?_,by rw [mass_inc];simp [mass],?_⟩
        · intro y; by_cases hy : y = x <;> simp [inc,hy]
        · intro i hi; rw [mem_singleton.mp hi]; exact ⟨_,rfl,.zero _⟩
      have z : mu G {x} = 0 := Nat.eq_zero_of_le_zero (mu_le c)
      have price0 : price G {x} = 0 := by simp [price,sing,z]
      have f : Feasible G n {x} := by
        refine ⟨?_,?_,by rw [price0];omega⟩
        · simpa only [Cover,Nb,Neighborhood,mem_singleton,exists_eq_right] using h
        · rw [sing];intro B hb;rw [mem_singleton.mp hb]; exact ⟨_,_,c⟩
      apply le_trans (optimum_le f)
      rw [score,price0,sing,sing,card_singleton]; omega
    · obtain ⟨U,f,eq⟩ := optimum_spec G n
      obtain ⟨u,v,uv⟩ := edge
      have hn : U.Nonempty := by
        rcases f.1 uv with ⟨z,_,hz⟩|⟨z,_,hz⟩ <;> exact ⟨z,hz⟩
      have pos : 0 < (parts (Near G) U).card := card_pos.mpr (hn.image _)
      rw [←eq,score];omega

/-- If the sole edge is u-v, its u-endpoint has a covering neighborhood. -/
theorem singleEdge (K : Type) [Field K] (u v : V) (uv : G.adj u v)
    (only : ∀ i j, G.adj i j → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (t : ℕ) (ht : 1 ≤ t) : vNumber (edgeIdeal K G ^ t) = 2*t-1 := by
  apply oneVertexCover K ⟨u,v,uv⟩ (x:=u) _ t ht
  intro i j ij
  rcases only i j ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr (G.symm uv)
  · exact .inl (G.symm uv)

end
end Vnum

#check Vnum.theorem_1_1
#check Vnum.certificate
#print axioms Vnum.singleEdge
#print axioms Vnum.theorem_1_1
#print axioms Vnum.certificate
#print axioms Vnum.mu_min
#print axioms Vnum.matchingCopies
#print axioms Vnum.componentCriterion
#print axioms Vnum.lower
#print axioms Vnum.upper
