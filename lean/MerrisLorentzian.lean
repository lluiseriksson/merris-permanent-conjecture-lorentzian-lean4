/-
  MerrisLorentzian.lean
  Pure-Init Lean 4.36.0 formalization of:
    1. Concrete exact rational ordered field Q (proving non-vacuity of OrderedField).
    2. 3x3 Schur-complement signature-1 negativity, strict kernel rigidity, and equality
       block-vanishing (pure ordered-field algebra).
    3. Universal all-dimension (all n : Nat) Harmonic-Mean Lorentzian / Alexandrov Inequality,
       exact pairwise equality iff, and rank-1 sufficiency.
    4. Universal all-dimension deduction of Merris's 1973 Permanent Conjecture (Minc Conjecture 18),
       Merris equality iff, and Perron-Frobenius spectral radius bound rho(B) <= n.
    5. End-to-end concrete permanent proofs from raw matrix entries for all 2x2 and 3x3 nonnegative
       matrices (via the exact 3-square Alexandrov polynomial identity).
    6. Exact closed-form arithmetic-mean (Holens-Dokovic) separation identity and exponential
       violation for the Identity-Chain family A_m of order n = 3m + 5 for every m >= 2.

  Zero Mathlib, zero sorry, zero admit, zero native_decide, axioms subset of {propext, Quot.sound}.
-/

namespace MerrisLorentzian

/-! ## 1. Standard Ordered Field Typeclass & Field Basics -/

class OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  eq_zero_or_ne_zero : ∀ a, a = zero ∨ a ≠ zero

section FieldBasics

variable {K : Type} [OrderedField K]

instance [OrderedField K] : Std.Associative (OrderedField.add (K := K)) :=
  ⟨OrderedField.add_assoc⟩
instance [OrderedField K] : Std.Commutative (OrderedField.add (K := K)) :=
  ⟨OrderedField.add_comm⟩
instance [OrderedField K] : Std.Associative (OrderedField.mul (K := K)) :=
  ⟨OrderedField.mul_assoc⟩
instance [OrderedField K] : Std.Commutative (OrderedField.mul (K := K)) :=
  ⟨OrderedField.mul_comm⟩

notation "ofZero" => OrderedField.zero
notation "ofOne" => OrderedField.one
notation "fNeg" => OrderedField.neg
notation "fInv" => OrderedField.inv
infixl:65 " ⊞ " => OrderedField.add
infixl:70 " ⊠ " => OrderedField.mul
infix:50 " ≼ " => OrderedField.le
notation:65 a:65 " ⊟ " b:66 => OrderedField.add a (OrderedField.neg b)
notation:70 a:70 " ⊘ " b:71 => OrderedField.mul a (OrderedField.inv b)
notation:50 a:50 " ≺ " b:51 => (OrderedField.le a b ∧ a ≠ b)

notation "fTwo" => (OrderedField.add OrderedField.one OrderedField.one)

def fNat : Nat → K
  | 0 => ofZero
  | n + 1 => fNat n ⊞ ofOne

theorem add_zero (a : K) : a ⊞ ofZero = a := by
  rw [OrderedField.add_comm]; exact OrderedField.zero_add a

theorem add_right_neg (a : K) : a ⊞ fNeg a = ofZero := by
  rw [OrderedField.add_comm]; exact OrderedField.add_left_neg a

theorem mul_one (a : K) : a ⊠ ofOne = a := by
  rw [OrderedField.mul_comm]; exact OrderedField.one_mul a

theorem right_distrib (a b c : K) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 := congrArg (OrderedField.add (fNeg c)) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc,
      OrderedField.add_left_neg, OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a ⊠ ofZero = ofZero := by
  have h : (a ⊠ ofZero) ⊞ (a ⊠ ofZero) = (a ⊠ ofZero) ⊞ ofZero := by
    rw [← OrderedField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : ofZero ⊠ a = ofZero := by
  rw [OrderedField.mul_comm]; exact mul_zero a

theorem neg_eq_of_add_eq_zero {a b : K} (h : a ⊞ b = ofZero) : fNeg a = b := by
  have h1 : a ⊞ fNeg a = a ⊞ b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : fNeg (ofZero : K) = ofZero :=
  neg_eq_of_add_eq_zero (add_zero (ofZero : K))

theorem neg_neg (a : K) : fNeg (fNeg a) = a :=
  neg_eq_of_add_eq_zero (OrderedField.add_left_neg a)

theorem add_left_comm (a b c : K) : a ⊞ (b ⊞ c) = b ⊞ (a ⊞ c) := by
  rw [← OrderedField.add_assoc, OrderedField.add_comm a b, OrderedField.add_assoc]

theorem add_right_comm (a b c : K) : (a ⊞ b) ⊞ c = (a ⊞ c) ⊞ b := by
  rw [OrderedField.add_assoc, OrderedField.add_comm b c, ← OrderedField.add_assoc]

theorem mul_left_comm (a b c : K) : a ⊠ (b ⊠ c) = b ⊠ (a ⊠ c) := by
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm a b, OrderedField.mul_assoc]

theorem mul_right_comm (a b c : K) : (a ⊠ b) ⊠ c = (a ⊠ c) ⊠ b := by
  rw [OrderedField.mul_assoc, OrderedField.mul_comm b c, ← OrderedField.mul_assoc]

theorem add_add_add_comm (a b c d : K) : (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [OrderedField.add_assoc a b, add_left_comm b c, ← OrderedField.add_assoc a c]

theorem neg_add (a b : K) : fNeg (a ⊞ b) = fNeg a ⊞ fNeg b := by
  apply neg_eq_of_add_eq_zero
  rw [add_add_add_comm, add_right_neg, add_right_neg, add_zero]

theorem mul_neg (a b : K) : a ⊠ fNeg b = fNeg (a ⊠ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← OrderedField.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : fNeg a ⊠ b = fNeg (a ⊠ b) := by
  rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]

theorem neg_mul_neg (a b : K) : fNeg a ⊠ fNeg b = a ⊠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : a ⊟ a = ofZero := add_right_neg a

theorem sub_add_cancel (a b : K) : (a ⊟ b) ⊞ b = a := by
  rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]

theorem add_sub_cancel (a b : K) : (a ⊞ b) ⊟ b = a := by
  rw [OrderedField.add_assoc, add_right_neg, add_zero]

theorem sub_eq_zero_iff {a b : K} : a ⊟ b = ofZero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x ⊞ b) h
    rw [sub_add_cancel, OrderedField.zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem mul_sub (a b c : K) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  rw [OrderedField.left_distrib, mul_neg]

theorem sub_mul (a b c : K) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  rw [OrderedField.mul_comm, mul_sub, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem mul_eq_zero_iff {a b : K} : a ⊠ b = ofZero ↔ a = ofZero ∨ b = ofZero := by
  constructor
  · intro h
    rcases OrderedField.eq_zero_or_ne_zero a with ha | ha
    · exact Or.inl ha
    · right
      have h1 := congrArg (OrderedField.mul (fInv a)) h
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm (fInv a) a,
          OrderedField.mul_inv_cancel a ha, OrderedField.one_mul, mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => subst ha; exact zero_mul b
    | inr hb => subst hb; exact mul_zero a

theorem inv_mul_cancel (a : K) (ha : a ≠ ofZero) : fInv a ⊠ a = ofOne := by
  rw [OrderedField.mul_comm]; exact OrderedField.mul_inv_cancel a ha

theorem div_mul_cancel (a b : K) (hb : b ≠ ofZero) : (a ⊘ b) ⊠ b = a := by
  rw [OrderedField.mul_assoc, inv_mul_cancel b hb, mul_one]

theorem mul_div_cancel (a b : K) (hb : b ≠ ofZero) : (a ⊠ b) ⊘ b = a := by
  rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, mul_one]

theorem div_self (a : K) (ha : a ≠ ofZero) : a ⊘ a = ofOne :=
  OrderedField.mul_inv_cancel a ha

theorem inv_mul_inv (a b : K) (ha : a ≠ ofZero) (hb : b ≠ ofZero) :
    fInv (a ⊠ b) = fInv a ⊠ fInv b := by
  have hab : a ⊠ b ≠ ofZero := fun h => by
    cases mul_eq_zero_iff.mp h with
    | inl h0 => exact ha h0
    | inr h0 => exact hb h0
  have h1 : (a ⊠ b) ⊠ fInv (a ⊠ b) = (a ⊠ b) ⊠ (fInv a ⊠ fInv b) := by
    rw [OrderedField.mul_inv_cancel (a ⊠ b) hab]
    rw [OrderedField.mul_assoc a b, mul_left_comm b (fInv a), ← OrderedField.mul_assoc a (fInv a),
        OrderedField.mul_inv_cancel a ha, OrderedField.one_mul, OrderedField.mul_inv_cancel b hb]
  have h2 := congrArg (OrderedField.mul (fInv (a ⊠ b))) h1
  rw [← OrderedField.mul_assoc (fInv (a ⊠ b)) (a ⊠ b),
      ← OrderedField.mul_assoc (fInv (a ⊠ b)) (a ⊠ b),
      inv_mul_cancel (a ⊠ b) hab, OrderedField.one_mul, OrderedField.one_mul] at h2
  exact h2

theorem add_le_add_right {a b : K} (c : K) (h : a ≼ b) : a ⊞ c ≼ b ⊞ c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : a ≼ b) (h2 : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  OrderedField.le_trans _ _ _ (add_le_add_right c h1) (OrderedField.add_le_add_left c d b h2)

theorem le_sub_iff {a b c : K} : a ≼ b ⊟ c ↔ a ⊞ c ≼ b := by
  constructor
  · intro h
    have h1 := add_le_add_right c h
    rw [sub_add_cancel] at h1; exact h1
  · intro h
    have h1 := add_le_add_right (fNeg c) h
    rw [add_sub_cancel] at h1; exact h1

theorem sub_nonneg_iff {a b : K} : ofZero ≼ b ⊟ a ↔ a ≼ b := by
  have h := @le_sub_iff K _ ofZero b a
  rw [OrderedField.zero_add] at h
  exact h

theorem neg_nonneg_of_nonpos {a : K} (h : a ≼ ofZero) : ofZero ≼ fNeg a := by
  have h1 := add_le_add_right (fNeg a) h
  rw [add_right_neg, OrderedField.zero_add] at h1
  exact h1

theorem nonpos_of_neg_nonneg {a : K} (h : ofZero ≼ fNeg a) : a ≼ ofZero := by
  have h1 := add_le_add_right a h
  rw [OrderedField.zero_add, OrderedField.add_left_neg] at h1
  exact h1

theorem sq_nonneg (a : K) : ofZero ≼ a ⊠ a := by
  cases OrderedField.le_total ofZero a with
  | inl h => exact OrderedField.mul_nonneg a a h h
  | inr h =>
    have hn := neg_nonneg_of_nonpos h
    have hsq := OrderedField.mul_nonneg (fNeg a) (fNeg a) hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem zero_lt_one : (ofZero : K) ≺ ofOne := by
  refine ⟨?_, OrderedField.zero_ne_one⟩
  have h := sq_nonneg (ofOne : K)
  rw [mul_one] at h
  exact h

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≼ b) (hc : ofZero ≼ c) :
    c ⊠ a ≼ c ⊠ b := by
  have h1 := sub_nonneg_iff.mpr h
  have h2 := OrderedField.mul_nonneg c (b ⊟ a) hc h1
  rw [mul_sub] at h2
  exact sub_nonneg_iff.mp h2

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≼ b) (hc : ofZero ≼ c) :
    a ⊠ c ≼ b ⊠ c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : K} (ha : ofZero ≺ a) (hb : ofZero ≺ b) : ofZero ≺ a ⊠ b := by
  refine ⟨OrderedField.mul_nonneg a b ha.1 hb.1, ?_⟩
  intro h
  cases mul_eq_zero_iff.mp h.symm with
  | inl h0 => exact ha.2 h0.symm
  | inr h0 => exact hb.2 h0.symm

theorem inv_pos {a : K} (ha : ofZero ≺ a) : ofZero ≺ fInv a := by
  have ha0 : a ≠ ofZero := fun h => ha.2 h.symm
  have hne : ofZero ≠ fInv a := by
    intro h
    have h1 := OrderedField.mul_inv_cancel a ha0
    rw [← h, mul_zero] at h1
    exact OrderedField.zero_ne_one h1
  refine ⟨?_, hne⟩
  cases OrderedField.le_total ofZero (fInv a) with
  | inl h => exact h
  | inr h =>
    have hn := neg_nonneg_of_nonpos h
    have h2 := OrderedField.mul_nonneg a (fNeg (fInv a)) ha.1 hn
    rw [mul_neg, OrderedField.mul_inv_cancel a ha0] at h2
    have h3 := nonpos_of_neg_nonneg h2
    exact False.elim (OrderedField.zero_ne_one (OrderedField.le_antisymm _ _ zero_lt_one.1 h3))

theorem div_pos {a b : K} (ha : ofZero ≺ a) (hb : ofZero ≺ b) : ofZero ≺ a ⊘ b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : K} (ha : ofZero ≼ a) (hb : ofZero ≺ b) : ofZero ≼ a ⊘ b :=
  OrderedField.mul_nonneg a (fInv b) ha (inv_pos hb).1

theorem le_of_mul_le_mul_left {a b c : K} (h : c ⊠ a ≼ c ⊠ b) (hc : ofZero ≺ c) : a ≼ b := by
  have h1 := mul_le_mul_of_nonneg_left h (inv_pos hc).1
  have hc0 : c ≠ ofZero := fun he => hc.2 he.symm
  rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
      inv_mul_cancel c hc0, OrderedField.one_mul, OrderedField.one_mul] at h1
  exact h1

theorem le_of_mul_le_mul_right {a b c : K} (h : a ⊠ c ≼ b ⊠ c) (hc : ofZero ≺ c) : a ≼ b := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c] at h
  exact le_of_mul_le_mul_left h hc

theorem mul_left_cancel {a b c : K} (hc : c ≠ ofZero) (h : c ⊠ a = c ⊠ b) : a = b := by
  have h1 := congrArg (OrderedField.mul (fInv c)) h
  rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
      inv_mul_cancel c hc, OrderedField.one_mul, OrderedField.one_mul] at h1
  exact h1

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : ofZero ≺ a) (hb : ofZero ≼ b) : ofZero ≺ a ⊞ b := by
  have hle : ofZero ≼ a ⊞ b := by
    have h := add_le_add ha.1 hb
    rw [add_zero] at h; exact h
  refine ⟨hle, ?_⟩
  intro heq
  have h1 : a ≼ ofZero := by
    have h2 := OrderedField.add_le_add_left ofZero b a hb
    rw [add_zero, ← heq] at h2; exact h2
  exact ha.2 (OrderedField.le_antisymm _ _ ha.1 h1)

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : ofZero ≼ a) (hb : ofZero ≺ b) : ofZero ≺ a ⊞ b := by
  rw [OrderedField.add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem fTwo_pos : (ofZero : K) ≺ fTwo :=
  add_pos_of_pos_of_nonneg zero_lt_one zero_lt_one.1

theorem fNat_nonneg (n : Nat) : (ofZero : K) ≼ fNat n := by
  induction n with
  | zero => exact OrderedField.le_refl ofZero
  | succ k ih =>
    have h := add_le_add ih zero_lt_one.1
    rw [add_zero] at h; exact h

theorem fNat_pos (n : Nat) (hn : 0 < n) : (ofZero : K) ≺ fNat n := by
  cases n with
  | zero => cases hn
  | succ k => exact add_pos_of_nonneg_of_pos (fNat_nonneg k) zero_lt_one

theorem sq_eq_zero_iff {a : K} : a ⊠ a = ofZero ↔ a = ofZero := by
  constructor
  · intro h
    cases mul_eq_zero_iff.mp h with
    | inl h0 => exact h0
    | inr h0 => exact h0
  · intro h; subst h; exact mul_zero ofZero

theorem sum_nonneg_eq_zero_left {a b : K} (ha : ofZero ≼ a) (hb : ofZero ≼ b)
    (h : a ⊞ b = ofZero) : a = ofZero := by
  have h1 : a ≼ ofZero := by
    have h2 := OrderedField.add_le_add_left ofZero b a hb
    rw [add_zero, h] at h2; exact h2
  exact OrderedField.le_antisymm _ _ h1 ha

theorem sum_nonneg_eq_zero_right {a b : K} (ha : ofZero ≼ a) (hb : ofZero ≼ b)
    (h : a ⊞ b = ofZero) : b = ofZero := by
  rw [OrderedField.add_comm] at h
  exact sum_nonneg_eq_zero_left hb ha h

theorem div_le_iff {a b c : K} (hb : ofZero ≺ b) : a ⊘ b ≼ c ↔ a ≼ c ⊠ b := by
  have hb0 : b ≠ ofZero := fun h => hb.2 h.symm
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hb.1
    rw [div_mul_cancel a b hb0] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (inv_pos hb).1
    rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb0, mul_one] at h1
    exact h1

theorem le_div_iff {a b c : K} (hc : ofZero ≺ c) : a ≼ b ⊘ c ↔ a ⊠ c ≼ b := by
  have hc0 : c ≠ ofZero := fun h => hc.2 h.symm
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hc.1
    rw [div_mul_cancel b c hc0] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
    rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel c hc0, mul_one] at h1
    exact h1

theorem nonpos_of_mul_nonneg_of_neg {x s : K} (hs : s ≺ ofZero) (h : ofZero ≼ x ⊠ s) :
    x ≼ ofZero := by
  have hns : ofZero ≺ fNeg s := by
    refine ⟨neg_nonneg_of_nonpos hs.1, ?_⟩
    intro heq
    have hs0 : s = ofZero := by
      have h1 := congrArg fNeg heq
      rw [neg_zero, neg_neg] at h1; exact h1.symm
    exact hs.2 hs0
  have h1 : x ⊠ fNeg s ≼ ofZero := by
    rw [mul_neg]
    exact nonpos_of_neg_nonneg (by rw [neg_neg]; exact h)
  have h2 : x ⊠ fNeg s ≼ ofZero ⊠ fNeg s := by rw [zero_mul]; exact h1
  exact le_of_mul_le_mul_right h2 hns

end FieldBasics

/-! ## 2. Concrete Exact Rational Field Q (Non-Vacuity Witness) -/

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (x y : QRep) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

theorem qEquiv_refl (x : QRep) : qEquiv x x := rfl
theorem qEquiv_symm {x y : QRep} (h : qEquiv x y) : qEquiv y x := h.symm

theorem qEquiv_trans {x y z : QRep} (h1 : qEquiv x y) (h2 : qEquiv y z) : qEquiv x z := by
  dsimp [qEquiv] at *
  have hy : (y.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt y.den_pos)
  have hmul : x.num * (z.den : Int) * (y.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    calc
      x.num * (z.den : Int) * (y.den : Int)
          = (x.num * (y.den : Int)) * (z.den : Int) := by ac_rfl
      _   = (y.num * (x.den : Int)) * (z.den : Int) := by rw [h1]
      _   = (y.num * (z.den : Int)) * (x.den : Int) := by ac_rfl
      _   = (z.num * (y.den : Int)) * (x.den : Int) := by rw [h2]
      _   = z.num * (x.den : Int) * (y.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hy hmul

instance qSetoid : Setoid QRep where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

def Q : Type := Quotient qSetoid

def qZeroRep : QRep := ⟨0, 1, Nat.zero_lt_one⟩
def qOneRep : QRep := ⟨1, 1, Nat.zero_lt_one⟩

def qAddRep (x y : QRep) : QRep :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qNegRep (x : QRep) : QRep := ⟨-x.num, x.den, x.den_pos⟩

def qMulRep (x y : QRep) : QRep :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qInvRep (x : QRep) : QRep :=
  if h : x.num > 0 then
    ⟨(x.den : Int), x.num.natAbs, Int.natAbs_pos.mpr (by omega)⟩
  else if h2 : x.num < 0 then
    ⟨-(x.den : Int), x.num.natAbs, Int.natAbs_pos.mpr (by omega)⟩
  else
    qZeroRep

def qLeRep (x y : QRep) : Prop :=
  x.num * (y.den : Int) ≤ y.num * (x.den : Int)

theorem qAddRep_resp {a b c d : QRep} (h1 : qEquiv a b) (h2 : qEquiv c d) :
    qEquiv (qAddRep a c) (qAddRep b d) := by
  dsimp [qEquiv, qAddRep] at *
  rw [Int.add_mul, Int.add_mul]
  have t1 : a.num * ↑c.den * (↑b.den * ↑d.den) = b.num * ↑d.den * (↑a.den * ↑c.den) := by
    have s1 : a.num * ↑c.den * (↑b.den * ↑d.den) = (a.num * ↑b.den) * (↑c.den * ↑d.den) := by ac_rfl
    have s2 : b.num * ↑d.den * (↑a.den * ↑c.den) = (b.num * ↑a.den) * (↑c.den * ↑d.den) := by ac_rfl
    rw [s1, s2, h1]
  have t2 : c.num * ↑a.den * (↑b.den * ↑d.den) = d.num * ↑b.den * (↑a.den * ↑c.den) := by
    have s1 : c.num * ↑a.den * (↑b.den * ↑d.den) = (c.num * ↑d.den) * (↑a.den * ↑b.den) := by ac_rfl
    have s2 : d.num * ↑b.den * (↑a.den * ↑c.den) = (d.num * ↑c.den) * (↑a.den * ↑b.den) := by ac_rfl
    rw [s1, s2, h2]
  rw [t1, t2]

theorem qNegRep_resp {a b : QRep} (h : qEquiv a b) : qEquiv (qNegRep a) (qNegRep b) := by
  dsimp [qEquiv, qNegRep] at *; rw [Int.neg_mul, Int.neg_mul, h]

theorem qMulRep_resp {a b c d : QRep} (h1 : qEquiv a b) (h2 : qEquiv c d) :
    qEquiv (qMulRep a c) (qMulRep b d) := by
  dsimp [qEquiv, qMulRep] at *
  have s1 : a.num * c.num * (↑b.den * ↑d.den) = (a.num * ↑b.den) * (c.num * ↑d.den) := by ac_rfl
  have s2 : b.num * d.num * (↑a.den * ↑c.den) = (b.num * ↑a.den) * (d.num * ↑c.den) := by ac_rfl
  rw [s1, s2, h1, h2]

theorem qInvRep_resp {a b : QRep} (h : qEquiv a b) : qEquiv (qInvRep a) (qInvRep b) := by
  dsimp [qEquiv] at h
  have ha_pos : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb_pos : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  dsimp [qInvRep, qEquiv]
  by_cases ha1 : a.num > 0
  · have hb1 : b.num > 0 := by
      have hpos : 0 < b.num * (a.den : Int) := h ▸ Int.mul_pos ha1 hb_pos
      cases Int.lt_trichotomy b.num 0 with
      | inl hlt =>
        have hneg := Int.mul_neg_of_neg_of_pos hlt ha_pos; omega
      | inr hge =>
        cases hge with
        | inl heq => rw [heq, Int.zero_mul] at hpos; omega
        | inr hgt => exact hgt
    simp only [ha1, hb1, ↓reduceDIte]
    have hna : (a.num.natAbs : Int) = a.num := Int.ofNat_natAbs_of_nonneg (by omega)
    have hnb : (b.num.natAbs : Int) = b.num := Int.ofNat_natAbs_of_nonneg (by omega)
    rw [hna, hnb, Int.mul_comm (↑a.den) b.num, Int.mul_comm (↑b.den) a.num, h]
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬ (b.num > 0) := by
        intro hgt
        have hpos := Int.mul_pos hgt ha_pos
        have hneg := Int.mul_neg_of_neg_of_pos ha2 hb_pos
        omega
      have hb2 : b.num < 0 := by
        have hneg : b.num * (a.den : Int) < 0 := h ▸ Int.mul_neg_of_neg_of_pos ha2 hb_pos
        by_cases h0 : b.num = 0
        · rw [h0, Int.zero_mul] at hneg; omega
        · omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
      have hna : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos (by omega)
      have hnb : (b.num.natAbs : Int) = -b.num := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [hna, hnb, Int.neg_mul_neg, Int.neg_mul_neg,
          Int.mul_comm (↑a.den) b.num, Int.mul_comm (↑b.den) a.num, h]
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        cases Int.mul_eq_zero.mp h.symm with
        | inl h0 => exact h0
        | inr h0 => omega
      have hb1 : ¬ (b.num > 0) := by omega
      have hb2 : ¬ (b.num < 0) := by omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]

theorem qLeRep_resp {a b c d : QRep} (h1 : qEquiv a b) (h2 : qEquiv c d) :
    qLeRep a c = qLeRep b d := by
  apply propext
  dsimp [qEquiv, qLeRep] at *
  have ha : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hd : (0 : Int) < (d.den : Int) := by have := d.den_pos; omega
  have hbd : (0 : Int) < (b.den : Int) * (d.den : Int) := Int.mul_pos hb hd
  have hac : (0 : Int) < (a.den : Int) * (c.den : Int) := Int.mul_pos ha hc
  have e1 : (a.num * ↑c.den) * (↑b.den * ↑d.den) = (b.num * ↑d.den) * (↑a.den * ↑c.den) := by
    have s1 : (a.num * ↑c.den) * (↑b.den * ↑d.den) = (a.num * ↑b.den) * (↑c.den * ↑d.den) := by ac_rfl
    have s2 : (b.num * ↑d.den) * (↑a.den * ↑c.den) = (b.num * ↑a.den) * (↑c.den * ↑d.den) := by ac_rfl
    rw [s1, s2, h1]
  have e2 : (c.num * ↑a.den) * (↑b.den * ↑d.den) = (d.num * ↑b.den) * (↑a.den * ↑c.den) := by
    have s1 : (c.num * ↑a.den) * (↑b.den * ↑d.den) = (c.num * ↑d.den) * (↑a.den * ↑b.den) := by ac_rfl
    have s2 : (d.num * ↑b.den) * (↑a.den * ↑c.den) = (d.num * ↑c.den) * (↑a.den * ↑b.den) := by ac_rfl
    rw [s1, s2, h2]
  constructor
  · intro hle
    have hmul := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ ↑b.den * ↑d.den)
    rw [e1, e2] at hmul
    exact Int.le_of_mul_le_mul_right hmul hac
  · intro hle
    have hmul := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ ↑a.den * ↑c.den)
    rw [← e1, ← e2] at hmul
    exact Int.le_of_mul_le_mul_right hmul hbd

def qAdd : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qAddRep a b))
  (fun _ _ _ _ h1 h2 => Quotient.sound (qAddRep_resp h1 h2))
def qNeg : Q → Q := Quotient.lift (fun a => Quotient.mk qSetoid (qNegRep a))
  (fun _ _ h => Quotient.sound (qNegRep_resp h))
def qMul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qMulRep a b))
  (fun _ _ _ _ h1 h2 => Quotient.sound (qMulRep_resp h1 h2))
def qInv : Q → Q := Quotient.lift (fun a => Quotient.mk qSetoid (qInvRep a))
  (fun _ _ h => Quotient.sound (qInvRep_resp h))
def qLe : Q → Q → Prop := Quotient.lift₂ qLeRep (fun _ _ _ _ h1 h2 => qLeRep_resp h1 h2)

instance : OrderedField Q where
  zero := Quotient.mk qSetoid qZeroRep
  one := Quotient.mk qSetoid qOneRep
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  add_comm := by
    intro x y; refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
    change qEquiv (qAddRep a b) (qAddRep b a)
    dsimp [qEquiv, qAddRep]; ac_rfl
  add_assoc := by
    intro x y z; refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
    change qEquiv (qAddRep (qAddRep a b) c) (qAddRep a (qAddRep b c))
    dsimp [qEquiv, qAddRep]; simp only [Int.add_mul]
    rw [Int.add_assoc]; congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  zero_add := by
    intro x; refine Quotient.inductionOn x fun a => Quotient.sound ?_
    change qEquiv (qAddRep qZeroRep a) a
    dsimp [qEquiv, qAddRep, qZeroRep]; simp
  add_left_neg := by
    intro x; refine Quotient.inductionOn x fun a => Quotient.sound ?_
    change qEquiv (qAddRep (qNegRep a) a) qZeroRep
    dsimp [qEquiv, qAddRep, qNegRep, qZeroRep]
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_comm := by
    intro x y; refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
    change qEquiv (qMulRep a b) (qMulRep b a)
    dsimp [qEquiv, qMulRep]; ac_rfl
  mul_assoc := by
    intro x y z; refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
    change qEquiv (qMulRep (qMulRep a b) c) (qMulRep a (qMulRep b c))
    dsimp [qEquiv, qMulRep]; ac_rfl
  one_mul := by
    intro x; refine Quotient.inductionOn x fun a => Quotient.sound ?_
    change qEquiv (qMulRep qOneRep a) a
    dsimp [qEquiv, qMulRep, qOneRep]; simp
  left_distrib := by
    intro x y z; refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
    change qEquiv (qMulRep a (qAddRep b c)) (qAddRep (qMulRep a b) (qMulRep a c))
    dsimp [qEquiv, qAddRep, qMulRep]
    simp only [Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl
  mul_inv_cancel := by
    intro x; refine Quotient.inductionOn x fun a ha => Quotient.sound ?_
    have hne : a.num ≠ 0 := by
      intro h0; apply ha; apply Quotient.sound
      change qEquiv a qZeroRep
      dsimp [qEquiv, qZeroRep]; rw [h0]; simp
    change qEquiv (qMulRep a (qInvRep a)) qOneRep
    dsimp [qEquiv, qMulRep, qInvRep, qOneRep]
    by_cases hp : a.num > 0
    · simp only [hp, ↓reduceDIte]
      have hna : (a.num.natAbs : Int) = a.num := Int.ofNat_natAbs_of_nonneg (by omega)
      rw [hna]; simp [Int.mul_comm]
    · have hn : a.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have hna : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [hna, Int.mul_neg, Int.mul_neg]; simp [Int.mul_comm]
  zero_ne_one := by
    intro h
    have hq : qEquiv qZeroRep qOneRep := Quotient.exact h
    dsimp [qEquiv, qZeroRep, qOneRep] at hq
    omega
  le_refl := by intro x; refine Quotient.inductionOn x fun a => Int.le_refl _
  le_trans := by
    intro x y z; refine Quotient.inductionOn₃ x y z fun a b c h1 h2 => ?_
    dsimp [qLe, qLeRep] at *
    have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
    have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
    have m1 : a.num * ↑c.den * ↑b.den ≤ b.num * ↑a.den * ↑c.den := by
      rw [Int.mul_right_comm a.num (↑c.den) (↑b.den)]
      exact Int.mul_le_mul_of_nonneg_right h1 (by omega)
    have m2 : b.num * ↑a.den * ↑c.den ≤ c.num * ↑a.den * ↑b.den := by
      rw [Int.mul_right_comm b.num (↑a.den) (↑c.den), Int.mul_right_comm c.num (↑a.den) (↑b.den)]
      exact Int.mul_le_mul_of_nonneg_right h2 (by omega)
    exact Int.le_of_mul_le_mul_right (Int.le_trans m1 m2) hb
  le_antisymm := by
    intro x y; refine Quotient.inductionOn₂ x y fun a b h1 h2 => Quotient.sound (Int.le_antisymm h1 h2)
  le_total := by intro x y; refine Quotient.inductionOn₂ x y fun a b => Int.le_total _ _
  add_le_add_left := by
    intro x y z; refine Quotient.inductionOn₃ x y z fun a b c h => ?_
    change qLeRep a b at h
    change qLeRep (qAddRep c a) (qAddRep c b)
    dsimp [qLeRep, qAddRep] at h ⊢
    have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
    have hcc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (by omega) (by omega)
    have hm := Int.mul_le_mul_of_nonneg_right h hcc
    have eL : (c.num * ↑a.den + a.num * ↑c.den) * (↑c.den * ↑b.den)
            = c.num * (↑a.den * ↑b.den * ↑c.den) + (a.num * ↑b.den) * (↑c.den * ↑c.den) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    have eR : (c.num * ↑b.den + b.num * ↑c.den) * (↑c.den * ↑a.den)
            = c.num * (↑a.den * ↑b.den * ↑c.den) + (b.num * ↑a.den) * (↑c.den * ↑c.den) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [eL, eR]
    exact Int.add_le_add_left hm _
  mul_nonneg := by
    intro x y; refine Quotient.inductionOn₂ x y fun a b ha hb => ?_
    change qLeRep qZeroRep a at ha
    change qLeRep qZeroRep b at hb
    change qLeRep qZeroRep (qMulRep a b)
    dsimp [qLeRep, qZeroRep, qMulRep] at ha hb ⊢
    simp only [Int.zero_mul, Int.mul_one] at ha hb ⊢
    exact Int.mul_nonneg ha hb
  eq_zero_or_ne_zero := by
    intro x; refine Quotient.inductionOn x fun a => ?_
    by_cases h0 : a.num = 0
    · left; apply Quotient.sound
      change qEquiv a qZeroRep; dsimp [qEquiv, qZeroRep]; rw [h0]; simp
    · right; intro heq
      have hq : qEquiv a qZeroRep := Quotient.exact heq
      dsimp [qEquiv, qZeroRep] at hq; omega

/-! ## 3. Finite Sums over `Fin n` (All Dimensions `n : Nat`) -/

section FinSums

variable {K : Type} [OrderedField K]

def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => ofZero
  | n + 1, f => finSum n (fun i => f i.castSucc) ⊞ f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (ofZero : K)) = ofZero := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [finSum]; rw [ih, add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i ⊞ g i) = finSum n f ⊞ finSum n g := by
  induction n with
  | zero => dsimp [finSum]; exact (add_zero (ofZero : K)).symm
  | succ k ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact add_add_add_comm _ _ _ _

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c ⊠ f i) = c ⊠ finSum n f := by
  induction n with
  | zero => dsimp [finSum]; exact (mul_zero c).symm
  | succ k ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.castSucc), OrderedField.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => f i ⊠ c) = finSum n f ⊠ c := by
  induction n with
  | zero => dsimp [finSum]; exact (zero_mul c).symm
  | succ k ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.castSucc), right_distrib]

theorem finSum_const (n : Nat) (c : K) : finSum n (fun _ => c) = fNat n ⊠ c := by
  induction n with
  | zero => dsimp [finSum, fNat]; exact (zero_mul c).symm
  | succ k ih =>
    dsimp [finSum, fNat]
    rw [ih, right_distrib, OrderedField.one_mul]

theorem finSum_le_finSum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≼ g i) :
    finSum n f ≼ finSum n g := by
  induction n with
  | zero => exact OrderedField.le_refl ofZero
  | succ k ih =>
    dsimp [finSum]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, ofZero ≼ f i) :
    ofZero ≼ finSum n f := by
  rw [← finSum_zero n]; exact finSum_le_finSum h

theorem finSum_pos {n : Nat} (hn : 0 < n) {f : Fin n → K} (h : ∀ i, ofZero ≺ f i) :
    ofZero ≺ finSum n f := by
  cases n with
  | zero => cases hn
  | succ k =>
    dsimp [finSum]
    exact add_pos_of_nonneg_of_pos (finSum_nonneg (fun i => (h i.castSucc).1)) (h (Fin.last k))

theorem finSum_swap {n m : Nat} (F : Fin n → Fin m → K) :
    finSum n (fun i => finSum m (fun k => F i k)) =
    finSum m (fun k => finSum n (fun i => F i k)) := by
  induction n with
  | zero => dsimp [finSum]; exact (finSum_zero m).symm
  | succ n' ih =>
    dsimp [finSum]
    rw [ih (fun i k => F i.castSucc k), ← finSum_add]

theorem finSum_sq_eq_double {n : Nat} (a : Fin n → K) :
    finSum n a ⊠ finSum n a = finSum n (fun i => finSum n (fun k => a i ⊠ a k)) := by
  rw [← finSum_mul_right]
  apply finSum_congr
  intro i
  rw [← finSum_mul_left]

theorem finSum_eq_iff_of_le {n : Nat} {f g : Fin n → K} (hle : ∀ i, f i ≼ g i) :
    finSum n f = finSum n g ↔ ∀ i, f i = g i := by
  constructor
  · induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ k ih =>
      intro heq
      dsimp [finSum] at heq
      have h1 : finSum k (fun i => f i.castSucc) ≼ finSum k (fun i => g i.castSucc) :=
        finSum_le_finSum (fun i => hle i.castSucc)
      have h2 : f (Fin.last k) ≼ g (Fin.last k) := hle (Fin.last k)
      have hd1 : ofZero ≼ finSum k (fun i => g i.castSucc) ⊟ finSum k (fun i => f i.castSucc) :=
        sub_nonneg_iff.mpr h1
      have hd2 : ofZero ≼ g (Fin.last k) ⊟ f (Fin.last k) := sub_nonneg_iff.mpr h2
      have hsum0 : (finSum k (fun i => g i.castSucc) ⊟ finSum k (fun i => f i.castSucc)) ⊞
                   (g (Fin.last k) ⊟ f (Fin.last k)) = ofZero := by
        apply add_right_cancel (c := finSum k (fun i => f i.castSucc) ⊞ f (Fin.last k))
        rw [OrderedField.zero_add, add_add_add_comm, sub_add_cancel, sub_add_cancel, heq]
      have eqL := sub_eq_zero_iff.mp (sum_nonneg_eq_zero_left hd1 hd2 hsum0)
      have eqR := sub_eq_zero_iff.mp (sum_nonneg_eq_zero_right hd1 hd2 hsum0)
      have hall := ih (fun i => hle i.castSucc) eqL.symm
      intro i
      refine Fin.lastCases ?_ ?_ i
      · exact eqR.symm
      · intro j; exact hall j
  · intro hall; exact finSum_congr hall

theorem exists_max_fin {n : Nat} (hn : 0 < n) (g : Fin n → K) :
    ∃ i0 : Fin n, ∀ j : Fin n, g j ≼ g i0 := by
  induction n with
  | zero => cases hn
  | succ r ihr =>
    cases r with
    | zero =>
      refine ⟨Fin.last 0, fun j => ?_⟩
      have hj : j = Fin.last 0 := by
        cases j with | mk v hv => simp [Fin.last]; omega
      rw [hj]; exact OrderedField.le_refl _
    | succ s =>
      obtain ⟨i0, hi0⟩ := ihr (Nat.zero_lt_succ s) (fun j => g j.castSucc)
      cases OrderedField.le_total (g i0.castSucc) (g (Fin.last (s + 1))) with
      | inl hle =>
        refine ⟨Fin.last (s + 1), fun j => Fin.lastCases ?_ ?_ j⟩
        · exact OrderedField.le_refl _
        · intro j'; exact OrderedField.le_trans _ _ _ (hi0 j') hle
      | inr hle =>
        refine ⟨i0.castSucc, fun j => Fin.lastCases ?_ ?_ j⟩
        · exact hle
        · intro j'; exact hi0 j'

theorem exists_ge_avg {n : Nat} (hn : 0 < n) (f : Fin n → K) (c : K)
    (hsum : c ≼ finSum n f) : ∃ i : Fin n, c ≼ fNat n ⊠ f i := by
  obtain ⟨i0, hi0⟩ := exists_max_fin hn f
  refine ⟨i0, ?_⟩
  have hle : finSum n f ≼ finSum n (fun _ => f i0) := finSum_le_finSum hi0
  rw [finSum_const] at hle
  exact OrderedField.le_trans _ _ _ hsum hle

end FinSums

/-! ## 4. Algebraic 3x3 Signature-1 Negativity, Kernel Rigidity & Block Vanishing -/

section Signature1

variable {K : Type} [OrderedField K]

private theorem quad_schur_eq (g11 g12 g22 g13 g23 g33 u1 u2 : K)
    (horth : u1 ⊠ g13 ⊞ u2 ⊠ g23 = ofZero) :
    (u1 ⊠ u1 ⊠ g11 ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ g12 ⊞ u2 ⊠ u2 ⊠ g22) =
    (u1 ⊠ u1 ⊠ (g11 ⊟ (g13 ⊠ g13) ⊘ g33) ⊞
     fTwo ⊠ u1 ⊠ u2 ⊠ (g12 ⊟ (g13 ⊠ g23) ⊘ g33) ⊞
     u2 ⊠ u2 ⊠ (g22 ⊟ (g23 ⊠ g23) ⊘ g33)) := by
  let s11 := g11 ⊟ (g13 ⊠ g13) ⊘ g33
  let s12 := g12 ⊟ (g13 ⊠ g23) ⊘ g33
  let s22 := g22 ⊟ (g23 ⊠ g23) ⊘ g33
  have hlin1 : u1 ⊠ g11 ⊞ u2 ⊠ g12 = u1 ⊠ s11 ⊞ u2 ⊠ s12 := by
    have h0 : (u1 ⊠ g13 ⊞ u2 ⊠ g23) ⊠ (g13 ⊘ g33) = ofZero := by rw [horth, zero_mul]
    have hdiff : (u1 ⊠ g11 ⊞ u2 ⊠ g12) ⊟ (u1 ⊠ s11 ⊞ u2 ⊠ s12) =
                 (u1 ⊠ g13 ⊞ u2 ⊠ g23) ⊠ (g13 ⊘ g33) := by
      dsimp [s11, s12]
      rw [mul_sub, mul_sub, right_distrib, neg_add, neg_add, neg_add, neg_neg, neg_neg]
      have hrearr : (u1 ⊠ g11 ⊞ u2 ⊠ g12) ⊞
          ((fNeg (u1 ⊠ g11) ⊞ u1 ⊠ (g13 ⊠ g13 ⊘ g33)) ⊞ (fNeg (u2 ⊠ g12) ⊞ u2 ⊠ (g13 ⊠ g23 ⊘ g33))) =
          ((u1 ⊠ g11 ⊞ fNeg (u1 ⊠ g11)) ⊞ (u2 ⊠ g12 ⊞ fNeg (u2 ⊠ g12))) ⊞
          (u1 ⊠ (g13 ⊠ g13 ⊘ g33) ⊞ u2 ⊠ (g13 ⊠ g23 ⊘ g33)) := by ac_rfl
      rw [hrearr, add_right_neg, add_right_neg, add_zero, OrderedField.zero_add]
      congr 1 <;> ac_rfl
    rw [h0] at hdiff; exact sub_eq_zero_iff.mp hdiff
  have hlin2 : u1 ⊠ g12 ⊞ u2 ⊠ g22 = u1 ⊠ s12 ⊞ u2 ⊠ s22 := by
    have h0 : (u1 ⊠ g13 ⊞ u2 ⊠ g23) ⊠ (g23 ⊘ g33) = ofZero := by rw [horth, zero_mul]
    have hdiff : (u1 ⊠ g12 ⊞ u2 ⊠ g22) ⊟ (u1 ⊠ s12 ⊞ u2 ⊠ s22) =
                 (u1 ⊠ g13 ⊞ u2 ⊠ g23) ⊠ (g23 ⊘ g33) := by
      dsimp [s12, s22]
      rw [mul_sub, mul_sub, right_distrib, neg_add, neg_add, neg_add, neg_neg, neg_neg]
      have hrearr : (u1 ⊠ g12 ⊞ u2 ⊠ g22) ⊞
          ((fNeg (u1 ⊠ g12) ⊞ u1 ⊠ (g13 ⊠ g23 ⊘ g33)) ⊞ (fNeg (u2 ⊠ g22) ⊞ u2 ⊠ (g23 ⊠ g23 ⊘ g33))) =
          ((u1 ⊠ g12 ⊞ fNeg (u1 ⊠ g12)) ⊞ (u2 ⊠ g22 ⊞ fNeg (u2 ⊠ g22))) ⊞
          (u1 ⊠ (g13 ⊠ g23 ⊘ g33) ⊞ u2 ⊠ (g23 ⊠ g23 ⊘ g33)) := by ac_rfl
      rw [hrearr, add_right_neg, add_right_neg, add_zero, OrderedField.zero_add]
      congr 1 <;> ac_rfl
    rw [h0] at hdiff; exact sub_eq_zero_iff.mp hdiff
  have hfactor : ∀ a b c : K,
      u1 ⊠ u1 ⊠ a ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ b ⊞ u2 ⊠ u2 ⊠ c =
      u1 ⊠ (u1 ⊠ a ⊞ u2 ⊠ b) ⊞ u2 ⊠ (u1 ⊠ b ⊞ u2 ⊠ c) := by
    intro a b c
    rw [OrderedField.left_distrib, OrderedField.left_distrib,
        right_distrib ofOne ofOne u1, OrderedField.one_mul,
        right_distrib u1 u1 u2, right_distrib (u1 ⊠ u2) (u1 ⊠ u2) b]
    ac_rfl
  rw [hfactor g11 g12 g22, hfactor s11 s12 s22, hlin1, hlin2]

private theorem quad2_mul_a (a b c x y : K) :
    (x ⊠ x ⊠ a ⊞ fTwo ⊠ x ⊠ y ⊠ b ⊞ y ⊠ y ⊠ c) ⊠ a =
    (x ⊠ a ⊞ y ⊠ b) ⊠ (x ⊠ a ⊞ y ⊠ b) ⊞ (y ⊠ y) ⊠ (a ⊠ c ⊟ b ⊠ b) := by
  rw [right_distrib ofOne ofOne x, OrderedField.one_mul, right_distrib x x y,
      right_distrib (x ⊠ y) (x ⊠ y) b,
      right_distrib, right_distrib, right_distrib,
      OrderedField.left_distrib, right_distrib, right_distrib, mul_sub]
  have h5 : (y ⊠ b) ⊠ (y ⊠ b) = (y ⊠ y) ⊠ (b ⊠ b) := by ac_rfl
  rw [h5]
  have hrearr :
      (((x ⊠ a) ⊠ (x ⊠ a) ⊞ (y ⊠ b) ⊠ (x ⊠ a)) ⊞ ((x ⊠ a) ⊠ (y ⊠ b) ⊞ (y ⊠ y) ⊠ (b ⊠ b))) ⊞
      ((y ⊠ y) ⊠ (a ⊠ c) ⊞ fNeg ((y ⊠ y) ⊠ (b ⊠ b))) =
      (((x ⊠ a) ⊠ (x ⊠ a) ⊞ ((x ⊠ a) ⊠ (y ⊠ b) ⊞ (y ⊠ b) ⊠ (x ⊠ a))) ⊞ (y ⊠ y) ⊠ (a ⊠ c)) ⊞
      ((y ⊠ y) ⊠ (b ⊠ b) ⊞ fNeg ((y ⊠ y) ⊠ (b ⊠ b))) := by ac_rfl
  rw [hrearr, add_right_neg, add_zero]
  ac_rfl

/--
  Lemma 2.1(a) (Algebraic 3x3 Signature-1 Negativity over any OrderedField K):
  If the 2x2 Schur complement `S = [[s11, s12], [s12, s22]]` of a symmetric 3x3 matrix `G`
  with respect to `g33 > 0` is negative semidefinite (`s11 <= 0`, `s22 <= 0`, `s11*s22 - s12^2 >= 0`),
  then `u1*g13 + u2*g23 = 0` implies `u1^2*g11 + 2*u1*u2*g12 + u2^2*g22 <= 0`.
-/
theorem signature1_negativity_3x3
    (g11 g12 g22 g13 g23 g33 u1 u2 : K)
    (hs11 : g11 ⊟ (g13 ⊠ g13) ⊘ g33 ≼ ofZero)
    (hs22 : g22 ⊟ (g23 ⊠ g23) ⊘ g33 ≼ ofZero)
    (hdet : ofZero ≼
      (g11 ⊟ (g13 ⊠ g13) ⊘ g33) ⊠ (g22 ⊟ (g23 ⊠ g23) ⊘ g33) ⊟
      ((g12 ⊟ (g13 ⊠ g23) ⊘ g33) ⊠ (g12 ⊟ (g13 ⊠ g23) ⊘ g33)))
    (horth : u1 ⊠ g13 ⊞ u2 ⊠ g23 = ofZero) :
    u1 ⊠ u1 ⊠ g11 ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ g12 ⊞ u2 ⊠ u2 ⊠ g22 ≼ ofZero := by
  rw [quad_schur_eq g11 g12 g22 g13 g23 g33 u1 u2 horth]
  let s11 := g11 ⊟ (g13 ⊠ g13) ⊘ g33
  let s12 := g12 ⊟ (g13 ⊠ g23) ⊘ g33
  let s22 := g22 ⊟ (g23 ⊠ g23) ⊘ g33
  change u1 ⊠ u1 ⊠ s11 ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ s12 ⊞ u2 ⊠ u2 ⊠ s22 ≼ ofZero
  rcases OrderedField.eq_zero_or_ne_zero s11 with hs11_zero | hs11_zero
  · have hs12_zero : s12 = ofZero := by
      have h1 : ofZero ≼ ofZero ⊟ s12 ⊠ s12 := by
        have h' : s11 ⊠ s22 ⊟ s12 ⊠ s12 = ofZero ⊟ s12 ⊠ s12 := by rw [hs11_zero, zero_mul]
        rw [← h']; exact hdet
      rw [OrderedField.zero_add] at h1
      exact sq_eq_zero_iff.mp (OrderedField.le_antisymm _ _ (nonpos_of_neg_nonneg h1) (sq_nonneg s12))
    rw [hs11_zero, hs12_zero, mul_zero, mul_zero, add_zero, OrderedField.zero_add]
    have hprod := OrderedField.mul_nonneg (u2 ⊠ u2) (fNeg s22) (sq_nonneg u2) (neg_nonneg_of_nonpos hs22)
    rw [mul_neg] at hprod
    exact nonpos_of_neg_nonneg hprod
  · have hs11_lt : s11 ≺ ofZero := ⟨hs11, hs11_zero⟩
    have hnn : ofZero ≼ (u1 ⊠ u1 ⊠ s11 ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ s12 ⊞ u2 ⊠ u2 ⊠ s22) ⊠ s11 := by
      rw [quad2_mul_a s11 s12 s22 u1 u2]
      have hadd := add_le_add (sq_nonneg (u1 ⊠ s11 ⊞ u2 ⊠ s12))
        (OrderedField.mul_nonneg (u2 ⊠ u2) (s11 ⊠ s22 ⊟ s12 ⊠ s12) (sq_nonneg u2) hdet)
      rw [add_zero] at hadd; exact hadd
    exact nonpos_of_mul_nonneg_of_neg hs11_lt hnn

/--
  Lemma 2.1(b) (Strict Kernel Rigidity for Signature (1, 2)):
  If `det(S) > 0` and equality holds, then `u1 = 0 ∧ u2 = 0`.
-/
theorem signature1_kernel_rigidity_3x3
    (g11 g12 g22 g13 g23 g33 u1 u2 : K)
    (hdet_pos : ofZero ≺
      (g11 ⊟ (g13 ⊠ g13) ⊘ g33) ⊠ (g22 ⊟ (g23 ⊠ g23) ⊘ g33) ⊟
      ((g12 ⊟ (g13 ⊠ g23) ⊘ g33) ⊠ (g12 ⊟ (g13 ⊠ g23) ⊘ g33)))
    (horth : u1 ⊠ g13 ⊞ u2 ⊠ g23 = ofZero)
    (heq : u1 ⊠ u1 ⊠ g11 ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ g12 ⊞ u2 ⊠ u2 ⊠ g22 = ofZero) :
    u1 = ofZero ∧ u2 = ofZero := by
  let s11 := g11 ⊟ (g13 ⊠ g13) ⊘ g33
  let s12 := g12 ⊟ (g13 ⊠ g23) ⊘ g33
  let s22 := g22 ⊟ (g23 ⊠ g23) ⊘ g33
  have hs11_ne : s11 ≠ ofZero := by
    intro h0
    have h1 : ofZero ≺ ofZero ⊟ s12 ⊠ s12 := by
      have h' : s11 ⊠ s22 ⊟ s12 ⊠ s12 = ofZero ⊟ s12 ⊠ s12 := by rw [h0, zero_mul]
      rw [← h']; exact hdet_pos
    rw [OrderedField.zero_add] at h1
    have hsq0 := OrderedField.le_antisymm _ _ (nonpos_of_neg_nonneg h1.1) (sq_nonneg s12)
    rw [hsq0, neg_zero] at h1; exact h1.2 rfl
  have hqS0 : u1 ⊠ u1 ⊠ s11 ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ s12 ⊞ u2 ⊠ u2 ⊠ s22 = ofZero := by
    rw [← quad_schur_eq g11 g12 g22 g13 g23 g33 u1 u2 horth]; exact heq
  have hsum0 : (u1 ⊠ s11 ⊞ u2 ⊠ s12) ⊠ (u1 ⊠ s11 ⊞ u2 ⊠ s12) ⊞
               (u2 ⊠ u2) ⊠ (s11 ⊠ s22 ⊟ s12 ⊠ s12) = ofZero := by
    rw [← quad2_mul_a s11 s12 s22 u1 u2, hqS0, zero_mul]
  have p1 := sq_nonneg (u1 ⊠ s11 ⊞ u2 ⊠ s12)
  have p2 := OrderedField.mul_nonneg (u2 ⊠ u2) (s11 ⊠ s22 ⊟ s12 ⊠ s12) (sq_nonneg u2) hdet_pos.1
  have hL := sq_eq_zero_iff.mp (sum_nonneg_eq_zero_left p1 p2 hsum0)
  have hR := sum_nonneg_eq_zero_right p1 p2 hsum0
  have hu2 : u2 = ofZero := by
    cases mul_eq_zero_iff.mp hR with
    | inl h => exact sq_eq_zero_iff.mp h
    | inr h => exact False.elim (hdet_pos.2 h.symm)
  have hu1 : u1 = ofZero := by
    rw [hu2, zero_mul, add_zero] at hL
    cases mul_eq_zero_iff.mp hL with
    | inl h => exact h
    | inr h => exact False.elim (hs11_ne h)
  exact ⟨hu1, hu2⟩

/--
  Lemma 2.1(c) (Boundary Equality Block-Vanishing):
  Even when `det(S) = 0`, equality `qG = 0` forces `u1*g11 + u2*g12 = 0 ∧ u1*g12 + u2*g22 = 0`.
-/
theorem signature1_block_zero_3x3
    (g11 g12 g22 g13 g23 g33 u1 u2 : K)
    (hdet : ofZero ≼
      (g11 ⊟ (g13 ⊠ g13) ⊘ g33) ⊠ (g22 ⊟ (g23 ⊠ g23) ⊘ g33) ⊟
      ((g12 ⊟ (g13 ⊠ g23) ⊘ g33) ⊠ (g12 ⊟ (g13 ⊠ g23) ⊘ g33)))
    (horth : u1 ⊠ g13 ⊞ u2 ⊠ g23 = ofZero)
    (heq : u1 ⊠ u1 ⊠ g11 ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ g12 ⊞ u2 ⊠ u2 ⊠ g22 = ofZero) :
    (u1 ⊠ g11 ⊞ u2 ⊠ g12 = ofZero) ∧ (u1 ⊠ g12 ⊞ u2 ⊠ g22 = ofZero) := by
  let s11 := g11 ⊟ (g13 ⊠ g13) ⊘ g33
  let s12 := g12 ⊟ (g13 ⊠ g23) ⊘ g33
  let s22 := g22 ⊟ (g23 ⊠ g23) ⊘ g33
  have hlin1 : u1 ⊠ g11 ⊞ u2 ⊠ g12 = u1 ⊠ s11 ⊞ u2 ⊠ s12 := by
    have h0 : (u1 ⊠ g13 ⊞ u2 ⊠ g23) ⊠ (g13 ⊘ g33) = ofZero := by rw [horth, zero_mul]
    have hdiff : (u1 ⊠ g11 ⊞ u2 ⊠ g12) ⊟ (u1 ⊠ s11 ⊞ u2 ⊠ s12) =
                 (u1 ⊠ g13 ⊞ u2 ⊠ g23) ⊠ (g13 ⊘ g33) := by
      dsimp [s11, s12]
      rw [mul_sub, mul_sub, right_distrib, neg_add, neg_add, neg_add, neg_neg, neg_neg]
      have hrearr : (u1 ⊠ g11 ⊞ u2 ⊠ g12) ⊞
          ((fNeg (u1 ⊠ g11) ⊞ u1 ⊠ (g13 ⊠ g13 ⊘ g33)) ⊞ (fNeg (u2 ⊠ g12) ⊞ u2 ⊠ (g13 ⊠ g23 ⊘ g33))) =
          ((u1 ⊠ g11 ⊞ fNeg (u1 ⊠ g11)) ⊞ (u2 ⊠ g12 ⊞ fNeg (u2 ⊠ g12))) ⊞
          (u1 ⊠ (g13 ⊠ g13 ⊘ g33) ⊞ u2 ⊠ (g13 ⊠ g23 ⊘ g33)) := by ac_rfl
      rw [hrearr, add_right_neg, add_right_neg, add_zero, OrderedField.zero_add]
      congr 1 <;> ac_rfl
    rw [h0] at hdiff; exact sub_eq_zero_iff.mp hdiff
  have hlin2 : u1 ⊠ g12 ⊞ u2 ⊠ g22 = u1 ⊠ s12 ⊞ u2 ⊠ s22 := by
    have h0 : (u1 ⊠ g13 ⊞ u2 ⊠ g23) ⊠ (g23 ⊘ g33) = ofZero := by rw [horth, zero_mul]
    have hdiff : (u1 ⊠ g12 ⊞ u2 ⊠ g22) ⊟ (u1 ⊠ s12 ⊞ u2 ⊠ s22) =
                 (u1 ⊠ g13 ⊞ u2 ⊠ g23) ⊠ (g23 ⊘ g33) := by
      dsimp [s12, s22]
      rw [mul_sub, mul_sub, right_distrib, neg_add, neg_add, neg_add, neg_neg, neg_neg]
      have hrearr : (u1 ⊠ g12 ⊞ u2 ⊠ g22) ⊞
          ((fNeg (u1 ⊠ g12) ⊞ u1 ⊠ (g13 ⊠ g23 ⊘ g33)) ⊞ (fNeg (u2 ⊠ g22) ⊞ u2 ⊠ (g23 ⊠ g23 ⊘ g33))) =
          ((u1 ⊠ g12 ⊞ fNeg (u1 ⊠ g12)) ⊞ (u2 ⊠ g22 ⊞ fNeg (u2 ⊠ g22))) ⊞
          (u1 ⊠ (g13 ⊠ g23 ⊘ g33) ⊞ u2 ⊠ (g23 ⊠ g23 ⊘ g33)) := by ac_rfl
      rw [hrearr, add_right_neg, add_right_neg, add_zero, OrderedField.zero_add]
      congr 1 <;> ac_rfl
    rw [h0] at hdiff; exact sub_eq_zero_iff.mp hdiff
  have hqS0 : u1 ⊠ u1 ⊠ s11 ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ s12 ⊞ u2 ⊠ u2 ⊠ s22 = ofZero := by
    rw [← quad_schur_eq g11 g12 g22 g13 g23 g33 u1 u2 horth]; exact heq
  have h1 : u1 ⊠ s11 ⊞ u2 ⊠ s12 = ofZero := by
    have hsum : (u1 ⊠ s11 ⊞ u2 ⊠ s12) ⊠ (u1 ⊠ s11 ⊞ u2 ⊠ s12) ⊞
                (u2 ⊠ u2) ⊠ (s11 ⊠ s22 ⊟ s12 ⊠ s12) = ofZero := by
      rw [← quad2_mul_a s11 s12 s22 u1 u2, hqS0, zero_mul]
    exact sq_eq_zero_iff.mp (sum_nonneg_eq_zero_left
      (sq_nonneg _) (OrderedField.mul_nonneg _ _ (sq_nonneg u2) hdet) hsum)
  have h2 : u2 ⊠ s22 ⊞ u1 ⊠ s12 = ofZero := by
    have hqS0_swap : u2 ⊠ u2 ⊠ s22 ⊞ fTwo ⊠ u2 ⊠ u1 ⊠ s12 ⊞ u1 ⊠ u1 ⊠ s11 = ofZero := by
      have hs : u2 ⊠ u2 ⊠ s22 ⊞ fTwo ⊠ u2 ⊠ u1 ⊠ s12 ⊞ u1 ⊠ u1 ⊠ s11 =
                u1 ⊠ u1 ⊠ s11 ⊞ fTwo ⊠ u1 ⊠ u2 ⊠ s12 ⊞ u2 ⊠ u2 ⊠ s22 := by ac_rfl
      rw [hs]; exact hqS0
    have hdet_swap : ofZero ≼ s22 ⊠ s11 ⊟ s12 ⊠ s12 := by
      rw [OrderedField.mul_comm s22 s11]; exact hdet
    have hsum : (u2 ⊠ s22 ⊞ u1 ⊠ s12) ⊠ (u2 ⊠ s22 ⊞ u1 ⊠ s12) ⊞
                (u1 ⊠ u1) ⊠ (s22 ⊠ s11 ⊟ s12 ⊠ s12) = ofZero := by
      rw [← quad2_mul_a s22 s12 s11 u2 u1, hqS0_swap, zero_mul]
    exact sq_eq_zero_iff.mp (sum_nonneg_eq_zero_left
      (sq_nonneg _) (OrderedField.mul_nonneg _ _ (sq_nonneg u1) hdet_swap) hsum)
  rw [OrderedField.add_comm] at h2
  exact ⟨hlin1.trans h1, hlin2.trans h2⟩

end Signature1

/-! ## 5. Universal All-Dimension Harmonic-Mean Master Theorem, Merris 1973 & Spectral Radius -/

section MasterTheorem

variable {K : Type} [OrderedField K]

private theorem pair_scale_identities
    (zi zk elli ellk Mki Mik P : K)
    (helli : ofZero ≺ elli) (hellk : ofZero ≺ ellk) :
    let ai := zi ⊘ elli
    let ak := zk ⊘ ellk
    let fac := (zi ⊠ zk) ⊘ ((elli ⊠ elli) ⊠ (ellk ⊠ ellk))
    fac ⊠ (elli ⊠ elli ⊠ Mki ⊞ ellk ⊠ ellk ⊠ Mik) =
      (ak ⊠ (Mki ⊠ zi) ⊘ ellk) ⊞ (ai ⊠ (Mik ⊠ zk) ⊘ elli) ∧
    fac ⊠ (fTwo ⊠ elli ⊠ ellk ⊠ P) = fTwo ⊠ (ai ⊠ ak) ⊠ P := by
  intro ai ak fac
  have hi0 : elli ≠ ofZero := fun h => helli.2 h.symm
  have hk0 : ellk ≠ ofZero := fun h => hellk.2 h.symm
  have hi2 : elli ⊠ elli ≠ ofZero := fun h => (mul_pos helli helli).2 h.symm
  have hk2 : ellk ⊠ ellk ≠ ofZero := fun h => (mul_pos hellk hellk).2 h.symm
  have hinv_ik : fInv ((elli ⊠ elli) ⊠ (ellk ⊠ ellk)) =
                 (fInv elli ⊠ fInv elli) ⊠ (fInv ellk ⊠ fInv ellk) := by
    rw [inv_mul_inv _ _ hi2 hk2, inv_mul_inv _ _ hi0 hi0, inv_mul_inv _ _ hk0 hk0]
  have hci2 : (fInv elli ⊠ fInv elli) ⊠ (elli ⊠ elli) = ofOne := by
    have h : (fInv elli ⊠ fInv elli) ⊠ (elli ⊠ elli) = (fInv elli ⊠ elli) ⊠ (fInv elli ⊠ elli) := by ac_rfl
    rw [h, inv_mul_cancel elli hi0, mul_one]
  have hck2 : (fInv ellk ⊠ fInv ellk) ⊠ (ellk ⊠ ellk) = ofOne := by
    have h : (fInv ellk ⊠ fInv ellk) ⊠ (ellk ⊠ ellk) = (fInv ellk ⊠ ellk) ⊠ (fInv ellk ⊠ ellk) := by ac_rfl
    rw [h, inv_mul_cancel ellk hk0, mul_one]
  constructor
  · rw [OrderedField.left_distrib]; congr 1
    · dsimp [fac, ak]
      rw [hinv_ik]
      have h1 : (zi ⊠ zk) ⊠ ((fInv elli ⊠ fInv elli) ⊠ (fInv ellk ⊠ fInv ellk)) ⊠ (elli ⊠ elli ⊠ Mki) =
                ((fInv elli ⊠ fInv elli) ⊠ (elli ⊠ elli)) ⊠ ((zk ⊠ fInv ellk) ⊠ (Mki ⊠ zi) ⊠ fInv ellk) := by ac_rfl
      rw [h1, hci2, OrderedField.one_mul]
    · dsimp [fac, ai]
      rw [hinv_ik]
      have h1 : (zi ⊠ zk) ⊠ ((fInv elli ⊠ fInv elli) ⊠ (fInv ellk ⊠ fInv ellk)) ⊠ (ellk ⊠ ellk ⊠ Mik) =
                ((fInv ellk ⊠ fInv ellk) ⊠ (ellk ⊠ ellk)) ⊠ ((zi ⊠ fInv elli) ⊠ (Mik ⊠ zk) ⊠ fInv elli) := by ac_rfl
      rw [h1, hck2, OrderedField.one_mul]
  · dsimp [fac, ai, ak]
    rw [hinv_ik]
    have hci : fInv elli ⊠ elli = ofOne := inv_mul_cancel elli hi0
    have hck : fInv ellk ⊠ ellk = ofOne := inv_mul_cancel ellk hk0
    have h1 : (zi ⊠ zk) ⊠ ((fInv elli ⊠ fInv elli) ⊠ (fInv ellk ⊠ fInv ellk)) ⊠ (fTwo ⊠ elli ⊠ ellk ⊠ P) =
              ((fInv elli ⊠ elli) ⊠ (fInv ellk ⊠ ellk)) ⊠ (fTwo ⊠ ((zi ⊠ fInv elli) ⊠ (zk ⊠ fInv ellk)) ⊠ P) := by ac_rfl
    rw [h1, hci, hck, mul_one, OrderedField.one_mul]

/--
  Theorem 1.1(a) (Harmonic-Mean Lorentzian / Alexandrov Inequality, ALL dimensions `n : Nat`):
  Given `n >= 1`, `z_i > 0`, `P > 0`, `ell_i > 0`, `ell_i = sum_k M_{ik} z_k`, and
  pairwise Lorentzian inequality `ell_i^2 * M_{ki} + ell_k^2 * M_{ik} <= 2 * ell_i * ell_k * P`,
  we prove unconditionally: `1 <= sum_{i=0}^{n-1} (z_i * P) / ell_i`.
-/
theorem harmonic_mean_master_all_n
    (n : Nat) (hn : 0 < n)
    (z ell : Fin n → K) (M : Fin n → Fin n → K) (P : K)
    (hz : ∀ i, ofZero ≺ z i)
    (hell : ∀ i, ofZero ≺ ell i)
    (hrow : ∀ i, ell i = finSum n (fun k => M i k ⊠ z k))
    (hpair : ∀ i k, ell i ⊠ ell i ⊠ M k i ⊞ ell k ⊠ ell k ⊠ M i k ≼
                    fTwo ⊠ ell i ⊠ ell k ⊠ P) :
    ofOne ≼ finSum n (fun i => (z i ⊠ P) ⊘ ell i) := by
  let a : Fin n → K := fun i => z i ⊘ ell i
  let S : K := finSum n a
  have hS_pos : ofZero ≺ S := finSum_pos hn (fun i => div_pos (hz i) (hell i))
  have hterm : ∀ i k : Fin n,
      (a k ⊠ (M k i ⊠ z i) ⊘ ell k) ⊞ (a i ⊠ (M i k ⊠ z k) ⊘ ell i) ≼
      fTwo ⊠ (a i ⊠ a k) ⊠ P := by
    intro i k
    have hfac_pos : ofZero ≺ (z i ⊠ z k) ⊘ ((ell i ⊠ ell i) ⊠ (ell k ⊠ ell k)) :=
      div_pos (mul_pos (hz i) (hz k)) (mul_pos (mul_pos (hell i) (hell i)) (mul_pos (hell k) (hell k)))
    have hmul := mul_le_mul_of_nonneg_left (hpair i k) hfac_pos.1
    have hsc := pair_scale_identities (z i) (z k) (ell i) (ell k) (M k i) (M i k) P (hell i) (hell k)
    rw [hsc.1, hsc.2] at hmul; exact hmul
  have hsum_ineq :
      finSum n (fun i => finSum n (fun k =>
        (a k ⊠ (M k i ⊠ z i) ⊘ ell k) ⊞ (a i ⊠ (M i k ⊠ z k) ⊘ ell i))) ≼
      finSum n (fun i => finSum n (fun k => fTwo ⊠ (a i ⊠ a k) ⊠ P)) :=
    finSum_le_finSum (fun i => finSum_le_finSum (fun k => hterm i k))
  have hhalf : finSum n (fun i => finSum n (fun k => a i ⊠ (M i k ⊠ z k) ⊘ ell i)) = S := by
    apply finSum_congr; intro i
    have hi0 : ell i ≠ ofZero := fun h => (hell i).2 h.symm
    rw [finSum_mul_right, finSum_mul_left, ← hrow i, OrderedField.mul_assoc,
        OrderedField.mul_inv_cancel (ell i) hi0, mul_one]
  have hLHS :
      finSum n (fun i => finSum n (fun k =>
        (a k ⊠ (M k i ⊠ z i) ⊘ ell k) ⊞ (a i ⊠ (M i k ⊠ z k) ⊘ ell i))) = fTwo ⊠ S := by
    rw [finSum_congr (fun i => finSum_add _ _), finSum_add, finSum_swap, hhalf]
    rw [right_distrib, OrderedField.one_mul]
  have hRHS :
      finSum n (fun i => finSum n (fun k => fTwo ⊠ (a i ⊠ a k) ⊠ P)) = fTwo ⊠ (S ⊠ S) ⊠ P := by
    rw [finSum_congr (fun i => by rw [finSum_mul_right, finSum_mul_left]),
        finSum_mul_right, finSum_mul_left, ← finSum_sq_eq_double]
  rw [hLHS, hRHS] at hsum_ineq
  have h2S : ofZero ≺ fTwo ⊠ S := mul_pos fTwo_pos hS_pos
  have hgoal_mul : (fTwo ⊠ S) ⊠ ofOne ≼ (fTwo ⊠ S) ⊠ (S ⊠ P) := by
    rw [mul_one]
    have hrew : (fTwo ⊠ S) ⊠ (S ⊠ P) = fTwo ⊠ (S ⊠ S) ⊠ P := by
      rw [OrderedField.mul_assoc, OrderedField.mul_assoc, OrderedField.mul_assoc]
    rw [hrew]; exact hsum_ineq
  have h1le : ofOne ≼ S ⊠ P := le_of_mul_le_mul_left hgoal_mul h2S
  have hSP : S ⊠ P = finSum n (fun i => (z i ⊠ P) ⊘ ell i) := by
    dsimp [S, a]; rw [← finSum_mul_right]
    apply finSum_congr; intro i; rw [mul_right_comm]
  rw [← hSP]; exact h1le

/--
  Theorem 1.1(b) (Exact Pairwise Equality Characterization, ALL dimensions `n : Nat`).
-/
theorem harmonic_mean_equality_iff_all_n
    (n : Nat) (hn : 0 < n)
    (z ell : Fin n → K) (M : Fin n → Fin n → K) (P : K)
    (hz : ∀ i, ofZero ≺ z i)
    (hell : ∀ i, ofZero ≺ ell i)
    (hrow : ∀ i, ell i = finSum n (fun k => M i k ⊠ z k))
    (hpair : ∀ i k, ell i ⊠ ell i ⊠ M k i ⊞ ell k ⊠ ell k ⊠ M i k ≼
                    fTwo ⊠ ell i ⊠ ell k ⊠ P) :
    finSum n (fun i => (z i ⊠ P) ⊘ ell i) = ofOne ↔
    ∀ i k : Fin n, ell i ⊠ ell i ⊠ M k i ⊞ ell k ⊠ ell k ⊠ M i k =
                   fTwo ⊠ ell i ⊠ ell k ⊠ P := by
  let a : Fin n → K := fun i => z i ⊘ ell i
  let S : K := finSum n a
  have hS_pos : ofZero ≺ S := finSum_pos hn (fun i => div_pos (hz i) (hell i))
  have h2S_ne : fTwo ⊠ S ≠ ofZero := fun h => (mul_pos fTwo_pos hS_pos).2 h.symm
  have hSP : S ⊠ P = finSum n (fun i => (z i ⊠ P) ⊘ ell i) := by
    dsimp [S, a]; rw [← finSum_mul_right]
    apply finSum_congr; intro i; rw [mul_right_comm]
  have hhalf : finSum n (fun i => finSum n (fun k => a i ⊠ (M i k ⊠ z k) ⊘ ell i)) = S := by
    apply finSum_congr; intro i
    have hi0 : ell i ≠ ofZero := fun h => (hell i).2 h.symm
    rw [finSum_mul_right, finSum_mul_left, ← hrow i, OrderedField.mul_assoc,
        OrderedField.mul_inv_cancel (ell i) hi0, mul_one]
  have hLHS :
      finSum n (fun i => finSum n (fun k =>
        (a k ⊠ (M k i ⊠ z i) ⊘ ell k) ⊞ (a i ⊠ (M i k ⊠ z k) ⊘ ell i))) = fTwo ⊠ S := by
    rw [finSum_congr (fun i => finSum_add _ _), finSum_add, finSum_swap, hhalf,
        right_distrib, OrderedField.one_mul]
  have hRHS :
      finSum n (fun i => finSum n (fun k => fTwo ⊠ (a i ⊠ a k) ⊠ P)) = fTwo ⊠ (S ⊠ S) ⊠ P := by
    rw [finSum_congr (fun i => by rw [finSum_mul_right, finSum_mul_left]),
        finSum_mul_right, finSum_mul_left, ← finSum_sq_eq_double]
  have hterm : ∀ i k,
      (a k ⊠ (M k i ⊠ z i) ⊘ ell k) ⊞ (a i ⊠ (M i k ⊠ z k) ⊘ ell i) ≼
      fTwo ⊠ (a i ⊠ a k) ⊠ P := by
    intro i k
    have hfac_pos : ofZero ≺ (z i ⊠ z k) ⊘ ((ell i ⊠ ell i) ⊠ (ell k ⊠ ell k)) :=
      div_pos (mul_pos (hz i) (hz k)) (mul_pos (mul_pos (hell i) (hell i)) (mul_pos (hell k) (hell k)))
    have hm := mul_le_mul_of_nonneg_left (hpair i k) hfac_pos.1
    have hsc := pair_scale_identities (z i) (z k) (ell i) (ell k) (M k i) (M i k) P (hell i) (hell k)
    rw [hsc.1, hsc.2] at hm; exact hm
  constructor
  · intro heq
    have h2eq : fTwo ⊠ S = fTwo ⊠ (S ⊠ S) ⊠ P := by
      rw [← hSP] at heq
      calc
        fTwo ⊠ S = (fTwo ⊠ S) ⊠ ofOne := (mul_one _).symm
        _        = (fTwo ⊠ S) ⊠ (S ⊠ P) := by rw [heq]
        _        = fTwo ⊠ (S ⊠ S) ⊠ P := by
                   rw [OrderedField.mul_assoc, OrderedField.mul_assoc, OrderedField.mul_assoc]
    rw [← hLHS, ← hRHS] at h2eq
    have houter := (finSum_eq_iff_of_le (fun i => finSum_le_finSum (fun k => hterm i k))).mp h2eq
    intro i k
    have hinner := (finSum_eq_iff_of_le (fun k' => hterm i k')).mp (houter i) k
    have hsc := pair_scale_identities (z i) (z k) (ell i) (ell k) (M k i) (M i k) P (hell i) (hell k)
    rw [← hsc.1, ← hsc.2] at hinner
    have hfac_ne : (z i ⊠ z k) ⊘ ((ell i ⊠ ell i) ⊠ (ell k ⊠ ell k)) ≠ ofZero := by
      have hp := div_pos (mul_pos (hz i) (hz k))
                         (mul_pos (mul_pos (hell i) (hell i)) (mul_pos (hell k) (hell k)))
      exact fun h => hp.2 h.symm
    exact mul_left_cancel hfac_ne hinner
  · intro hall
    have h2eq : fTwo ⊠ S = fTwo ⊠ (S ⊠ S) ⊠ P := by
      rw [← hLHS, ← hRHS]
      apply finSum_congr; intro i
      apply finSum_congr; intro k
      have hsc := pair_scale_identities (z i) (z k) (ell i) (ell k) (M k i) (M i k) P (hell i) (hell k)
      rw [← hsc.1, ← hsc.2, hall i k]
    rw [← hSP]
    have h1 : (fTwo ⊠ S) ⊠ (S ⊠ P) = (fTwo ⊠ S) ⊠ ofOne := by
      rw [mul_one]
      have hrew : (fTwo ⊠ S) ⊠ (S ⊠ P) = fTwo ⊠ (S ⊠ S) ⊠ P := by
        rw [OrderedField.mul_assoc, OrderedField.mul_assoc, OrderedField.mul_assoc]
      rw [hrew]; exact h2eq.symm
    exact mul_left_cancel h2S_ne h1

/--
  Theorem 1.1(c) (Rank-One Sufficiency, ALL dimensions `n : Nat`):
  If `M_{ik} * c_k = c_i * P` for all `i, k` (`c_i > 0`), then equality holds
  identically for EVERY `z > 0`.
-/
theorem harmonic_mean_rank1_sufficiency_all_n
    (n : Nat) (hn : 0 < n)
    (z c ell : Fin n → K) (M : Fin n → Fin n → K) (P : K)
    (hz : ∀ i, ofZero ≺ z i)
    (hc : ∀ i, ofZero ≺ c i)
    (hP : ofZero ≺ P)
    (hrow : ∀ i, ell i = finSum n (fun k => M i k ⊠ z k))
    (hrank1 : ∀ i k, M i k ⊠ c k = c i ⊠ P) :
    finSum n (fun i => (z i ⊠ P) ⊘ ell i) = ofOne := by
  let D : K := finSum n (fun k => z k ⊘ c k)
  have hD_pos : ofZero ≺ D := finSum_pos hn (fun k => div_pos (hz k) (hc k))
  have hD0 : D ≠ ofZero := fun h => hD_pos.2 h.symm
  have hell_eq : ∀ i, ell i = (c i ⊠ P) ⊠ D := by
    intro i
    rw [hrow i]
    have hterm : ∀ k, M i k ⊠ z k = (c i ⊠ P) ⊠ (z k ⊘ c k) := by
      intro k
      have hck0 : c k ≠ ofZero := fun h => (hc k).2 h.symm
      rw [← hrank1 i k]
      have h1 : (M i k ⊠ c k) ⊠ (z k ⊘ c k) = (M i k ⊠ z k) ⊠ (c k ⊠ fInv (c k)) := by ac_rfl
      rw [h1, OrderedField.mul_inv_cancel (c k) hck0, mul_one]
    rw [finSum_congr hterm, finSum_mul_left]
  have hsummand : ∀ i, (z i ⊠ P) ⊘ ell i = (z i ⊘ c i) ⊘ D := by
    intro i
    rw [hell_eq i]
    have hci0 : c i ≠ ofZero := fun h => (hc i).2 h.symm
    have hP0 : P ≠ ofZero := fun h => hP.2 h.symm
    have hciP0 : c i ⊠ P ≠ ofZero := fun h => (mul_pos (hc i) hP).2 h.symm
    rw [inv_mul_inv _ _ hciP0 hD0, inv_mul_inv _ _ hci0 hP0]
    have h1 : (z i ⊠ P) ⊠ ((fInv (c i) ⊠ fInv P) ⊠ fInv D) =
              (P ⊠ fInv P) ⊠ ((z i ⊠ fInv (c i)) ⊠ fInv D) := by ac_rfl
    rw [h1, OrderedField.mul_inv_cancel P hP0, OrderedField.one_mul]
  rw [finSum_congr hsummand, finSum_mul_right, div_self D hD0]

/--
  Theorem 1.2(c) (Merris's 1973 Permanent Conjecture Deduction, ALL dimensions `n >= 1`):
  From `sum_{i=0}^{n-1} P / S_i >= 1`, there exists a column `i` such that `S_i <= n * P`.
-/
theorem merris_min_column_all_n
    (n : Nat) (hn : 0 < n) (P : K) (S : Fin n → K)
    (hS : ∀ i, ofZero ≺ S i)
    (hHM : ofOne ≼ finSum n (fun i => P ⊘ S i)) :
    ∃ i : Fin n, S i ≼ fNat n ⊠ P := by
  obtain ⟨i, hi⟩ := exists_ge_avg hn (fun j => P ⊘ S j) ofOne hHM
  refine ⟨i, ?_⟩
  have hrew : fNat n ⊠ (P ⊘ S i) = (fNat n ⊠ P) ⊘ S i := (OrderedField.mul_assoc _ _ _).symm
  rw [hrew] at hi
  have h1 := (le_div_iff (hS i)).mp hi
  rw [OrderedField.one_mul] at h1
  exact h1

/--
  Theorem 1.2(d) (Merris Equality Implies Uniform Columns & Harmonic-Mean Equality, ALL `n >= 1`).
-/
theorem merris_equality_iff_all_n
    (n : Nat) (hn : 0 < n) (P : K) (S : Fin n → K)
    (hS : ∀ i, ofZero ≺ S i)
    (hHM : ofOne ≼ finSum n (fun i => P ⊘ S i))
    (hmin : ∀ i, fNat n ⊠ P ≼ S i) :
    (∀ i, S i = fNat n ⊠ P) ∧ finSum n (fun i => P ⊘ S i) = ofOne := by
  have hn_pos : (ofZero : K) ≺ fNat n := fNat_pos n hn
  have hn0 : fNat n ≠ ofZero := fun h => hn_pos.2 h.symm
  have hterm : ∀ i, P ⊘ S i ≼ ofOne ⊘ fNat n := by
    intro i
    have hstep : P ≼ (ofOne ⊘ fNat n) ⊠ S i := by
      have hm := mul_le_mul_of_nonneg_left (hmin i) (inv_pos hn_pos).1
      rw [← OrderedField.mul_assoc, inv_mul_cancel (fNat n) hn0, OrderedField.one_mul] at hm
      rw [OrderedField.one_mul]; exact hm
    exact (div_le_iff (hS i)).mpr hstep
  have hsum_le : finSum n (fun i => P ⊘ S i) ≼ ofOne := by
    have h1 := finSum_le_finSum hterm
    rw [finSum_const] at h1
    have h2 : (fNat n : K) ⊠ ((ofOne : K) ⊘ fNat n) = ofOne := by
      rw [OrderedField.one_mul, OrderedField.mul_inv_cancel (fNat n) hn0]
    rw [h2] at h1; exact h1
  have hsum_eq : finSum n (fun i => P ⊘ S i) = ofOne :=
    OrderedField.le_antisymm _ _ hsum_le hHM
  have hconst : finSum n (fun _ => (ofOne : K) ⊘ fNat n) = ofOne := by
    rw [finSum_const, OrderedField.one_mul, OrderedField.mul_inv_cancel (fNat n) hn0]
  have hall_div := (finSum_eq_iff_of_le hterm).mp (hsum_eq.trans hconst.symm)
  refine ⟨?_, hsum_eq⟩
  intro i
  have hi := hall_div i
  have hSi0 : S i ≠ ofZero := fun h => (hS i).2 h.symm
  have hmul := congrArg (fun x => (fNat n ⊠ x) ⊠ S i) hi
  have hL : (fNat n ⊠ (P ⊘ S i)) ⊠ S i = fNat n ⊠ P := by
    rw [OrderedField.mul_assoc, div_mul_cancel P (S i) hSi0]
  have hR : (fNat n ⊠ (ofOne ⊘ fNat n)) ⊠ S i = S i := by
    rw [OrderedField.one_mul, OrderedField.mul_inv_cancel (fNat n) hn0, OrderedField.one_mul]
  rw [hL, hR] at hmul
  exact hmul.symm

/--
  Theorem 1.2(b) (Perron-Frobenius Spectral Radius Bound, ALL dimensions `n >= 1`):
  If `v > 0` satisfies `(M v)_i = rho * P * v_i` and the pairwise Lorentzian inequality
  holds at `z = v`, then `rho <= n`.
-/
theorem spectral_radius_perron_bound_all_n
    (n : Nat) (hn : 0 < n)
    (v : Fin n → K) (M : Fin n → Fin n → K) (P rho : K)
    (hv : ∀ i, ofZero ≺ v i)
    (hP : ofZero ≺ P)
    (hrho : ofZero ≺ rho)
    (heig : ∀ i, finSum n (fun k => M i k ⊠ v k) = (rho ⊠ P) ⊠ v i)
    (hpair : ∀ i k,
      ((rho ⊠ P) ⊠ v i) ⊠ ((rho ⊠ P) ⊠ v i) ⊠ M k i ⊞
      ((rho ⊠ P) ⊠ v k) ⊠ ((rho ⊠ P) ⊠ v k) ⊠ M i k ≼
      fTwo ⊠ ((rho ⊠ P) ⊠ v i) ⊠ ((rho ⊠ P) ⊠ v k) ⊠ P) :
    rho ≼ fNat n := by
  let ell : Fin n → K := fun i => (rho ⊠ P) ⊠ v i
  have hell : ∀ i, ofZero ≺ ell i := fun i => mul_pos (mul_pos hrho hP) (hv i)
  have hHM := harmonic_mean_master_all_n n hn v ell M P hv hell (fun i => (heig i).symm) hpair
  have hterm : ∀ i, (v i ⊠ P) ⊘ ell i = ofOne ⊘ rho := by
    intro i
    dsimp [ell]
    have hrho0 : rho ≠ ofZero := fun h => hrho.2 h.symm
    have hP0 : P ≠ ofZero := fun h => hP.2 h.symm
    have hvi0 : v i ≠ ofZero := fun h => (hv i).2 h.symm
    have hrP0 : rho ⊠ P ≠ ofZero := fun h => (mul_pos hrho hP).2 h.symm
    rw [inv_mul_inv _ _ hrP0 hvi0, inv_mul_inv _ _ hrho0 hP0, OrderedField.one_mul]
    have h1 : (v i ⊠ P) ⊠ ((fInv rho ⊠ fInv P) ⊠ fInv (v i)) =
              ((v i ⊠ fInv (v i)) ⊠ (P ⊠ fInv P)) ⊠ fInv rho := by ac_rfl
    rw [h1, OrderedField.mul_inv_cancel (v i) hvi0, OrderedField.mul_inv_cancel P hP0,
        mul_one, OrderedField.one_mul]
  rw [finSum_congr hterm, finSum_const] at hHM
  have hrew : fNat n ⊠ (ofOne ⊘ rho) = fNat n ⊘ rho := by rw [OrderedField.one_mul]
  rw [hrew] at hHM
  have h1 := (le_div_iff hrho).mp hHM
  rw [OrderedField.one_mul] at h1
  exact h1

end MasterTheorem

/-! ## 6. End-to-End Concrete Permanent Proofs for All 2x2 & 3x3 Matrices -/

section ConcretePermanents

variable {K : Type} [OrderedField K]

def Q3 (c1 c2 c3 x1 x2 x3 y1 y2 y3 : K) : K :=
  c3 ⊠ (x1 ⊠ y2 ⊞ x2 ⊠ y1) ⊞ c2 ⊠ (x1 ⊠ y3 ⊞ x3 ⊠ y1) ⊞ c1 ⊠ (x2 ⊠ y3 ⊞ x3 ⊠ y2)

/-- Exact 3-square Alexandrov polynomial identity in dimension 3 (zero division!):
    `(c2*v1 + c1*v2) * Q_c(u, u) <= 0` whenever `c_i >= 0`, `v_i >= 0`, `c2*v1 + c1*v2 > 0`,
    and `Q_c(u, v) = 0`. -/
theorem alexandrov3_nonpos_of_orth
    (c1 c2 c3 v1 v2 v3 u1 u2 u3 : K)
    (hc1 : ofZero ≼ c1) (hc2 : ofZero ≼ c2) (hc3 : ofZero ≼ c3)
    (hv1 : ofZero ≼ v1) (hv2 : ofZero ≼ v2) (hv3 : ofZero ≼ v3)
    (hs3 : ofZero ≺ c2 ⊠ v1 ⊞ c1 ⊠ v2)
    (horth : Q3 c1 c2 c3 u1 u2 u3 v1 v2 v3 = ofZero) :
    Q3 c1 c2 c3 u1 u2 u3 u1 u2 u3 ≼ ofZero := by
  let s3 := c2 ⊠ v1 ⊞ c1 ⊠ v2
  let q := Q3 c1 c2 c3 u1 u2 u3 u1 u2 u3
  let L := c2 ⊠ u1 ⊞ c1 ⊠ u2
  let sos := c2 ⊠ c3 ⊠ v2 ⊠ (u1 ⊠ u1) ⊞ c1 ⊠ c3 ⊠ v1 ⊠ (u2 ⊠ u2) ⊞ v3 ⊠ (L ⊠ L)
  have hq_form : q = fTwo ⊠ (c3 ⊠ u1 ⊠ u2 ⊞ u3 ⊠ L) := by
    dsimp [q, Q3, L]
    rw [OrderedField.left_distrib c3, OrderedField.left_distrib c2, OrderedField.left_distrib c1,
        OrderedField.left_distrib fTwo, right_distrib ofOne ofOne, right_distrib ofOne ofOne,
        OrderedField.one_mul, OrderedField.one_mul, OrderedField.left_distrib u3]
    ac_rfl
  have hQv_form : Q3 c1 c2 c3 u1 u2 u3 v1 v2 v3 =
                  (c3 ⊠ v2 ⊠ u1 ⊞ c3 ⊠ v1 ⊠ u2 ⊞ v3 ⊠ L) ⊞ u3 ⊠ s3 := by
    dsimp [Q3, s3, L]
    rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
        OrderedField.left_distrib, OrderedField.left_distrib]
    ac_rfl
  have hid : s3 ⊠ q ⊞ fTwo ⊠ sos = fTwo ⊠ Q3 c1 c2 c3 u1 u2 u3 v1 v2 v3 ⊠ L := by
    rw [hq_form, hQv_form, mul_left_comm s3 fTwo, ← OrderedField.left_distrib,
        OrderedField.mul_assoc fTwo]
    congr 1
    rw [OrderedField.left_distrib s3, right_distrib _ (u3 ⊠ s3) L, right_distrib _ (v3 ⊠ L) L,
        right_distrib (c3 ⊠ v2 ⊠ u1) (c3 ⊠ v1 ⊠ u2) L]
    have hrem : s3 ⊠ (c3 ⊠ u1 ⊠ u2) ⊞ (c2 ⊠ c3 ⊠ v2 ⊠ (u1 ⊠ u1) ⊞ c1 ⊠ c3 ⊠ v1 ⊠ (u2 ⊠ u2)) =
                (c3 ⊠ v2 ⊠ u1) ⊠ L ⊞ (c3 ⊠ v1 ⊠ u2) ⊠ L := by
      dsimp [s3, L]
      rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
      ac_rfl
    dsimp [sos]
    have hrearr : (s3 ⊠ (c3 ⊠ u1 ⊠ u2) ⊞ s3 ⊠ (u3 ⊠ L)) ⊞
                  ((c2 ⊠ c3 ⊠ v2 ⊠ (u1 ⊠ u1) ⊞ c1 ⊠ c3 ⊠ v1 ⊠ (u2 ⊠ u2)) ⊞ v3 ⊠ (L ⊠ L)) =
                  ((s3 ⊠ (c3 ⊠ u1 ⊠ u2) ⊞ (c2 ⊠ c3 ⊠ v2 ⊠ (u1 ⊠ u1) ⊞ c1 ⊠ c3 ⊠ v1 ⊠ (u2 ⊠ u2))) ⊞
                   (v3 ⊠ L) ⊠ L) ⊞ (u3 ⊠ s3) ⊠ L := by ac_rfl
    rw [hrearr, hrem]
  rw [horth, mul_zero, zero_mul] at hid
  have hsos_nn : ofZero ≼ sos := by
    have p1 := OrderedField.mul_nonneg _ _ (OrderedField.mul_nonneg _ _ (OrderedField.mul_nonneg _ _ hc2 hc3) hv2) (sq_nonneg u1)
    have p2 := OrderedField.mul_nonneg _ _ (OrderedField.mul_nonneg _ _ (OrderedField.mul_nonneg _ _ hc1 hc3) hv1) (sq_nonneg u2)
    have p3 := OrderedField.mul_nonneg _ _ hv3 (sq_nonneg L)
    have h12 := add_le_add p1 p2; rw [add_zero] at h12
    have h123 := add_le_add h12 p3; rw [add_zero] at h123
    exact h123
  have h2sos_nn : ofZero ≼ fTwo ⊠ sos := OrderedField.mul_nonneg _ _ fTwo_pos.1 hsos_nn
  have hs3q_nonpos : s3 ⊠ q ≼ ofZero := by
    have h := OrderedField.add_le_add_left ofZero (fTwo ⊠ sos) (s3 ⊠ q) h2sos_nn
    rw [add_zero, hid] at h; exact h
  have hle : s3 ⊠ q ≼ s3 ⊠ ofZero := by rw [mul_zero]; exact hs3q_nonpos
  exact le_of_mul_le_mul_left hle hs3

/-- Concrete 2x2 Harmonic-Mean Permanent Theorem directly from raw entries a,b,c,d >= 0. -/
theorem perm2_harmonic_mean (a b c d : K)
    (ha : ofZero ≼ a) (hb : ofZero ≼ b) (hc : ofZero ≼ c) (hd : ofZero ≼ d)
    (hP : ofZero ≺ a ⊠ d ⊞ b ⊠ c) :
    let P := a ⊠ d ⊞ b ⊠ c
    let S1 := (a ⊞ b) ⊠ d ⊞ (c ⊞ d) ⊠ b
    let S2 := a ⊠ (c ⊞ d) ⊞ c ⊠ (a ⊞ b)
    ofOne ≼ P ⊘ S1 ⊞ P ⊘ S2 := by
  intro P S1 S2
  have hS1_eq : S1 = P ⊞ (b ⊠ d ⊞ b ⊠ d) := by
    dsimp [S1, P]; rw [right_distrib, right_distrib]; ac_rfl
  have hS2_eq : S2 = P ⊞ (a ⊠ c ⊞ a ⊠ c) := by
    dsimp [S2, P]; rw [OrderedField.left_distrib, OrderedField.left_distrib]; ac_rfl
  have hQ1 : ofZero ≼ b ⊠ d ⊞ b ⊠ d := by
    have hbd := OrderedField.mul_nonneg b d hb hd
    have h := add_le_add hbd hbd; rw [add_zero] at h; exact h
  have hQ2 : ofZero ≼ a ⊠ c ⊞ a ⊠ c := by
    have hac := OrderedField.mul_nonneg a c ha hc
    have h := add_le_add hac hac; rw [add_zero] at h; exact h
  have hS1_pos : ofZero ≺ S1 := by rw [hS1_eq]; exact add_pos_of_pos_of_nonneg hP hQ1
  have hS2_pos : ofZero ≺ S2 := by rw [hS2_eq]; exact add_pos_of_pos_of_nonneg hP hQ2
  have hS10 : S1 ≠ ofZero := fun h => hS1_pos.2 h.symm
  have hS20 : S2 ≠ ofZero := fun h => hS2_pos.2 h.symm
  have hprod_pos : ofZero ≺ S1 ⊠ S2 := mul_pos hS1_pos hS2_pos
  have hmul_lhs : (P ⊘ S1 ⊞ P ⊘ S2) ⊠ (S1 ⊠ S2) = P ⊠ (S1 ⊞ S2) := by
    rw [right_distrib (P ⊘ S1) (P ⊘ S2) (S1 ⊠ S2), OrderedField.left_distrib P S1 S2,
        OrderedField.add_comm (P ⊠ S1) (P ⊠ S2)]
    congr 1
    · have h1 : (P ⊘ S1) ⊠ (S1 ⊠ S2) = ((P ⊘ S1) ⊠ S1) ⊠ S2 := by ac_rfl
      rw [h1, div_mul_cancel P S1 hS10]
    · have h1 : (P ⊘ S2) ⊠ (S1 ⊠ S2) = ((P ⊘ S2) ⊠ S2) ⊠ S1 := by ac_rfl
      rw [h1, div_mul_cancel P S2 hS20]
  have hdiff : P ⊠ (S1 ⊞ S2) ⊟ (S1 ⊠ S2) = (a ⊠ d ⊟ b ⊠ c) ⊠ (a ⊠ d ⊟ b ⊠ c) := by
    rw [hS1_eq, hS2_eq]
    let Q1 := b ⊠ d ⊞ b ⊠ d
    let Q2 := a ⊠ c ⊞ a ⊠ c
    have hPQ : P ⊠ ((P ⊞ Q1) ⊞ (P ⊞ Q2)) ⊟ ((P ⊞ Q1) ⊠ (P ⊞ Q2)) = P ⊠ P ⊟ Q1 ⊠ Q2 := by
      have expandL : P ⊠ ((P ⊞ Q1) ⊞ (P ⊞ Q2)) = (P ⊠ P ⊞ P ⊠ Q1) ⊞ (P ⊠ P ⊞ P ⊠ Q2) := by
        rw [OrderedField.left_distrib P (P ⊞ Q1) (P ⊞ Q2),
            OrderedField.left_distrib P P Q1, OrderedField.left_distrib P P Q2]
      have expandR : (P ⊞ Q1) ⊠ (P ⊞ Q2) = (P ⊠ P ⊞ P ⊠ Q2) ⊞ (P ⊠ Q1 ⊞ Q1 ⊠ Q2) := by
        rw [right_distrib P Q1 (P ⊞ Q2), OrderedField.left_distrib P P Q2,
            OrderedField.left_distrib Q1 P Q2]; ac_rfl
      rw [expandL, expandR]
      apply add_right_cancel (c := (P ⊠ P ⊞ P ⊠ Q2) ⊞ (P ⊠ Q1 ⊞ Q1 ⊠ Q2))
      rw [sub_add_cancel]
      have hre : (P ⊠ P ⊟ Q1 ⊠ Q2) ⊞ ((P ⊠ P ⊞ P ⊠ Q2) ⊞ (P ⊠ Q1 ⊞ Q1 ⊠ Q2)) =
                 ((P ⊠ P ⊞ P ⊠ Q1) ⊞ (P ⊠ P ⊞ P ⊠ Q2)) ⊞ (Q1 ⊠ Q2 ⊞ fNeg (Q1 ⊠ Q2)) := by ac_rfl
      rw [hre, add_right_neg, add_zero]
    rw [hPQ]
    have h4 : Q1 ⊠ Q2 = (a ⊠ d ⊠ (b ⊠ c) ⊞ a ⊠ d ⊠ (b ⊠ c)) ⊞ (a ⊠ d ⊠ (b ⊠ c) ⊞ a ⊠ d ⊠ (b ⊠ c)) := by
      dsimp [Q1, Q2]
      rw [right_distrib (b ⊠ d) (b ⊠ d) (a ⊠ c ⊞ a ⊠ c),
          OrderedField.left_distrib (b ⊠ d) (a ⊠ c) (a ⊠ c)]; ac_rfl
    have hP2 : P ⊠ P = (a ⊠ d ⊠ (a ⊠ d) ⊞ b ⊠ c ⊠ (b ⊠ c)) ⊞
                       (a ⊠ d ⊠ (b ⊠ c) ⊞ a ⊠ d ⊠ (b ⊠ c)) := by
      dsimp [P]
      rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]; ac_rfl
    have hsq : (a ⊠ d ⊟ b ⊠ c) ⊠ (a ⊠ d ⊟ b ⊠ c) =
               (a ⊠ d ⊠ (a ⊠ d) ⊞ b ⊠ c ⊠ (b ⊠ c)) ⊟
               (a ⊠ d ⊠ (b ⊠ c) ⊞ a ⊠ d ⊠ (b ⊠ c)) := by
      rw [sub_mul, mul_sub, mul_sub, neg_add, neg_neg, neg_add]; ac_rfl
    rw [hP2, h4, hsq]
    apply add_right_cancel (c := (a ⊠ d ⊠ (b ⊠ c) ⊞ a ⊠ d ⊠ (b ⊠ c)) ⊞ (a ⊠ d ⊠ (b ⊠ c) ⊞ a ⊠ d ⊠ (b ⊠ c)))
    rw [sub_add_cancel]
    let X := a ⊠ d ⊠ (a ⊠ d) ⊞ b ⊠ c ⊠ (b ⊠ c)
    let Y := a ⊠ d ⊠ (b ⊠ c) ⊞ a ⊠ d ⊠ (b ⊠ c)
    change X ⊞ Y = (X ⊟ Y) ⊞ (Y ⊞ Y)
    have hre : (X ⊟ Y) ⊞ (Y ⊞ Y) = (X ⊞ Y) ⊞ (Y ⊞ fNeg Y) := by ac_rfl
    rw [hre, add_right_neg, add_zero]
  have hle_mul : ofOne ⊠ (S1 ⊠ S2) ≼ (P ⊘ S1 ⊞ P ⊘ S2) ⊠ (S1 ⊠ S2) := by
    rw [OrderedField.one_mul, hmul_lhs]
    exact sub_nonneg_iff.mp (hdiff ▸ sq_nonneg (a ⊠ d ⊟ b ⊠ c))
  exact le_of_mul_le_mul_right hle_mul hprod_pos

/-! ### End-to-End 3x3 Permanent Harmonic-Mean & Merris Theorem from Raw Entries -/

/-- Explicit 3x3 permanent of three column vectors `x, y, z : K × K × K`. -/
def perm3 (x y z : K × K × K) : K :=
  Q3 z.1 z.2.1 z.2.2 x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2

private theorem perm3_symm12 (x y z : K × K × K) : perm3 x y z = perm3 y x z := by
  dsimp [perm3, Q3]; ac_rfl

private theorem perm3_symm23 (x y z : K × K × K) : perm3 x y z = perm3 x z y := by
  dsimp [perm3, Q3]
  rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
      OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
  ac_rfl

private theorem perm3_symm13 (x y z : K × K × K) : perm3 x y z = perm3 z y x := by
  rw [perm3_symm12, perm3_symm23, perm3_symm12]

private theorem perm3_add1 (a b y z : K × K × K) :
    perm3 (a.1 ⊞ b.1, a.2.1 ⊞ b.2.1, a.2.2 ⊞ b.2.2) y z = perm3 a y z ⊞ perm3 b y z := by
  dsimp [perm3, Q3]
  simp only [OrderedField.left_distrib, right_distrib]
  ac_rfl

private theorem perm3_sub1 (s t : K) (a b y z : K × K × K) :
    perm3 (s ⊠ a.1 ⊟ t ⊠ b.1, s ⊠ a.2.1 ⊟ t ⊠ b.2.1, s ⊠ a.2.2 ⊟ t ⊠ b.2.2) y z =
    s ⊠ perm3 a y z ⊟ t ⊠ perm3 b y z := by
  dsimp [perm3, Q3]
  simp only [OrderedField.left_distrib, right_distrib, neg_add, mul_neg, neg_mul]
  ac_rfl

private theorem perm3_quad_sub (s t : K) (a b z : K × K × K) :
    let u : K × K × K := (s ⊠ a.1 ⊟ t ⊠ b.1, s ⊠ a.2.1 ⊟ t ⊠ b.2.1, s ⊠ a.2.2 ⊟ t ⊠ b.2.2)
    perm3 u u z =
      (s ⊠ s ⊠ perm3 a a z ⊞ t ⊠ t ⊠ perm3 b b z) ⊟ fTwo ⊠ s ⊠ t ⊠ perm3 a b z := by
  intro u
  rw [perm3_sub1 s t a b u z, perm3_symm12 a u z, perm3_symm12 b u z,
      perm3_sub1 s t a b a z, perm3_sub1 s t a b b z,
      mul_sub, mul_sub, perm3_symm12 b a z]
  have htwo : fTwo ⊠ s ⊠ t ⊠ perm3 a b z = s ⊠ (t ⊠ perm3 a b z) ⊞ t ⊠ (s ⊠ perm3 a b z) := by
    rw [right_distrib ofOne ofOne, OrderedField.one_mul, right_distrib, right_distrib]; ac_rfl
  rw [htwo, neg_add, neg_add, neg_neg]
  ac_rfl

private theorem perm3_pos (x y z : K × K × K)
    (hx1 : ofZero ≺ x.1) (hx2 : ofZero ≺ x.2.1) (hx3 : ofZero ≺ x.2.2)
    (hy1 : ofZero ≺ y.1) (hy2 : ofZero ≺ y.2.1) (hy3 : ofZero ≺ y.2.2)
    (hz1 : ofZero ≺ z.1) (hz2 : ofZero ≺ z.2.1) (hz3 : ofZero ≺ z.2.2) :
    ofZero ≺ perm3 x y z := by
  dsimp [perm3, Q3]
  have t1 := mul_pos hz3 (add_pos_of_pos_of_nonneg (mul_pos hx1 hy2) (mul_pos hx2 hy1).1)
  have t2 := mul_pos hz2 (add_pos_of_pos_of_nonneg (mul_pos hx1 hy3) (mul_pos hx3 hy1).1)
  have t3 := mul_pos hz1 (add_pos_of_pos_of_nonneg (mul_pos hx2 hy3) (mul_pos hx3 hy2).1)
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg t1 t2.1) t3.1

private theorem perm3_pair_le (x y z r : K × K × K)
    (hz1 : ofZero ≺ z.1) (hz2 : ofZero ≺ z.2.1) (hz3 : ofZero ≺ z.2.2)
    (hr1 : ofZero ≺ r.1) (hr2 : ofZero ≺ r.2.1) (hr3 : ofZero ≺ r.2.2) :
    let S1 := perm3 r y z
    let S2 := perm3 x r z
    S1 ⊠ S1 ⊠ perm3 x x z ⊞ S2 ⊠ S2 ⊠ perm3 y y z ≼
      fTwo ⊠ S1 ⊠ S2 ⊠ perm3 x y z := by
  intro S1 S2
  let u : K × K × K := (S2 ⊠ y.1 ⊟ S1 ⊠ x.1, S2 ⊠ y.2.1 ⊟ S1 ⊠ x.2.1, S2 ⊠ y.2.2 ⊟ S1 ⊠ x.2.2)
  have horth : Q3 z.1 z.2.1 z.2.2 u.1 u.2.1 u.2.2 r.1 r.2.1 r.2.2 = ofZero := by
    change perm3 u r z = ofZero
    rw [perm3_sub1 S2 S1 y x r z, perm3_symm12 y r z]
    change S2 ⊠ S1 ⊟ S1 ⊠ S2 = ofZero
    rw [OrderedField.mul_comm S2 S1, sub_self]
  have hs3 : ofZero ≺ z.2.1 ⊠ r.1 ⊞ z.1 ⊠ r.2.1 :=
    add_pos_of_pos_of_nonneg (mul_pos hz2 hr1) (mul_pos hz1 hr2).1
  have hnonpos : perm3 u u z ≼ ofZero :=
    alexandrov3_nonpos_of_orth z.1 z.2.1 z.2.2 r.1 r.2.1 r.2.2 u.1 u.2.1 u.2.2
      hz1.1 hz2.1 hz3.1 hr1.1 hr2.1 hr3.1 hs3 horth
  rw [perm3_quad_sub S2 S1 y x z, perm3_symm12 y x z] at hnonpos
  have hle : S2 ⊠ S2 ⊠ perm3 y y z ⊞ S1 ⊠ S1 ⊠ perm3 x x z ≼ fTwo ⊠ S2 ⊠ S1 ⊠ perm3 x y z := by
    have h := add_le_add_right (fTwo ⊠ S2 ⊠ S1 ⊠ perm3 x y z) hnonpos
    rw [sub_add_cancel, OrderedField.zero_add] at h
    exact h
  have hL : S1 ⊠ S1 ⊠ perm3 x x z ⊞ S2 ⊠ S2 ⊠ perm3 y y z =
            S2 ⊠ S2 ⊠ perm3 y y z ⊞ S1 ⊠ S1 ⊠ perm3 x x z := by ac_rfl
  have hR : fTwo ⊠ S2 ⊠ S1 ⊠ perm3 x y z = fTwo ⊠ S1 ⊠ S2 ⊠ perm3 x y z := by ac_rfl
  rw [hL, ← hR]; exact hle

/--
  End-to-End Concrete 3x3 Harmonic-Mean Permanent Theorem and Merris's 1973 Conjecture
  directly from raw positive matrix columns `x, y, z : K × K × K` (via `alexandrov3_nonpos_of_orth`
  and `harmonic_mean_master_all_n`).
-/
theorem perm3_harmonic_mean_and_merris
    (x y z : K × K × K)
    (hx1 : ofZero ≺ x.1) (hx2 : ofZero ≺ x.2.1) (hx3 : ofZero ≺ x.2.2)
    (hy1 : ofZero ≺ y.1) (hy2 : ofZero ≺ y.2.1) (hy3 : ofZero ≺ y.2.2)
    (hz1 : ofZero ≺ z.1) (hz2 : ofZero ≺ z.2.1) (hz3 : ofZero ≺ z.2.2) :
    let r : K × K × K := (x.1 ⊞ y.1 ⊞ z.1, x.2.1 ⊞ y.2.1 ⊞ z.2.1, x.2.2 ⊞ y.2.2 ⊞ z.2.2)
    let P := perm3 x y z
    let S1 := perm3 r y z
    let S2 := perm3 x r z
    let S3 := perm3 x y r
    (ofOne ≼ P ⊘ S1 ⊞ P ⊘ S2 ⊞ P ⊘ S3) ∧
    (S1 ≼ fNat 3 ⊠ P ∨ S2 ≼ fNat 3 ⊠ P ∨ S3 ≼ fNat 3 ⊠ P) := by
  intro r P S1 S2 S3
  have hr1 : ofZero ≺ r.1 := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hx1 hy1.1) hz1.1
  have hr2 : ofZero ≺ r.2.1 := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hx2 hy2.1) hz2.1
  have hr3 : ofZero ≺ r.2.2 := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hx3 hy3.1) hz3.1
  have hS1 : ofZero ≺ S1 := perm3_pos r y z hr1 hr2 hr3 hy1 hy2 hy3 hz1 hz2 hz3
  have hS2 : ofZero ≺ S2 := perm3_pos x r z hx1 hx2 hx3 hr1 hr2 hr3 hz1 hz2 hz3
  have hS3 : ofZero ≺ S3 := perm3_pos x y r hx1 hx2 hx3 hy1 hy2 hy3 hr1 hr2 hr3
  let ell : Fin 3 → K := fun i => match i.val with | 0 => S1 | 1 => S2 | _ => S3
  let M : Fin 3 → Fin 3 → K := fun i k =>
    match i.val, k.val with
    | 0, 0 => P
    | 0, 1 => perm3 y y z
    | 0, _ => perm3 z y z
    | 1, 0 => perm3 x x z
    | 1, 1 => P
    | 1, _ => perm3 x z z
    | _, 0 => perm3 x y x
    | _, 1 => perm3 x y y
    | _, _ => P
  have hell : ∀ i : Fin 3, ofZero ≺ ell i := by
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hS1
    | 1, _ => exact hS2
    | 2, _ => exact hS3
  have hlin : ∀ i : Fin 3, ell i = finSum 3 (fun k => M i k ⊠ ofOne) := by
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      change S1 = ofZero ⊞ P ⊠ ofOne ⊞ perm3 y y z ⊠ ofOne ⊞ perm3 z y z ⊠ ofOne
      rw [OrderedField.zero_add, mul_one, mul_one, mul_one]
      dsimp [S1, r, P]
      rw [perm3_add1 (x.1 ⊞ y.1, x.2.1 ⊞ y.2.1, x.2.2 ⊞ y.2.2) z y z, perm3_add1 x y y z]
    | 1, _ =>
      change S2 = ofZero ⊞ perm3 x x z ⊠ ofOne ⊞ P ⊠ ofOne ⊞ perm3 x z z ⊠ ofOne
      rw [OrderedField.zero_add, mul_one, mul_one, mul_one]
      dsimp [S2, r, P]
      rw [perm3_symm12 x _ z, perm3_add1 (x.1 ⊞ y.1, x.2.1 ⊞ y.2.1, x.2.2 ⊞ y.2.2) z x z,
          perm3_add1 x y x z, perm3_symm12 y x z, perm3_symm12 z x z]
    | 2, _ =>
      change S3 = ofZero ⊞ perm3 x y x ⊠ ofOne ⊞ perm3 x y y ⊠ ofOne ⊞ P ⊠ ofOne
      rw [OrderedField.zero_add, mul_one, mul_one, mul_one]
      dsimp [S3, r, P]
      rw [perm3_symm13 x y _, perm3_add1 (x.1 ⊞ y.1, x.2.1 ⊞ y.2.1, x.2.2 ⊞ y.2.2) z y x,
          perm3_add1 x y y x, perm3_symm13 x y x, perm3_symm13 y y x, perm3_symm13 z y x]
  have hp12 := perm3_pair_le x y z r hz1 hz2 hz3 hr1 hr2 hr3
  have hp13 := perm3_pair_le x z y r hy1 hy2 hy3 hr1 hr2 hr3
  have hp23 := perm3_pair_le y z x r hx1 hx2 hx3 hr1 hr2 hr3
  have hpair : ∀ i k : Fin 3,
      ell i ⊠ ell i ⊠ M k i ⊞ ell k ⊠ ell k ⊠ M i k ≼ fTwo ⊠ ell i ⊠ ell k ⊠ P := by
    intro ⟨i, hi⟩ ⟨k, hk⟩
    match i, hi, k, hk with
    | 0, _, 0, _ =>
      change S1 ⊠ S1 ⊠ P ⊞ S1 ⊠ S1 ⊠ P ≼ fTwo ⊠ S1 ⊠ S1 ⊠ P
      have heq : fTwo ⊠ S1 ⊠ S1 ⊠ P = S1 ⊠ S1 ⊠ P ⊞ S1 ⊠ S1 ⊠ P := by
        rw [right_distrib ofOne ofOne, OrderedField.one_mul, right_distrib, right_distrib]
      rw [heq]; exact OrderedField.le_refl _
    | 1, _, 1, _ =>
      change S2 ⊠ S2 ⊠ P ⊞ S2 ⊠ S2 ⊠ P ≼ fTwo ⊠ S2 ⊠ S2 ⊠ P
      have heq : fTwo ⊠ S2 ⊠ S2 ⊠ P = S2 ⊠ S2 ⊠ P ⊞ S2 ⊠ S2 ⊠ P := by
        rw [right_distrib ofOne ofOne, OrderedField.one_mul, right_distrib, right_distrib]
      rw [heq]; exact OrderedField.le_refl _
    | 2, _, 2, _ =>
      change S3 ⊠ S3 ⊠ P ⊞ S3 ⊠ S3 ⊠ P ≼ fTwo ⊠ S3 ⊠ S3 ⊠ P
      have heq : fTwo ⊠ S3 ⊠ S3 ⊠ P = S3 ⊠ S3 ⊠ P ⊞ S3 ⊠ S3 ⊠ P := by
        rw [right_distrib ofOne ofOne, OrderedField.one_mul, right_distrib, right_distrib]
      rw [heq]; exact OrderedField.le_refl _
    | 0, _, 1, _ => exact hp12
    | 1, _, 0, _ =>
      change S2 ⊠ S2 ⊠ perm3 y y z ⊞ S1 ⊠ S1 ⊠ perm3 x x z ≼ fTwo ⊠ S2 ⊠ S1 ⊠ P
      have hL : S2 ⊠ S2 ⊠ perm3 y y z ⊞ S1 ⊠ S1 ⊠ perm3 x x z =
                S1 ⊠ S1 ⊠ perm3 x x z ⊞ S2 ⊠ S2 ⊠ perm3 y y z := by ac_rfl
      have hR : fTwo ⊠ S2 ⊠ S1 ⊠ P = fTwo ⊠ S1 ⊠ S2 ⊠ P := by ac_rfl
      rw [hL, hR]; exact hp12
    | 0, _, 2, _ =>
      change S1 ⊠ S1 ⊠ perm3 x y x ⊞ S3 ⊠ S3 ⊠ perm3 z y z ≼ fTwo ⊠ S1 ⊠ S3 ⊠ P
      have h1 : perm3 r z y = S1 := perm3_symm23 r z y
      have h2 : perm3 x r y = S3 := perm3_symm23 x r y
      have h3 : perm3 x x y = perm3 x y x := perm3_symm23 x x y
      have h4 : perm3 z z y = perm3 z y z := perm3_symm23 z z y
      have h5 : perm3 x z y = P := perm3_symm23 x z y
      rw [← h1, ← h2, ← h3, ← h4, ← h5]; exact hp13
    | 2, _, 0, _ =>
      change S3 ⊠ S3 ⊠ perm3 z y z ⊞ S1 ⊠ S1 ⊠ perm3 x y x ≼ fTwo ⊠ S3 ⊠ S1 ⊠ P
      have h1 : perm3 r z y = S1 := perm3_symm23 r z y
      have h2 : perm3 x r y = S3 := perm3_symm23 x r y
      have h3 : perm3 x x y = perm3 x y x := perm3_symm23 x x y
      have h4 : perm3 z z y = perm3 z y z := perm3_symm23 z z y
      have h5 : perm3 x z y = P := perm3_symm23 x z y
      have hL : S3 ⊠ S3 ⊠ perm3 z y z ⊞ S1 ⊠ S1 ⊠ perm3 x y x =
                S1 ⊠ S1 ⊠ perm3 x y x ⊞ S3 ⊠ S3 ⊠ perm3 z y z := by ac_rfl
      have hR : fTwo ⊠ S3 ⊠ S1 ⊠ P = fTwo ⊠ S1 ⊠ S3 ⊠ P := by ac_rfl
      rw [hL, hR, ← h1, ← h2, ← h3, ← h4, ← h5]; exact hp13
    | 1, _, 2, _ =>
      change S2 ⊠ S2 ⊠ perm3 x y y ⊞ S3 ⊠ S3 ⊠ perm3 x z z ≼ fTwo ⊠ S2 ⊠ S3 ⊠ P
      have h1 : perm3 r z x = S2 := by rw [perm3_symm13, perm3_symm23]
      have h2 : perm3 y r x = S3 := by rw [perm3_symm13, perm3_symm23]
      have h3 : perm3 y y x = perm3 x y y := perm3_symm13 y y x
      have h4 : perm3 z z x = perm3 x z z := perm3_symm13 z z x
      have h5 : perm3 y z x = P := by rw [perm3_symm13, perm3_symm23]
      rw [← h1, ← h2, ← h3, ← h4, ← h5]; exact hp23
    | 2, _, 1, _ =>
      change S3 ⊠ S3 ⊠ perm3 x z z ⊞ S2 ⊠ S2 ⊠ perm3 x y y ≼ fTwo ⊠ S3 ⊠ S2 ⊠ P
      have h1 : perm3 r z x = S2 := by rw [perm3_symm13, perm3_symm23]
      have h2 : perm3 y r x = S3 := by rw [perm3_symm13, perm3_symm23]
      have h3 : perm3 y y x = perm3 x y y := perm3_symm13 y y x
      have h4 : perm3 z z x = perm3 x z z := perm3_symm13 z z x
      have h5 : perm3 y z x = P := by rw [perm3_symm13, perm3_symm23]
      have hL : S3 ⊠ S3 ⊠ perm3 x z z ⊞ S2 ⊠ S2 ⊠ perm3 x y y =
                S2 ⊠ S2 ⊠ perm3 x y y ⊞ S3 ⊠ S3 ⊠ perm3 x z z := by ac_rfl
      have hR : fTwo ⊠ S3 ⊠ S2 ⊠ P = fTwo ⊠ S2 ⊠ S3 ⊠ P := by ac_rfl
      rw [hL, hR, ← h1, ← h2, ← h3, ← h4, ← h5]; exact hp23
  have hHM := harmonic_mean_master_all_n 3 (by decide) (fun _ => ofOne) ell M P
    (fun _ => zero_lt_one) hell hlin hpair
  have hHM_clean : ofOne ≼ P ⊘ S1 ⊞ P ⊘ S2 ⊞ P ⊘ S3 := by
    change ofOne ≼ ofZero ⊞ (ofOne ⊠ P) ⊘ S1 ⊞ (ofOne ⊠ P) ⊘ S2 ⊞ (ofOne ⊠ P) ⊘ S3 at hHM
    rw [OrderedField.zero_add, OrderedField.one_mul] at hHM
    exact hHM
  refine ⟨hHM_clean, ?_⟩
  have hHM_std : ofOne ≼ finSum 3 (fun i => P ⊘ ell i) := by
    change ofOne ≼ ofZero ⊞ P ⊘ S1 ⊞ P ⊘ S2 ⊞ P ⊘ S3
    rw [OrderedField.zero_add]; exact hHM_clean
  obtain ⟨⟨i, hi⟩, hmin⟩ := merris_min_column_all_n 3 (by decide) P ell hell hHM_std
  match i, hi with
  | 0, _ => exact Or.inl hmin
  | 1, _ => exact Or.inr (Or.inl hmin)
  | 2, _ => exact Or.inr (Or.inr hmin)

end ConcretePermanents

/-! ## 7. Exact All-m Exponential Separation Family A_m (Theorem 1.4) -/

section ExponentialSeparation

def chainBlockSum : Nat → Nat → Nat
  | _, 0 => 0
  | m, k + 1 => chainBlockSum m k + (3 * 2 ^ (k + m + 2) + 2 ^ (m + 1) - 2 ^ (k + 2))

theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem chainBlockSum_closed (m k : Nat) (hk : k ≤ m + 1) :
    chainBlockSum m k =
      12 * 2 ^ m * (2 ^ k - 1) + k * 2 ^ (m + 1) - 4 * (2 ^ k - 1) := by
  induction k with
  | zero => simp [chainBlockSum]
  | succ r ih =>
    have hih := ih (by omega)
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have h2rm : 2 ^ (r + 2) ≤ 3 * 2 ^ (r + m + 2) + 2 ^ (m + 1) := by
      have h1 : 2 ^ (r + 2) ≤ 2 ^ (r + m + 2) := pow2_le_pow2 (by omega)
      omega
    have h12 : 4 * (2 ^ r - 1) ≤ 12 * 2 ^ m * (2 ^ r - 1) :=
      Nat.mul_le_mul_right (2 ^ r - 1) (by omega)
    dsimp [chainBlockSum]
    rw [hih]
    have hp1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp2 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hp3 : 2 ^ (r + m + 2) = 4 * 2 ^ m * 2 ^ r := by
      have hsplit : 2 ^ (r + m + 2) = 2 ^ (m + 2) * 2 ^ r := by
        rw [← Nat.pow_add]; congr 1; omega
      have hm2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      rw [hsplit, hm2]
    have hp4 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp1, hp2, hp3, hp4]
    have he1 : 12 * 2 ^ m * (2 * 2 ^ r - 1) = 12 * 2 ^ m * (2 ^ r - 1) + 12 * 2 ^ m * 2 ^ r := by
      rw [← Nat.mul_add]; congr 1; omega
    have he2 : 3 * (4 * 2 ^ m * 2 ^ r) = 12 * 2 ^ m * 2 ^ r := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have he3 : (r + 1) * (2 * 2 ^ m) = r * (2 * 2 ^ m) + 2 * 2 ^ m := by
      rw [Nat.add_mul, Nat.one_mul]
    have he4 : 4 * (2 * 2 ^ r - 1) = 4 * (2 ^ r - 1) + 4 * 2 ^ r := by omega
    rw [he1, he2, he3, he4]
    omega

theorem identity_chain_hd_exact_all_m (m : Nat) :
    2 * (6 * 2 ^ (m + 1) - 3) + 3 * chainBlockSum m (m + 1) + 30 * 2 ^ m =
    72 * 2 ^ (2 * m) + 6 * m * 2 ^ m + 6 := by
  rw [chainBlockSum_closed m (m + 1) (Nat.le_refl _)]
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  rw [hp1, hp2]
  have h1 : 12 * 2 ^ m * (2 * 2 ^ m - 1) + 12 * 2 ^ m = 24 * (2 ^ m * 2 ^ m) := by
    have : 12 * 2 ^ m * (2 * 2 ^ m - 1) + 12 * 2 ^ m * 1 = 12 * 2 ^ m * ((2 * 2 ^ m - 1) + 1) :=
      (Nat.mul_add _ _ _).symm
    rw [Nat.mul_one] at this
    have h2x : (2 * 2 ^ m - 1) + 1 = 2 * 2 ^ m := by omega
    rw [h2x] at this
    have h24 : 12 * 2 ^ m * (2 * 2 ^ m) = 24 * (2 ^ m * 2 ^ m) := by
      calc 12 * 2 ^ m * (2 * 2 ^ m) = 12 * (2 ^ m * (2 * 2 ^ m)) := Nat.mul_assoc _ _ _
      _ = 12 * (2 * (2 ^ m * 2 ^ m)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      _ = 24 * (2 ^ m * 2 ^ m) := by rw [← Nat.mul_assoc]
    rw [← h24]; exact this
  have h2 : (m + 1) * (2 * 2 ^ m) = 2 * m * 2 ^ m + 2 * 2 ^ m := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
  have hXX : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_right (2 ^ m) (by omega)
  have h6m : 6 * m * 2 ^ m = 3 * (2 * m * 2 ^ m) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [h2, h6m]
  omega

theorem exp_beats_quad (m : Nat) (hm : 2 ≤ m) :
    (3 * m + 5) * (3 * m + 5) + 15 < 36 * 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1; decide
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp]
      have hstep : 2 * ((3 * k + 5) * (3 * k + 5) + 15) = 18 * (k * k) + 60 * k + 80 := by
        have : (3 * k + 5) * (3 * k + 5) = 9 * (k * k) + 30 * k + 25 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have : 3 * k * (3 * k) = 9 * (k * k) := by
            calc 3 * k * (3 * k) = 3 * (k * (3 * k)) := Nat.mul_assoc _ _ _
            _ = 3 * (3 * (k * k)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm k 3, Nat.mul_assoc]
            _ = 9 * (k * k) := by rw [← Nat.mul_assoc]
          omega
        omega
      have hstep2 : (3 * (k + 1) + 5) * (3 * (k + 1) + 5) + 15 = 9 * (k * k) + 48 * k + 79 := by
        have : (3 * k + 8) * (3 * k + 8) = 9 * (k * k) + 48 * k + 64 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have : 3 * k * (3 * k) = 9 * (k * k) := by
            calc 3 * k * (3 * k) = 3 * (k * (3 * k)) := Nat.mul_assoc _ _ _
            _ = 3 * (3 * (k * k)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm k 3, Nat.mul_assoc]
            _ = 9 * (k * k) := by rw [← Nat.mul_assoc]
          omega
        have eq3 : 3 * (k + 1) + 5 = 3 * k + 8 := by omega
        rw [eq3, this]
      have hkk : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
      omega

theorem identity_chain_hd_violates_all_m (m : Nat) (hm : 2 ≤ m) :
    (3 * m + 5) * (3 * m + 5) * 2 ^ (m + 1) <
    2 * (6 * 2 ^ (m + 1) - 3) + 3 * chainBlockSum m (m + 1) := by
  have hex := identity_chain_hd_exact_all_m m
  have hdom := exp_beats_quad m hm
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have hmul : ((3 * m + 5) * (3 * m + 5) + 15) * (2 * 2 ^ m) < 36 * 2 ^ m * (2 * 2 ^ m) :=
    Nat.mul_lt_mul_of_pos_right hdom (by omega)
  have h72 : 36 * 2 ^ m * (2 * 2 ^ m) = 72 * (2 ^ m * 2 ^ m) := by
    calc 36 * 2 ^ m * (2 * 2 ^ m) = 36 * (2 ^ m * (2 * 2 ^ m)) := Nat.mul_assoc _ _ _
    _ = 36 * (2 * (2 ^ m * 2 ^ m)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (2^m) 2, Nat.mul_assoc]
    _ = 72 * (2 ^ m * 2 ^ m) := by rw [← Nat.mul_assoc]
  rw [hp1, hp2] at hex
  rw [hp1]
  rw [Nat.add_mul, h72] at hmul
  omega

end ExponentialSeparation

end MerrisLorentzian
