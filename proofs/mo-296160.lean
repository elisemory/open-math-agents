import OMAStatements.S_mo_296160

-- Problem: Does this follow from a version of the Strong Approximation Theorem?
-- Upstream: formal-conjectures statements/mo-296160.lean:0 (declaration OMA.S_mo_296160.main)
-- Credit: @elisemory (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_296160

open Polynomial
open OMA.S_mo_296160

/-! ### Section 1: Characteristic-2 & tiny finite-type helpers -/

section CharTwoHelpers

variable {R : Type*} [CommRing R]

lemma char2_neg_eq (h2 : (2 : R) = 0) (r : R) : -r = r := by
  have : r + r = 0 := by rw [← two_mul, h2, zero_mul]
  exact neg_eq_of_add_eq_zero_right this

lemma char2_sub_eq_add (h2 : (2 : R) = 0) (a b : R) : a - b = a + b := by
  rw [sub_eq_add_neg, char2_neg_eq h2]

lemma char2_add_self (h2 : (2 : R) = 0) (a : R) : a + a = 0 := by
  rw [← two_mul, h2, zero_mul]

lemma char2_add_sq (h2 : (2 : R) = 0) (a b : R) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have : (a + b) ^ 2 = a ^ 2 + (2 : R) * (a * b) + b ^ 2 := by ring
  rw [this, h2, zero_mul, add_zero]

lemma char2_add_pow_two_pow (h2 : (2 : R) = 0) (k : ℕ) (a b : R) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, char2_add_sq h2, ← pow_mul, ← pow_mul, ← pow_succ]

lemma char2_sub_pow_two_pow (h2 : (2 : R) = 0) (k : ℕ) (a b : R) :
    (a - b) ^ (2 ^ k) = a ^ (2 ^ k) - b ^ (2 ^ k) := by
  rw [char2_sub_eq_add h2, char2_sub_eq_add h2, char2_add_pow_two_pow h2]

lemma P_two_eq_zero : (2 : P) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat Polynomial.C 2, h, map_zero]

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

end CharTwoHelpers

/-! ### Section 2: Quaternion order `Quat x` over any `CommRing` -/

structure Quat {R : Type*} (x : R) where
  a : R
  b : R
  c : R
  d : R

namespace Quat

lemma ext {R : Type*} {x : R} {p q : Quat x} (ha : p.a = q.a) (hb : p.b = q.b)
    (hc : p.c = q.c) (hd : p.d = q.d) : p = q := by
  cases p; cases q; congr

section RingInst

variable {R : Type*} [CommRing R] {x : R}

instance : Zero (Quat x) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Quat x) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Quat x) := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩⟩
instance : Neg (Quat x) := ⟨fun p => ⟨-p.a, -p.b, -p.c, -p.d⟩⟩
instance : Sub (Quat x) := ⟨fun p q => ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d⟩⟩

instance : Mul (Quat x) := ⟨fun p q =>
  ⟨p.a * q.a - p.b * q.b + x * (p.c * q.c - p.c * q.d + p.d * q.d),
   p.a * q.b + p.b * q.a - p.b * q.b + x * (p.d * q.c - p.c * q.d),
   p.a * q.c - p.b * q.d + p.c * q.a - p.c * q.b + p.d * q.b,
   p.a * q.d + p.b * q.c - p.b * q.d + p.d * q.a - p.c * q.b⟩⟩

@[simp] lemma zero_a : (0 : Quat x).a = 0 := rfl
@[simp] lemma zero_b : (0 : Quat x).b = 0 := rfl
@[simp] lemma zero_c : (0 : Quat x).c = 0 := rfl
@[simp] lemma zero_d : (0 : Quat x).d = 0 := rfl
@[simp] lemma one_a : (1 : Quat x).a = 1 := rfl
@[simp] lemma one_b : (1 : Quat x).b = 0 := rfl
@[simp] lemma one_c : (1 : Quat x).c = 0 := rfl
@[simp] lemma one_d : (1 : Quat x).d = 0 := rfl
@[simp] lemma add_a (p q : Quat x) : (p + q).a = p.a + q.a := rfl
@[simp] lemma add_b (p q : Quat x) : (p + q).b = p.b + q.b := rfl
@[simp] lemma add_c (p q : Quat x) : (p + q).c = p.c + q.c := rfl
@[simp] lemma add_d (p q : Quat x) : (p + q).d = p.d + q.d := rfl
@[simp] lemma neg_a (p : Quat x) : (-p).a = -p.a := rfl
@[simp] lemma neg_b (p : Quat x) : (-p).b = -p.b := rfl
@[simp] lemma neg_c (p : Quat x) : (-p).c = -p.c := rfl
@[simp] lemma neg_d (p : Quat x) : (-p).d = -p.d := rfl
@[simp] lemma sub_a (p q : Quat x) : (p - q).a = p.a - q.a := rfl
@[simp] lemma sub_b (p q : Quat x) : (p - q).b = p.b - q.b := rfl
@[simp] lemma sub_c (p q : Quat x) : (p - q).c = p.c - q.c := rfl
@[simp] lemma sub_d (p q : Quat x) : (p - q).d = p.d - q.d := rfl
@[simp] lemma mul_a (p q : Quat x) :
    (p * q).a = p.a * q.a - p.b * q.b + x * (p.c * q.c - p.c * q.d + p.d * q.d) := rfl
@[simp] lemma mul_b (p q : Quat x) :
    (p * q).b = p.a * q.b + p.b * q.a - p.b * q.b + x * (p.d * q.c - p.c * q.d) := rfl
@[simp] lemma mul_c (p q : Quat x) :
    (p * q).c = p.a * q.c - p.b * q.d + p.c * q.a - p.c * q.b + p.d * q.b := rfl
@[simp] lemma mul_d (p q : Quat x) :
    (p * q).d = p.a * q.d + p.b * q.c - p.b * q.d + p.d * q.a - p.c * q.b := rfl

instance : Ring (Quat x) where
  add := (· + ·)
  add_assoc a b c := by apply Quat.ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by apply Quat.ext <;> simp
  add_zero a := by apply Quat.ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg a b := by apply Quat.ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by apply Quat.ext <;> simp
  add_comm a b := by apply Quat.ext <;> simp [add_comm]
  mul := (· * ·)
  mul_assoc a b c := by apply Quat.ext <;> simp <;> ring
  one := 1
  one_mul a := by apply Quat.ext <;> simp
  mul_one a := by apply Quat.ext <;> simp
  left_distrib a b c := by apply Quat.ext <;> simp <;> ring
  right_distrib a b c := by apply Quat.ext <;> simp <;> ring
  zero_mul a := by apply Quat.ext <;> simp
  mul_zero a := by apply Quat.ext <;> simp

lemma scalar_pow (r : R) (k : ℕ) : (⟨r, 0, 0, 0⟩ : Quat x) ^ k = ⟨r ^ k, 0, 0, 0⟩ := by
  induction k with
  | zero => apply Quat.ext <;> simp
  | succ k ih => rw [pow_succ, ih, pow_succ]; apply Quat.ext <;> simp

def norm (q : Quat x) : R :=
  (q.a ^ 2 - q.a * q.b + q.b ^ 2) - x * (q.c ^ 2 - q.c * q.d + q.d ^ 2)

lemma norm_one : norm (1 : Quat x) = 1 := by simp [norm]

lemma norm_mul (p q : Quat x) : norm (p * q) = norm p * norm q := by
  simp only [norm, mul_a, mul_b, mul_c, mul_d]
  ring

lemma norm_pow (p : Quat x) (n : ℕ) : norm (p ^ n) = (norm p) ^ n := by
  induction n with
  | zero => simp [norm_one]
  | succ n ih => rw [pow_succ, pow_succ, norm_mul, ih]

def map {S : Type*} [CommRing S] (f : R →+* S) (x : R) : Quat x →+* Quat (f x) where
  toFun q := ⟨f q.a, f q.b, f q.c, f q.d⟩
  map_one' := by apply Quat.ext <;> simp
  map_mul' p q := by apply Quat.ext <;> simp
  map_zero' := by apply Quat.ext <;> simp
  map_add' p q := by apply Quat.ext <;> simp

@[simp] lemma map_a {S : Type*} [CommRing S] (f : R →+* S) (q : Quat x) :
    (map f x q).a = f q.a := rfl
@[simp] lemma map_b {S : Type*} [CommRing S] (f : R →+* S) (q : Quat x) :
    (map f x q).b = f q.b := rfl
@[simp] lemma map_c {S : Type*} [CommRing S] (f : R →+* S) (q : Quat x) :
    (map f x q).c = f q.c := rfl
@[simp] lemma map_d {S : Type*} [CommRing S] (f : R →+* S) (q : Quat x) :
    (map f x q).d = f q.d := rfl

lemma norm_map {S : Type*} [CommRing S] (f : R →+* S) (q : Quat x) :
    norm (map f x q) = f (norm q) := by simp [norm]

def toMatrix (w : R) (hw : w ^ 2 + w + 1 = 0) : Quat x →+* Matrix (Fin 2) (Fin 2) R where
  toFun q := !![q.a + q.b * w, q.c + q.d * w;
                x * (q.c + q.d * (-1 - w)), q.a + q.b * (-1 - w)]
  map_one' := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
  map_zero' := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
  map_add' p q := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp <;> ring
  map_mul' p q := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-p.b * q.b + x * p.d * q.d) * hw
    · linear_combination (-p.b * q.d + q.b * p.d) * hw
    · linear_combination x * (-p.b * q.d + q.b * p.d) * hw
    · linear_combination (-p.b * q.b + x * p.d * q.d) * hw

lemma det_toMatrix (w : R) (hw : w ^ 2 + w + 1 = 0) (q : Quat x) :
    (toMatrix (x := x) w hw q).det = norm q := by
  simp only [toMatrix, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.det_fin_two_of, norm]
  linear_combination (-(q.b ^ 2) + x * q.d ^ 2) * hw

lemma toMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (w : R) (hw : w ^ 2 + w + 1 = 0)
    (q : Quat x) :
    f.mapMatrix (toMatrix (x := x) w hw q) =
      toMatrix (x := f x) (f w)
        (by rw [← map_pow f, ← map_add f, ← map_one f, ← map_add f, hw, map_zero f])
        (map f x q) := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [toMatrix]

def ofMatrix (w x_inv : R) (M : Matrix (Fin 2) (Fin 2) R) : Quat x :=
  let b := M 0 0 + M 1 1
  let a := M 0 0 + b * w
  let d := M 0 1 + x_inv * M 1 0
  let c := M 0 1 + d * w
  ⟨a, b, c, d⟩

lemma ofMatrix_toMatrix (h2 : (2 : R) = 0) (w x_inv : R) (hw : w ^ 2 + w + 1 = 0)
    (hx : x_inv * x = 1) (q : Quat x) :
    ofMatrix (x := x) w x_inv (toMatrix (x := x) w hw q) = q := by
  have hneg : ∀ r : R, -r = r := char2_neg_eq h2
  have hsub : ∀ r s : R, r - s = r + s := char2_sub_eq_add h2
  apply Quat.ext <;> simp [toMatrix, ofMatrix, hsub, hneg]
  · linear_combination (q.a * w + q.b * w + q.b * w ^ 2) * h2
  · linear_combination (q.a + q.b * w) * h2
  · have h1 : x_inv * (x * (q.c + q.d * (1 + w))) = q.c + q.d * (1 + w) := by
      rw [← mul_assoc, hx, one_mul]
    rw [h1]
    linear_combination (q.c * w + q.d * w + q.d * w ^ 2) * h2
  · have h1 : x_inv * (x * (q.c + q.d * (1 + w))) = q.c + q.d * (1 + w) := by
      rw [← mul_assoc, hx, one_mul]
    rw [h1]
    linear_combination (q.c + q.d * w) * h2

lemma toMatrix_injective (h2 : (2 : R) = 0) (w x_inv : R) (hw : w ^ 2 + w + 1 = 0)
    (hx : x_inv * x = 1) : Function.Injective (toMatrix (x := x) w hw) :=
  fun p q h => by
    have := congrArg (ofMatrix (x := x) w x_inv) h
    rwa [ofMatrix_toMatrix h2 w x_inv hw hx, ofMatrix_toMatrix h2 w x_inv hw hx] at this

lemma toMatrix_offdiag_ne_zero_of_c_ne_zero (h2 : (2 : R) = 0) (w x_inv : R)
    (hw : w ^ 2 + w + 1 = 0) (hx : x_inv * x = 1) (q : Quat x) (hc : q.c ≠ 0) :
    toMatrix (x := x) w hw q 0 1 ≠ 0 ∨ toMatrix (x := x) w hw q 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h01, h10⟩
  have hneg : ∀ r : R, -r = r := char2_neg_eq h2
  have hsub : ∀ r s : R, r - s = r + s := char2_sub_eq_add h2
  have e1 : q.c + q.d * w = 0 := by simpa [toMatrix] using h01
  have e2 : q.c + q.d * (1 + w) = 0 := by
    have : x * (q.c + q.d * (1 + w)) = 0 := by simpa [toMatrix, hsub, hneg] using h10
    calc q.c + q.d * (1 + w) = x_inv * (x * (q.c + q.d * (1 + w))) := by
          rw [← mul_assoc, hx, one_mul]
      _ = 0 := by rw [this, mul_zero]
  have hd : q.d = 0 := by linear_combination e2 - e1
  have hc0 : q.c = 0 := by rw [hd, zero_mul, add_zero] at e1; exact e1
  exact hc hc0

end RingInst

end Quat

/-! ### Section 3: Global monoid `Lambda` in `Quat (X : P)` -/

abbrev QGlobal := Quat (Polynomial.X : P)

lemma QGlobal_norm_eq_Q (q : QGlobal) : Quat.norm q = Q q.a q.b q.c q.d := by
  simp [Quat.norm, Q, char2_sub_eq_add P_two_eq_zero]

noncomputable def g0 : QGlobal := ⟨1, 0, 1, 0⟩
noncomputable def g1 : QGlobal := ⟨1, 0, 0, 1⟩
noncomputable def g2 : QGlobal := ⟨1, 0, 1, 1⟩

noncomputable def Lambda : Submonoid QGlobal := Submonoid.closure ({g0, g1, g2} : Set QGlobal)

lemma g0_mem : g0 ∈ Lambda := Submonoid.subset_closure (by simp)
lemma g1_mem : g1 ∈ Lambda := Submonoid.subset_closure (by simp)
lemma g2_mem : g2 ∈ Lambda := Submonoid.subset_closure (by simp)

lemma norm_g0 : Quat.norm g0 = X + 1 := by
  rw [QGlobal_norm_eq_Q]; simp [g0, Q]; ring

lemma norm_g1 : Quat.norm g1 = X + 1 := by
  rw [QGlobal_norm_eq_Q]; simp [g1, Q]; ring

lemma norm_g2 : Quat.norm g2 = X + 1 := by
  rw [QGlobal_norm_eq_Q]; simp [g2, Q]; linear_combination X * P_two_eq_zero

lemma g0_sq : g0 ^ 2 = ⟨X + 1, 0, 0, 0⟩ := by
  rw [sq]; apply Quat.ext <;> simp [g0]
  · ring
  · linear_combination P_two_eq_zero

lemma g1_sq : g1 ^ 2 = ⟨X + 1, 0, 0, 0⟩ := by
  rw [sq]; apply Quat.ext <;> simp [g1]
  · ring
  · linear_combination P_two_eq_zero

lemma g2_sq : g2 ^ 2 = ⟨X + 1, 0, 0, 0⟩ := by
  rw [sq]; apply Quat.ext <;> simp [g2]
  · ring
  · linear_combination P_two_eq_zero
  · linear_combination P_two_eq_zero

lemma lambda_props {q : QGlobal} (hq : q ∈ Lambda) :
    (∃ r : ℕ, Q q.a q.b q.c q.d = (X + 1) ^ r) ∧ X ∣ q.a - 1 ∧ X ∣ q.b := by
  let S : Submonoid QGlobal :=
    { carrier := {q | (∃ r : ℕ, Q q.a q.b q.c q.d = (X + 1) ^ r) ∧ X ∣ q.a - 1 ∧ X ∣ q.b}
      one_mem' := by
        refine ⟨⟨0, by rw [← QGlobal_norm_eq_Q, Quat.norm_one, pow_zero]⟩, ?_, ?_⟩ <;> simp
      mul_mem' := by
        rintro p q ⟨⟨r1, hr1⟩, ha1, hb1⟩ ⟨⟨r2, hr2⟩, ha2, hb2⟩
        refine ⟨⟨r1 + r2, ?_⟩, ?_, ?_⟩
        · rw [← QGlobal_norm_eq_Q, Quat.norm_mul, QGlobal_norm_eq_Q, QGlobal_norm_eq_Q, hr1, hr2,
            pow_add]
        · rcases ha1 with ⟨u1, hu1⟩
          rcases ha2 with ⟨u2, hu2⟩
          rcases hb1 with ⟨v1, hv1⟩
          rcases hb2 with ⟨v2, hv2⟩
          have hpa : p.a = 1 + X * u1 := eq_add_of_sub_eq' hu1
          have hqa : q.a = 1 + X * u2 := eq_add_of_sub_eq' hu2
          refine ⟨u1 + u2 + X * u1 * u2 - X * v1 * v2 + (p.c * q.c - p.c * q.d + p.d * q.d), ?_⟩
          simp only [Quat.mul_a, hpa, hqa, hv1, hv2]
          ring
        · rcases hb1 with ⟨v1, hv1⟩
          rcases hb2 with ⟨v2, hv2⟩
          refine ⟨p.a * v2 + v1 * q.a - X * v1 * v2 + (p.d * q.c - p.c * q.d), ?_⟩
          simp only [Quat.mul_b, hv1, hv2]
          ring }
  have hle : Lambda ≤ S := Submonoid.closure_le.mpr (by
    rintro x (rfl | rfl | rfl)
    · refine ⟨⟨1, by rw [← QGlobal_norm_eq_Q, norm_g0, pow_one]⟩, ?_, ?_⟩ <;> simp [g0]
    · refine ⟨⟨1, by rw [← QGlobal_norm_eq_Q, norm_g1, pow_one]⟩, ?_, ?_⟩ <;> simp [g1]
    · refine ⟨⟨1, by rw [← QGlobal_norm_eq_Q, norm_g2, pow_one]⟩, ?_, ?_⟩ <;> simp [g2])
  exact hle hq

/-! ### Section 4: Computable `List Bool` polynomial & quaternion arithmetic mod `X^d + m_lo` -/

noncomputable def toPoly : List Bool → P
  | [] => 0
  | b :: bs => (if b then 1 else 0) + X * toPoly bs

def pAdd : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => xor x y :: pAdd xs ys

lemma toPoly_pAdd (xs ys : List Bool) : toPoly (pAdd xs ys) = toPoly xs + toPoly ys := by
  induction xs generalizing ys with
  | nil => simp [pAdd, toPoly]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pAdd, toPoly]
    | cons y ys =>
      simp only [pAdd, toPoly, ih]
      cases x <;> cases y <;> simp
      · ring
      · ring
      · ring
      · linear_combination -P_two_eq_zero

lemma length_pAdd_le (xs ys : List Bool) : (pAdd xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [pAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pAdd]
    | cons y ys =>
      simp only [pAdd, List.length_cons]
      have := ih ys
      omega

def splitAtD : ℕ → List Bool → List Bool × Bool
  | 0, [] => ([], false)
  | 0, b :: _ => ([], b)
  | _ + 1, [] => ([], false)
  | d + 1, b :: bs =>
    let r := splitAtD d bs
    (b :: r.1, r.2)

lemma length_splitAtD (d : ℕ) (ys : List Bool) : (splitAtD d ys).1.length ≤ d := by
  induction d generalizing ys with
  | zero => cases ys <;> simp [splitAtD]
  | succ d ih =>
    cases ys with
    | nil => simp [splitAtD]
    | cons b bs =>
      simp only [splitAtD, List.length_cons]
      have := ih bs
      omega

lemma toPoly_splitAtD (d : ℕ) (ys : List Bool) (hy : ys.length ≤ d + 1) :
    toPoly ys = toPoly (splitAtD d ys).1 + (if (splitAtD d ys).2 then X ^ d else 0) := by
  induction d generalizing ys with
  | zero =>
    cases ys with
    | nil => simp [splitAtD, toPoly]
    | cons b bs =>
      cases bs with
      | nil => simp [splitAtD, toPoly]
      | cons _ _ => simp at hy
  | succ d ih =>
    cases ys with
    | nil => simp [splitAtD, toPoly]
    | cons b bs =>
      have hbs : bs.length ≤ d + 1 := by simp at hy; omega
      simp only [splitAtD, toPoly]
      rw [ih bs hbs]
      by_cases hsp : (splitAtD d bs).2 = true
      · simp [hsp, pow_succ']; ring
      · simp [hsp]

def pShift (d : ℕ) (m_lo : List Bool) (xs : List Bool) : List Bool :=
  let r := splitAtD d (false :: xs)
  if r.2 then pAdd r.1 m_lo else r.1

lemma length_pShift (d : ℕ) (m_lo xs : List Bool) (hm : m_lo.length ≤ d) :
    (pShift d m_lo xs).length ≤ d := by
  simp only [pShift]
  split
  · have h1 := length_splitAtD d (false :: xs)
    have h2 := length_pAdd_le (splitAtD d (false :: xs)).1 m_lo
    omega
  · exact length_splitAtD d (false :: xs)

lemma dvd_toPoly_pShift (d : ℕ) (m_lo xs : List Bool) (hxs : xs.length ≤ d) :
    (X ^ d + toPoly m_lo) ∣ toPoly (pShift d m_lo xs) - X * toPoly xs := by
  have hlen : (false :: xs).length ≤ d + 1 := by simp; omega
  have hsp := toPoly_splitAtD d (false :: xs) hlen
  have hfalse : toPoly (false :: xs) = X * toPoly xs := by simp [toPoly]
  rw [hfalse] at hsp
  simp only [pShift]
  cases hb : (splitAtD d (false :: xs)).2
  · rw [hb] at hsp
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsp ⊢
    rw [hsp, sub_self]
    exact dvd_zero _
  · rw [hb] at hsp
    simp only [↓reduceIte] at hsp ⊢
    rw [toPoly_pAdd, hsp]
    refine ⟨1, ?_⟩
    rw [mul_one]
    linear_combination -X ^ d * P_two_eq_zero

def pMulMod (d : ℕ) (m_lo : List Bool) : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: bs, ys =>
    let rest := pShift d m_lo (pMulMod d m_lo bs ys)
    if b then pAdd ys rest else rest

lemma length_pMulMod (d : ℕ) (m_lo xs ys : List Bool) (hm : m_lo.length ≤ d)
    (hy : ys.length ≤ d) : (pMulMod d m_lo xs ys).length ≤ d := by
  induction xs with
  | nil => simp [pMulMod]
  | cons b bs ih =>
    simp only [pMulMod]
    have hs := length_pShift d m_lo (pMulMod d m_lo bs ys) hm
    cases b
    · simpa using hs
    · simp only [↓reduceIte]
      have ha := length_pAdd_le ys (pShift d m_lo (pMulMod d m_lo bs ys))
      omega

lemma dvd_toPoly_pMulMod (d : ℕ) (m_lo xs ys : List Bool) (hm : m_lo.length ≤ d)
    (hy : ys.length ≤ d) :
    (X ^ d + toPoly m_lo) ∣ toPoly (pMulMod d m_lo xs ys) - toPoly xs * toPoly ys := by
  induction xs with
  | nil => simp [pMulMod, toPoly]
  | cons b bs ih =>
    simp only [pMulMod, toPoly]
    have hlen : (pMulMod d m_lo bs ys).length ≤ d := length_pMulMod d m_lo bs ys hm hy
    have hs := dvd_toPoly_pShift d m_lo (pMulMod d m_lo bs ys) hlen
    have hmul : (X ^ d + toPoly m_lo) ∣
        X * (toPoly (pMulMod d m_lo bs ys) - toPoly bs * toPoly ys) :=
      dvd_mul_of_dvd_right ih X
    have hcomb : (X ^ d + toPoly m_lo) ∣
        toPoly (pShift d m_lo (pMulMod d m_lo bs ys)) - X * toPoly bs * toPoly ys := by
      have heq : toPoly (pShift d m_lo (pMulMod d m_lo bs ys)) - X * toPoly bs * toPoly ys =
          (toPoly (pShift d m_lo (pMulMod d m_lo bs ys)) - X * toPoly (pMulMod d m_lo bs ys)) +
          X * (toPoly (pMulMod d m_lo bs ys) - toPoly bs * toPoly ys) := by ring
      rw [heq]
      exact dvd_add hs hmul
    cases b
    · simpa using hcomb
    · simp only [↓reduceIte, toPoly_pAdd]
      convert hcomb using 1
      ring

lemma toPoly_ne_zero_of_any (xs : List Bool) (h : xs.any id = true) : toPoly xs ≠ 0 := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    simp only [toPoly]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hbs : bs.any id = true := by simpa using h
      exact mul_ne_zero Polynomial.X_ne_zero (ih hbs)
    · simp only [↓reduceIte]
      intro h0
      have hev := congrArg (Polynomial.eval 0) h0
      simp at hev

lemma degree_toPoly_lt (xs : List Bool) : (toPoly xs).degree < xs.length := by
  induction xs with
  | nil => simp [toPoly]
  | cons b bs ih =>
    simp only [toPoly, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · cases b
      · simp
      · simp only [↓reduceIte, Polynomial.degree_one]
        exact WithBot.coe_lt_coe.mpr (Nat.succ_pos _)
    · calc (X * toPoly bs).degree
          ≤ X.degree + (toPoly bs).degree := Polynomial.degree_mul_le _ _
        _ = 1 + (toPoly bs).degree := by rw [Polynomial.degree_X]
        _ < 1 + (bs.length : WithBot ℕ) := WithBot.add_lt_add_left (by simp) ih
        _ = (bs.length : WithBot ℕ) + 1 := add_comm _ _

lemma not_dvd_toPoly_of_any (h : P) (d : ℕ) (hd : h.degree = d) (xs : List Bool)
    (hlen : xs.length ≤ d) (hany : xs.any id = true) : ¬ h ∣ toPoly xs := by
  intro ⟨q, hq⟩
  have hne : toPoly xs ≠ 0 := toPoly_ne_zero_of_any xs hany
  have hqne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hne hq
  have hlt : (toPoly xs).degree < d := lt_of_lt_of_le (degree_toPoly_lt xs) (by exact_mod_cast hlen)
  have hge : (d : WithBot ℕ) ≤ (toPoly xs).degree := by
    rw [hq, Polynomial.degree_mul, hd]
    have hq0 : (0 : WithBot ℕ) ≤ q.degree := Polynomial.zero_le_degree_iff.mpr hqne
    calc (d : WithBot ℕ) = (d : WithBot ℕ) + 0 := (add_zero _).symm
      _ ≤ (d : WithBot ℕ) + q.degree := by gcongr
  exact not_lt_of_ge hge hlt

structure QuatL where
  a : List Bool
  b : List Bool
  c : List Bool
  d : List Bool
  deriving DecidableEq

def qOneL : QuatL := ⟨[true], [], [], []⟩
def g0L : QuatL := ⟨[true], [], [true], []⟩
def g1L : QuatL := ⟨[true], [], [], [true]⟩
def g2L : QuatL := ⟨[true], [], [true], [true]⟩

def QuatL.lenLe (q : QuatL) (d : ℕ) : Prop :=
  q.a.length ≤ d ∧ q.b.length ≤ d ∧ q.c.length ≤ d ∧ q.d.length ≤ d

noncomputable def QuatL.toQGlobal (q : QuatL) : QGlobal :=
  ⟨toPoly q.a, toPoly q.b, toPoly q.c, toPoly q.d⟩

def qMulMod (d : ℕ) (m_lo : List Bool) (p q : QuatL) : QuatL :=
  let M := pMulMod d m_lo
  let A := pAdd
  let c1c2 := M p.c q.c
  let c1d2 := M p.c q.d
  let d1c2 := M p.d q.c
  let d1d2 := M p.d q.d
  let a := A (A (M p.a q.a) (M p.b q.b)) (pShift d m_lo (A (A c1c2 c1d2) d1d2))
  let b := A (A (A (M p.a q.b) (M p.b q.a)) (M p.b q.b)) (pShift d m_lo (A d1c2 c1d2))
  let c := A (A (A (A (M p.a q.c) (M p.b q.d)) (M p.c q.a)) (M p.c q.b)) (M p.d q.b)
  let e := A (A (A (A (M p.a q.d) (M p.b q.c)) (M p.b q.d)) (M p.d q.a)) (M p.c q.b)
  ⟨a, b, c, e⟩

lemma qMulMod_lenLe (d : ℕ) (m_lo : List Bool) (p q : QuatL) (hm : m_lo.length ≤ d)
    (hp : p.lenLe d) (hq : q.lenLe d) : (qMulMod d m_lo p q).lenLe d := by
  have hM : ∀ u v, u.length ≤ d → v.length ≤ d → (pMulMod d m_lo u v).length ≤ d :=
    fun u v _ hv => length_pMulMod d m_lo u v hm hv
  have hS : ∀ u, (pShift d m_lo u).length ≤ d := fun u => length_pShift d m_lo u hm
  have hA : ∀ u v, u.length ≤ d → v.length ≤ d → (pAdd u v).length ≤ d := fun u v hu hv =>
    le_trans (length_pAdd_le u v) (max_le hu hv)
  rcases hp with ⟨hpa, hpb, hpc, hpd⟩
  rcases hq with ⟨hqa, hqb, hqc, hqd⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [qMulMod]
  · exact hA _ _ (hA _ _ (hM _ _ hpa hqa) (hM _ _ hpb hqb)) (hS _)
  · exact hA _ _ (hA _ _ (hA _ _ (hM _ _ hpa hqb) (hM _ _ hpb hqa)) (hM _ _ hpb hqb)) (hS _)
  · exact hA _ _ (hA _ _ (hA _ _ (hA _ _ (hM _ _ hpa hqc) (hM _ _ hpb hqd))
      (hM _ _ hpc hqa)) (hM _ _ hpc hqb)) (hM _ _ hpd hqb)
  · exact hA _ _ (hA _ _ (hA _ _ (hA _ _ (hM _ _ hpa hqd) (hM _ _ hpb hqc))
      (hM _ _ hpb hqd)) (hM _ _ hpd hqa)) (hM _ _ hpc hqb)

lemma qMulMod_map_eq (d : ℕ) (m_lo : List Bool) (h_mod : P)
    (hh : h_mod = X ^ d + toPoly m_lo) (hm : m_lo.length ≤ d)
    (p q : QuatL) (hp : p.lenLe d) (hq : q.lenLe d) :
    let π := Ideal.Quotient.mk (Ideal.span ({h_mod} : Set P))
    Quat.map π X (qMulMod d m_lo p q).toQGlobal =
      Quat.map π X p.toQGlobal * Quat.map π X q.toQGlobal := by
  intro π
  have hM : ∀ u v, v.length ≤ d → π (toPoly (pMulMod d m_lo u v)) = π (toPoly u) * π (toPoly v) := by
    intro u v hv
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, hh]
    exact dvd_toPoly_pMulMod d m_lo u v hm hv
  have hS : ∀ u, u.length ≤ d → π (toPoly (pShift d m_lo u)) = π X * π (toPoly u) := by
    intro u hu
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, hh]
    exact dvd_toPoly_pShift d m_lo u hu
  have hlenM : ∀ u v, v.length ≤ d → (pMulMod d m_lo u v).length ≤ d :=
    fun u v hv => length_pMulMod d m_lo u v hm hv
  have hlenA : ∀ u v, u.length ≤ d → v.length ≤ d → (pAdd u v).length ≤ d := fun u v hu hv =>
    le_trans (length_pAdd_le u v) (max_le hu hv)
  have h2 : (2 : P ⧸ Ideal.span ({h_mod} : Set P)) = 0 := by
    rw [← map_ofNat π 2, P_two_eq_zero, map_zero]
  have hsub : ∀ r s : P ⧸ Ideal.span ({h_mod} : Set P), r - s = r + s := char2_sub_eq_add h2
  rcases hp with ⟨_, _, _, _⟩
  rcases hq with ⟨hqa, hqb, hqc, hqd⟩
  apply Quat.ext
  · simp only [Quat.mul_a, Quat.map_a, Quat.map_b, Quat.map_c, Quat.map_d,
      QuatL.toQGlobal, qMulMod, toPoly_pAdd, map_add]
    rw [hM _ _ hqa, hM _ _ hqb, hS _ (hlenA _ _ (hlenA _ _ (hlenM _ _ hqc) (hlenM _ _ hqd))
      (hlenM _ _ hqd))]
    simp only [toPoly_pAdd, map_add, hM _ _ hqc, hM _ _ hqd, hsub]
  · simp only [Quat.mul_b, Quat.map_a, Quat.map_b, Quat.map_c, Quat.map_d,
      QuatL.toQGlobal, qMulMod, toPoly_pAdd, map_add]
    rw [hM _ _ hqb, hM _ _ hqa, hM _ _ hqb, hS _ (hlenA _ _ (hlenM _ _ hqc) (hlenM _ _ hqd))]
    simp only [toPoly_pAdd, map_add, hM _ _ hqc, hM _ _ hqd, hsub]
  · simp only [Quat.mul_c, Quat.map_a, Quat.map_b, Quat.map_c, Quat.map_d,
      QuatL.toQGlobal, qMulMod, toPoly_pAdd, map_add]
    rw [hM _ _ hqc, hM _ _ hqd, hM _ _ hqa, hM _ _ hqb, hM _ _ hqb]
    simp only [hsub]
  · simp only [Quat.mul_d, Quat.map_a, Quat.map_b, Quat.map_c, Quat.map_d,
      QuatL.toQGlobal, qMulMod, toPoly_pAdd, map_add]
    rw [hM _ _ hqd, hM _ _ hqc, hM _ _ hqd, hM _ _ hqa, hM _ _ hqb]
    simp only [hsub]

def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

def qPowBits (d : ℕ) (m_lo : List Bool) (q : QuatL) : List Bool → QuatL
  | [] => qOneL
  | b :: bs =>
    let half := qPowBits d m_lo q bs
    let sq := qMulMod d m_lo half half
    if b then qMulMod d m_lo q sq else sq

lemma qPowBits_lenLe (d : ℕ) (m_lo : List Bool) (hd : 1 ≤ d) (hm : m_lo.length ≤ d)
    (q : QuatL) (hq : q.lenLe d) (bs : List Bool) : (qPowBits d m_lo q bs).lenLe d := by
  induction bs with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [qPowBits, qOneL]; omega
    · simp [qPowBits, qOneL]
    · simp [qPowBits, qOneL]
    · simp [qPowBits, qOneL]
  | cons b bs ih =>
    simp only [qPowBits]
    have hsq := qMulMod_lenLe d m_lo _ _ hm ih ih
    cases b
    · simpa using hsq
    · simpa using qMulMod_lenLe d m_lo q _ hm hq hsq

lemma qPowBits_map_eq (d : ℕ) (m_lo : List Bool) (h_mod : P) (hd : 1 ≤ d)
    (hh : h_mod = X ^ d + toPoly m_lo) (hm : m_lo.length ≤ d)
    (q : QuatL) (hq : q.lenLe d) (bs : List Bool) :
    let π := Ideal.Quotient.mk (Ideal.span ({h_mod} : Set P))
    Quat.map π X (qPowBits d m_lo q bs).toQGlobal = (Quat.map π X q.toQGlobal) ^ (bitsToNat bs) := by
  intro π
  induction bs with
  | nil =>
    apply Quat.ext <;> simp [qPowBits, bitsToNat, qOneL, QuatL.toQGlobal, toPoly]
  | cons b bs ih =>
    have hlen := qPowBits_lenLe d m_lo hd hm q hq bs
    have hsq_len := qMulMod_lenLe d m_lo _ _ hm hlen hlen
    have hsq_eq : Quat.map π X (qMulMod d m_lo (qPowBits d m_lo q bs) (qPowBits d m_lo q bs)).toQGlobal =
        (Quat.map π X q.toQGlobal) ^ (2 * bitsToNat bs) := by
      rw [qMulMod_map_eq d m_lo h_mod hh hm _ _ hlen hlen, ih, ← pow_add, two_mul]
    simp only [qPowBits, bitsToNat]
    cases b
    · simpa using hsq_eq
    · simp only [↓reduceIte]
      rw [qMulMod_map_eq d m_lo h_mod hh hm q _ hq hsq_len, hsq_eq, ← pow_succ', add_comm 1]

lemma toPoly_eq_zero_of_any_false (xs : List Bool) (h : xs.any id = false) : toPoly xs = 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.any_cons, id_eq, Bool.or_eq_false_iff] at h
    simp [toPoly, h.1, ih h.2]

def qIsOneL (q : QuatL) : Bool :=
  !(pAdd q.a [true]).any id && !q.b.any id && !q.c.any id && !q.d.any id

lemma toQGlobal_eq_one_of_qIsOneL (q : QuatL) (h : qIsOneL q = true) : q.toQGlobal = 1 := by
  simp only [qIsOneL, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  have ha0 : toPoly q.a + 1 = 0 := by
    have := toPoly_eq_zero_of_any_false _ ha
    rw [toPoly_pAdd] at this
    simpa [toPoly] using this
  have ha1 : toPoly q.a = 1 := by linear_combination ha0 - P_two_eq_zero
  apply Quat.ext
  · exact ha1
  · exact toPoly_eq_zero_of_any_false _ hb
  · exact toPoly_eq_zero_of_any_false _ hc
  · exact toPoly_eq_zero_of_any_false _ hd

noncomputable def genOfNat : ℕ → QGlobal
  | 0 => g0
  | 1 => g1
  | _ => g2

def genLOfNat : ℕ → QuatL
  | 0 => g0L
  | 1 => g1L
  | _ => g2L

lemma genOfNat_mem (i : ℕ) : genOfNat i ∈ Lambda := by
  cases i with
  | zero => exact g0_mem
  | succ i => cases i with
    | zero => exact g1_mem
    | succ _ => exact g2_mem

lemma genLOfNat_toQGlobal (i : ℕ) : (genLOfNat i).toQGlobal = genOfNat i := by
  cases i with
  | zero => apply Quat.ext <;> simp [genLOfNat, genOfNat, g0L, g0, QuatL.toQGlobal, toPoly]
  | succ i => cases i with
    | zero => apply Quat.ext <;> simp [genLOfNat, genOfNat, g1L, g1, QuatL.toQGlobal, toPoly]
    | succ _ => apply Quat.ext <;> simp [genLOfNat, genOfNat, g2L, g2, QuatL.toQGlobal, toPoly]

lemma genLOfNat_lenLe (i d : ℕ) (hd : 1 ≤ d) : (genLOfNat i).lenLe d := by
  cases i with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [genLOfNat, g0L] <;> try omega
  | succ i => cases i with
    | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [genLOfNat, g1L] <;> try omega
    | succ _ => refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [genLOfNat, g2L] <;> try omega

noncomputable def evalWord : List ℕ → QGlobal
  | [] => 1
  | i :: is => genOfNat i * evalWord is

lemma evalWord_mem (w : List ℕ) : evalWord w ∈ Lambda := by
  induction w with
  | nil => exact Lambda.one_mem
  | cons i is ih => exact Lambda.mul_mem (genOfNat_mem i) ih

def evalWordL (d : ℕ) (m_lo : List Bool) : List ℕ → QuatL
  | [] => qOneL
  | i :: is => qMulMod d m_lo (genLOfNat i) (evalWordL d m_lo is)

lemma evalWordL_lenLe (d : ℕ) (m_lo : List Bool) (hd : 1 ≤ d) (hm : m_lo.length ≤ d)
    (w : List ℕ) : (evalWordL d m_lo w).lenLe d := by
  induction w with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [evalWordL, qOneL]; omega
    · simp [evalWordL, qOneL]
    · simp [evalWordL, qOneL]
    · simp [evalWordL, qOneL]
  | cons i is ih =>
    exact qMulMod_lenLe d m_lo _ _ hm (genLOfNat_lenLe i d hd) ih

lemma evalWordL_map_eq (d : ℕ) (m_lo : List Bool) (h_mod : P) (hd : 1 ≤ d)
    (hh : h_mod = X ^ d + toPoly m_lo) (hm : m_lo.length ≤ d) (w : List ℕ) :
    let π := Ideal.Quotient.mk (Ideal.span ({h_mod} : Set P))
    Quat.map π X (evalWordL d m_lo w).toQGlobal = Quat.map π X (evalWord w) := by
  intro π
  induction w with
  | nil => apply Quat.ext <;> simp [evalWordL, evalWord, qOneL, QuatL.toQGlobal, toPoly]
  | cons i is ih =>
    simp only [evalWordL, evalWord, map_mul]
    rw [qMulMod_map_eq d m_lo h_mod hh hm _ _ (genLOfNat_lenLe i d hd)
      (evalWordL_lenLe d m_lo hd hm is), genLOfNat_toQGlobal, ih]

def psiL (d : ℕ) (m_lo w0 : List Bool) (q : QuatL) :
    List Bool × List Bool × List Bool × List Bool :=
  let w1 := pAdd w0 [true]
  let m00 := pAdd q.a (pMulMod d m_lo q.b w0)
  let m01 := pAdd q.c (pMulMod d m_lo q.d w0)
  let m10 := pShift d m_lo (pAdd q.c (pMulMod d m_lo q.d w1))
  let m11 := pAdd q.a (pMulMod d m_lo q.b w1)
  (m00, m01, m10, m11)

lemma psiL_eq_toMatrix (d : ℕ) (m_lo w0 : List Bool) (h_mod : P)
    (hh : h_mod = X ^ d + toPoly m_lo) (hm : m_lo.length ≤ d) (hw0_len : w0.length ≤ d)
    (hd : 1 ≤ d)
    (hw : (Ideal.Quotient.mk (Ideal.span ({h_mod} : Set P)) (toPoly w0)) ^ 2 +
          Ideal.Quotient.mk (Ideal.span ({h_mod} : Set P)) (toPoly w0) + 1 = 0)
    (q : QuatL) (hq : q.lenLe d) :
    let π := Ideal.Quotient.mk (Ideal.span ({h_mod} : Set P))
    let r := psiL d m_lo w0 q
    Quat.toMatrix (x := π X) (π (toPoly w0)) hw (Quat.map π X q.toQGlobal) =
      !![π (toPoly r.1), π (toPoly r.2.1); π (toPoly r.2.2.1), π (toPoly r.2.2.2)] := by
  intro π r
  have h2 : (2 : P ⧸ Ideal.span ({h_mod} : Set P)) = 0 := by
    rw [← map_ofNat π 2, P_two_eq_zero, map_zero]
  have hneg : ∀ z : P ⧸ Ideal.span ({h_mod} : Set P), -z = z := char2_neg_eq h2
  have hsub : ∀ z1 z2 : P ⧸ Ideal.span ({h_mod} : Set P), z1 - z2 = z1 + z2 :=
    char2_sub_eq_add h2
  have hw1_len : (pAdd w0 [true]).length ≤ d :=
    le_trans (length_pAdd_le w0 [true]) (max_le hw0_len (by simpa using hd))
  have hM : ∀ u v, v.length ≤ d → π (toPoly (pMulMod d m_lo u v)) = π (toPoly u) * π (toPoly v) := by
    intro u v hv
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, hh]
    exact dvd_toPoly_pMulMod d m_lo u v hm hv
  have hS : ∀ u, u.length ≤ d → π (toPoly (pShift d m_lo u)) = π X * π (toPoly u) := by
    intro u hu
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, hh]
    exact dvd_toPoly_pShift d m_lo u hu
  rcases hq with ⟨_, _, hqc, _⟩
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [Quat.toMatrix, QuatL.toQGlobal, r, psiL, toPoly_pAdd]
  · rw [hM _ _ hw0_len]
  · rw [hM _ _ hw0_len]
  · have hlen : (pAdd q.c (pMulMod d m_lo q.d (pAdd w0 [true]))).length ≤ d :=
      le_trans (length_pAdd_le _ _) (max_le hqc (length_pMulMod d m_lo _ _ hm hw1_len))
    rw [hS _ hlen, toPoly_pAdd, map_add, hM _ _ hw1_len, toPoly_pAdd, map_add]
    simp [toPoly, hsub, hneg, add_comm]
  · rw [hM _ _ hw1_len, toPoly_pAdd, map_add]
    simp [toPoly, hsub, hneg, add_comm]

/-! ### Section 5: Classification of irreducible quartics over `ZMod 2` -/

noncomputable def h1 : P := X ^ 4 + X + 1
noncomputable def h2 : P := X ^ 4 + X ^ 3 + 1
noncomputable def h3 : P := X ^ 4 + X ^ 3 + X ^ 2 + X + 1

lemma irred_quartic_cases (h : P) (hirr : Irreducible h) (hdeg : h.natDegree = 4) :
    h = h1 ∨ h = h2 ∨ h = h3 := by
  have hne : h ≠ 0 := hirr.ne_zero
  have hlc : h.coeff 4 = 1 := by
    have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff, hdeg] at hlc_ne
    rcases zmod2_cases (h.coeff 4) with h0 | h1'
    · exact absurd h0 hlc_ne
    · exact h1'
  have hexp : h = X ^ 4 + C (h.coeff 3) * X ^ 3 + C (h.coeff 2) * X ^ 2 +
      C (h.coeff 1) * X + C (h.coeff 0) := by
    rw [Polynomial.as_sum_range_C_mul_X_pow h, hdeg]
    simp [Finset.sum_range_succ, hlc]
    ring
  have hnot_eval0 : h.eval 0 ≠ 0 := by
    intro hev
    have hdvd : X ∣ h := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hev
    rcases hdvd with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · have : (X : P).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at this
    · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hqne : q ≠ 0 := hu.ne_zero
      have := congrArg Polynomial.natDegree hq
      rw [hdeg, Polynomial.natDegree_mul Polynomial.X_ne_zero hqne, Polynomial.natDegree_X, hq0] at this
      omega
  have hnot_eval1 : h.eval 1 ≠ 0 := by
    intro hev
    have hdvd : (X - C (1 : ZMod 2)) ∣ h := Polynomial.dvd_iff_isRoot.mpr hev
    rcases hdvd with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · have h0 : (X - C (1 : ZMod 2)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1' : (X - C (1 : ZMod 2)).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
      omega
    · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hqne : q ≠ 0 := hu.ne_zero
      have hX1ne : (X - C (1 : ZMod 2)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
      have := congrArg Polynomial.natDegree hq
      rw [hdeg, Polynomial.natDegree_mul hX1ne hqne, Polynomial.natDegree_X_sub_C, hq0] at this
      omega
  have hc0 : h.coeff 0 = 1 := by
    have : h.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    rcases zmod2_cases (h.coeff 0) with h0 | h1'
    · exact absurd h0 this
    · exact h1'
  have hnot_sq : h ≠ X ^ 4 + X ^ 2 + 1 := by
    intro heq
    have hfac : h = (X ^ 2 + X + 1) * (X ^ 2 + X + 1) := by
      rw [heq]
      linear_combination -(X ^ 3 + X ^ 2 + X) * P_two_eq_zero
    rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
    · have h0 : (X ^ 2 + X + 1 : P).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg2 : (X ^ 2 + X + 1 : P).natDegree = 2 := by
        have hlt : (X + 1 : P).natDegree < (X ^ 2 : P).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          calc (X + 1 : P).natDegree ≤ max (X : P).natDegree (1 : P).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ = 1 := by simp
            _ < 2 := by omega
        rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      omega
  have hev1 : (1 : ZMod 2) + h.coeff 3 + h.coeff 2 + h.coeff 1 + 1 ≠ 0 := by
    have : h.eval 1 = 1 + h.coeff 3 + h.coeff 2 + h.coeff 1 + 1 := by
      conv_lhs => rw [hexp, hc0]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
    rwa [← this]
  rw [hc0] at hexp
  rcases zmod2_cases (h.coeff 3) with hc3 | hc3 <;>
    rcases zmod2_cases (h.coeff 2) with hc2 | hc2 <;>
    rcases zmod2_cases (h.coeff 1) with hc1 | hc1 <;>
    rw [hc3, hc2, hc1] at hexp hev1
  · exfalso; exact hev1 (by decide)
  · left; rw [hexp]; simp [h1]
  · exfalso; apply hnot_sq; rw [hexp]; simp
  · exfalso; exact hev1 (by decide)
  · right; left; rw [hexp]; simp [h2]
  · exfalso; exact hev1 (by decide)
  · exfalso; exact hev1 (by decide)
  · right; right; rw [hexp]; simp [h3]

/-! ### Section 6: Elementary `SL_2` algebra over `RMod h m` -/

abbrev RMod (h : P) (m : ℕ) := P ⧸ Ideal.span ({h ^ m} : Set P)

noncomputable abbrev mkR (h : P) (m : ℕ) : P →+* RMod h m :=
  Ideal.Quotient.mk (Ideal.span ({h ^ m} : Set P))

noncomputable abbrev redR (h : P) {m k : ℕ} (hmk : k ≤ m) : RMod h m →+* RMod h k :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow h hmk))

lemma redR_mkR (h : P) {m k : ℕ} (hmk : k ≤ m) (p : P) :
    redR h hmk (mkR h m p) = mkR h k p := rfl

lemma redR_comp (h : P) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : RMod h c) :
    redR h hab (redR h hbc x) = redR h (le_trans hab hbc) x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩; rfl

lemma redR_mapMatrix_comp (h : P) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (M : Matrix (Fin 2) (Fin 2) (RMod h c)) :
    (redR h hab).mapMatrix ((redR h hbc).mapMatrix M) =
      (redR h (le_trans hab hbc)).mapMatrix M := by
  ext i j; exact redR_comp h hab hbc (M i j)

lemma RMod_two_eq_zero (h : P) (m : ℕ) : (2 : RMod h m) = 0 := by
  rw [← map_ofNat (mkR h m) 2, P_two_eq_zero, map_zero]

lemma mkR_one_eq_zero_iff (h : P) (p : P) : mkR h 1 p = 0 ↔ h ∣ p := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]

lemma mkR_one_eq_iff (h : P) (p q : P) : mkR h 1 p = mkR h 1 q ↔ h ∣ p - q := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_one]

def E12 {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R := !![1, t; 0, 1]
def E21 {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R := !![1, 0; t, 1]
def WMat {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]
def DMat {R : Type*} [CommRing R] (a b : R) : Matrix (Fin 2) (Fin 2) R := !![a, 0; 0, b]

section ElemMat

variable {R : Type*} [CommRing R]

lemma E12_zero : E12 (0 : R) = 1 := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [E12]

lemma E21_zero : E21 (0 : R) = 1 := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [E21]

lemma E12_add (t s : R) : E12 t * E12 s = E12 (t + s) := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [E12, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma E21_add (t s : R) : E21 t * E21 s = E21 (t + s) := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [E21, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma det_E12 (t : R) : (E12 t).det = 1 := by simp [E12]
lemma det_E21 (t : R) : (E21 t).det = 1 := by simp [E21]

lemma WMat_sq : (WMat : Matrix (Fin 2) (Fin 2) R) * WMat = 1 := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [WMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma WMat_conj_E12 (t : R) : WMat * E12 t * WMat = E21 t := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [WMat, E12, E21, Matrix.mul_apply, Fin.sum_univ_two]

lemma det_WMat (h2 : (2 : R) = 0) : (WMat : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  simp [WMat, char2_neg_eq h2]

lemma DMat_mul (a b c d : R) : DMat a b * DMat c d = DMat (a * c) (b * d) := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [DMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma det_DMat (a b : R) : (DMat a b).det = a * b := by simp [DMat]

lemma E12_sq_char2 (h2 : (2 : R) = 0) (t : R) : E12 t * E12 t = 1 := by
  rw [E12_add, char2_add_self h2, E12_zero]

lemma E21_sq_char2 (h2 : (2 : R) = 0) (t : R) : E21 t * E21 t = 1 := by
  rw [E21_add, char2_add_self h2, E21_zero]

lemma comm_Dw_E12 (h2 : (2 : R) = 0) (w t : R) (hw : w ^ 2 + w + 1 = 0) :
    DMat w (w + 1) * E12 t * DMat (w + 1) w * E12 t = E12 (w * t) := by
  have hw2 : w * (w + 1) = 1 := by linear_combination hw - h2
  have hwsq : w ^ 2 + 1 = w := by linear_combination hw - w * h2
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [DMat, E12, Matrix.mul_apply, Fin.sum_univ_two]
  · exact hw2
  · calc w * (w + 1) * t + w * t * w
        = (w ^ 2 + 1) * t + w * (w + 1) * t - t := by ring
      _ = w * t + 1 * t - t := by rw [hwsq, hw2]
      _ = w * t := by ring
  · rw [mul_comm]; exact hw2

lemma comm_Dw1_E21 (h2 : (2 : R) = 0) (w t : R) (hw : w ^ 2 + w + 1 = 0) :
    DMat (w + 1) w * E21 t * DMat w (w + 1) * E21 t = E21 (w * t) := by
  have hw2 : w * (w + 1) = 1 := by linear_combination hw - h2
  have hwsq : w ^ 2 + 1 = w := by linear_combination hw - w * h2
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [DMat, E21, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mul_comm]; exact hw2
  · calc w * t * w + w * (w + 1) * t
        = (w ^ 2 + 1) * t + w * (w + 1) * t - t := by ring
      _ = w * t + 1 * t - t := by rw [hwsq, hw2]
      _ = w * t := by ring
  · exact hw2

lemma sl2_factor_of_unit_c (h2 : (2 : R) = 0) (M : Matrix (Fin 2) (Fin 2) R)
    (hdet : M.det = 1) (c_inv : R) (hc : M 1 0 * c_inv = 1) :
    M = E12 ((M 0 0 + 1) * c_inv) * E21 (M 1 0) *
        E12 (M 0 1 + (M 0 0 + 1) * c_inv * M 1 1) := by
  have hsub : ∀ r s : R, r - s = r + s := char2_sub_eq_add h2
  have hdet' : M 0 0 * M 1 1 + M 0 1 * M 1 0 = 1 := by
    rw [Matrix.det_fin_two, hsub] at hdet; exact hdet
  set u := (M 0 0 + 1) * c_inv
  set v := M 0 1 + u * M 1 1
  have hu : u * M 1 0 = M 0 0 + 1 := by
    calc u * M 1 0 = (M 0 0 + 1) * (M 1 0 * c_inv) := by ring
      _ = M 0 0 + 1 := by rw [hc, mul_one]
  have hM11 : M 1 0 * v + 1 = M 1 1 := by
    calc M 1 0 * v + 1
        = M 1 0 * M 0 1 + (u * M 1 0) * M 1 1 + 1 := by ring
      _ = M 1 0 * M 0 1 + (M 0 0 + 1) * M 1 1 + 1 := by rw [hu]
      _ = (M 0 0 * M 1 1 + M 0 1 * M 1 0) + M 1 1 + 1 := by ring
      _ = 1 + M 1 1 + 1 := by rw [hdet']
      _ = M 1 1 + (2 : R) := by ring
      _ = M 1 1 := by rw [h2, add_zero]
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [E12, E21, Matrix.mul_apply, Fin.sum_univ_two]
  · calc M 0 0 = M 0 0 + (2 : R) := by rw [h2, add_zero]
      _ = 1 + (M 0 0 + 1) := by ring
      _ = 1 + u * M 1 0 := by rw [hu]
  · calc M 0 1 = M 0 1 + u * M 1 1 * (2 : R) := by rw [h2]; ring
      _ = v + u * M 1 1 := by ring
      _ = v + u * (M 1 0 * v + 1) := by rw [hM11]
      _ = (1 + u * M 1 0) * v + u := by ring
  · rw [← hM11]

lemma sl2_mem_of_E12_E21 (h2 : (2 : R) = 0) (G : Submonoid (Matrix (Fin 2) (Fin 2) R))
    (hE12 : ∀ t : R, E12 t ∈ G) (hE21 : ∀ t : R, E21 t ∈ G)
    (hloc : ∀ a c : R, IsUnit c ∨ IsUnit (a + c) ∨ (¬ IsUnit a ∧ ¬ IsUnit c))
    (hdet_unit : ∀ M : Matrix (Fin 2) (Fin 2) R, M.det = 1 → IsUnit (M 0 0) ∨ IsUnit (M 1 0))
    (M : Matrix (Fin 2) (Fin 2) R) (hdet : M.det = 1) : M ∈ G := by
  have factor_of_unit : ∀ N : Matrix (Fin 2) (Fin 2) R, N.det = 1 → IsUnit (N 1 0) → N ∈ G := by
    intro N hN ⟨u, hu⟩
    rw [sl2_factor_of_unit_c h2 N hN (↑u⁻¹ : R) (by rw [← hu]; exact u.mul_inv)]
    exact G.mul_mem (G.mul_mem (hE12 _) (hE21 _)) (hE12 _)
  rcases hloc (M 0 0) (M 1 0) with hc | hac | ⟨hna, hnc⟩
  · exact factor_of_unit M hdet hc
  · have hN : (E21 (1 : R) * M).det = 1 := by rw [Matrix.det_mul, det_E21, one_mul, hdet]
    have hN10 : (E21 (1 : R) * M) 1 0 = M 0 0 + M 1 0 := by
      simp [E21, Matrix.mul_apply, Fin.sum_univ_two]
    have hmem : E21 (1 : R) * M ∈ G := factor_of_unit _ hN (by rwa [hN10])
    have heq : M = E21 (1 : R) * (E21 (1 : R) * M) := by
      rw [← mul_assoc, E21_sq_char2 h2, one_mul]
    rw [heq]
    exact G.mul_mem (hE21 1) hmem
  · exfalso
    rcases hdet_unit M hdet with ha | hc
    · exact hna ha
    · exact hnc hc

end ElemMat

/-! ### Section 7: Local ring properties of `RMod h m` and lifting `ω` -/

section RModProps

noncomputable def newtonOmega (w0 : P) : ℕ → P
  | 0 => w0
  | k + 1 => (newtonOmega w0 k) ^ 2 + 1

lemma newtonOmega_dvd (h w0 : P) (hw0 : h ∣ w0 ^ 2 + w0 + 1) (k : ℕ) :
    h ^ (2 ^ k) ∣ (newtonOmega w0 k) ^ 2 + newtonOmega w0 k + 1 := by
  induction k with
  | zero => simpa [newtonOmega] using hw0
  | succ k ih =>
    have hid : (newtonOmega w0 (k + 1)) ^ 2 + newtonOmega w0 (k + 1) + 1 =
        ((newtonOmega w0 k) ^ 2 + newtonOmega w0 k + 1) ^ 2 := by
      simp only [newtonOmega]
      linear_combination -((newtonOmega w0 k) ^ 3 + newtonOmega w0 k - 1) * P_two_eq_zero
    rw [hid, pow_succ, pow_mul]
    exact pow_dvd_pow_of_dvd ih 2

lemma newtonOmega_mod_h (h w0 : P) (hw0 : h ∣ w0 ^ 2 + w0 + 1) (k : ℕ) :
    h ∣ newtonOmega w0 k - w0 := by
  induction k with
  | zero => simp [newtonOmega]
  | succ k ih =>
    have hstep : h ∣ newtonOmega w0 (k + 1) - newtonOmega w0 k := by
      have h1 : h ∣ (newtonOmega w0 k) ^ 2 + newtonOmega w0 k + 1 :=
        dvd_trans (dvd_pow_self h (by positivity)) (newtonOmega_dvd h w0 hw0 k)
      have heq : newtonOmega w0 (k + 1) - newtonOmega w0 k =
          (newtonOmega w0 k) ^ 2 + newtonOmega w0 k + 1 := by
        simp only [newtonOmega]
        linear_combination -(newtonOmega w0 k) * P_two_eq_zero
      rw [heq]
      exact h1
    have : newtonOmega w0 (k + 1) - w0 =
        (newtonOmega w0 (k + 1) - newtonOmega w0 k) + (newtonOmega w0 k - w0) := by ring
    rw [this]
    exact dvd_add hstep ih

lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega

lemma isUnit_in_RMod_of_not_dvd (h : P) (hirr : Irreducible h) (m : ℕ) (p : P) (hp : ¬ h ∣ p) :
    IsUnit (mkR h m p) := by
  have hcop : IsCoprime (h ^ m) p :=
    (hirr.isRelPrime_iff_not_dvd.mpr hp).isCoprime.pow_left
  rcases hcop with ⟨u, v, huv⟩
  refine isUnit_iff_exists_inv.mpr ⟨mkR h m v, ?_⟩
  rw [← map_mul, ← map_one (mkR h m), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-u, ?_⟩
  linear_combination huv

lemma isUnit_RMod_iff (h : P) (hirr : Irreducible h) (m : ℕ) (hm : 1 ≤ m) (p : P) :
    IsUnit (mkR h m p) ↔ ¬ h ∣ p := by
  constructor
  · intro ⟨u, hu⟩ hdvd
    have hmul : mkR h m p * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
    rcases Ideal.Quotient.mk_surjective (↑u⁻¹ : RMod h m) with ⟨v, hv⟩
    rw [← hv, ← map_mul, ← map_one (mkR h m), Ideal.Quotient.eq, Ideal.mem_span_singleton] at hmul
    have h1 : h ∣ p * v - 1 := dvd_trans (dvd_pow_self h (by omega)) hmul
    have h2 : h ∣ p * v := dvd_mul_of_dvd_left hdvd v
    have h3 : h ∣ 1 := by
      have : (1 : P) = p * v - (p * v - 1) := by ring
      rw [this]; exact dvd_sub h2 h1
    exact hirr.not_isUnit (isUnit_of_dvd_one h3)
  · exact isUnit_in_RMod_of_not_dvd h hirr m p

lemma RMod_local_dichotomy (h : P) (hirr : Irreducible h) (m : ℕ) (hm : 1 ≤ m)
    (a c : RMod h m) : IsUnit c ∨ IsUnit (a + c) ∨ (¬ IsUnit a ∧ ¬ IsUnit c) := by
  rcases Ideal.Quotient.mk_surjective a with ⟨pa, rfl⟩
  rcases Ideal.Quotient.mk_surjective c with ⟨pc, rfl⟩
  by_cases hc : h ∣ pc
  · by_cases ha : h ∣ pa
    · right; right
      exact ⟨mt (isUnit_RMod_iff h hirr m hm pa).mp (not_not.mpr ha),
             mt (isUnit_RMod_iff h hirr m hm pc).mp (not_not.mpr hc)⟩
    · right; left
      rw [← map_add, isUnit_RMod_iff h hirr m hm]
      intro hac
      exact ha (by have := dvd_sub hac hc; simpa using this)
  · left
    exact (isUnit_RMod_iff h hirr m hm pc).mpr hc

lemma RMod_det_one_unit_col (h : P) (hirr : Irreducible h) (m : ℕ) (hm : 1 ≤ m)
    (M : Matrix (Fin 2) (Fin 2) (RMod h m)) (hdet : M.det = 1) :
    IsUnit (M 0 0) ∨ IsUnit (M 1 0) := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨hna, hnc⟩
  rcases Ideal.Quotient.mk_surjective (M 0 0) with ⟨p00, h00⟩
  rcases Ideal.Quotient.mk_surjective (M 0 1) with ⟨p01, h01⟩
  rcases Ideal.Quotient.mk_surjective (M 1 0) with ⟨p10, h10⟩
  rcases Ideal.Quotient.mk_surjective (M 1 1) with ⟨p11, h11⟩
  rw [← h00, isUnit_RMod_iff h hirr m hm, not_not] at hna
  rw [← h10, isUnit_RMod_iff h hirr m hm, not_not] at hnc
  have hd : mkR h m (p00 * p11 - p01 * p10) = mkR h m 1 := by
    rw [map_sub, map_mul, map_mul, h00, h11, h01, h10, map_one, ← Matrix.det_fin_two, hdet]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hd
  have h1 : h ∣ p00 * p11 - p01 * p10 - 1 := dvd_trans (dvd_pow_self h (by omega)) hd
  have h2 : h ∣ p00 * p11 - p01 * p10 :=
    dvd_sub (dvd_mul_of_dvd_left hna p11) (dvd_mul_of_dvd_right hnc p01)
  have h3 : h ∣ 1 := by
    have : (1 : P) = (p00 * p11 - p01 * p10) - (p00 * p11 - p01 * p10 - 1) := by ring
    rw [this]; exact dvd_sub h2 h1
  exact hirr.not_isUnit (isUnit_of_dvd_one h3)

lemma sl2_RMod_mem_of_E12_E21 (h : P) (hirr : Irreducible h) (m : ℕ) (hm : 1 ≤ m)
    (G : Submonoid (Matrix (Fin 2) (Fin 2) (RMod h m)))
    (hE12 : ∀ t : RMod h m, E12 t ∈ G) (hE21 : ∀ t : RMod h m, E21 t ∈ G)
    (M : Matrix (Fin 2) (Fin 2) (RMod h m)) (hdet : M.det = 1) : M ∈ G :=
  sl2_mem_of_E12_E21 (RMod_two_eq_zero h m) G hE12 hE21
    (RMod_local_dichotomy h hirr m hm) (RMod_det_one_unit_col h hirr m hm) M hdet

end RModProps

/-! ### Section 8: Matrix image `GammaMat`, group closure, and `SL_2` lifting -/

section LiftingEngine

lemma w_sq_eq_zero_RMod (h : P) (L : ℕ) (w : P) (hwL : h ^ L ∣ w ^ 2 + w + 1)
    {m : ℕ} (hm : m ≤ L) :
    (mkR h m w) ^ 2 + mkR h m w + 1 = 0 := by
  rw [← map_pow, ← map_add, ← map_one (mkR h m), ← map_add]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_trans (pow_dvd_pow h hm) hwL

lemma xp1_pow_eq_one_RMod (h : P) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1) (m : ℕ) :
    (mkR h m (X + 1)) ^ (15 * 2 ^ m) = 1 := by
  rw [← map_pow, ← map_one (mkR h m), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have h1 : h ^ (2 ^ m) ∣ ((X + 1 : P) ^ 15 - 1) ^ (2 ^ m) := pow_dvd_pow_of_dvd hxp1_ord (2 ^ m)
  have h2 : ((X + 1 : P) ^ 15 - 1) ^ (2 ^ m) = (X + 1 : P) ^ (15 * 2 ^ m) - 1 := by
    rw [char2_sub_pow_two_pow P_two_eq_zero m ((X + 1 : P) ^ 15) 1, ← pow_mul, one_pow]
  rw [h2] at h1
  exact dvd_trans (pow_dvd_pow h (nat_le_two_pow m)) h1

noncomputable def psiM (h : P) (L : ℕ) (w : P) (hwL : h ^ L ∣ w ^ 2 + w + 1)
    (m : ℕ) (hm : m ≤ L) : QGlobal →+* Matrix (Fin 2) (Fin 2) (RMod h m) :=
  (Quat.toMatrix (x := mkR h m X) (mkR h m w) (w_sq_eq_zero_RMod h L w hwL hm)).comp
    (Quat.map (mkR h m) X)

lemma det_psiM (h : P) (L : ℕ) (w : P) (hwL : h ^ L ∣ w ^ 2 + w + 1)
    (m : ℕ) (hm : m ≤ L) (q : QGlobal) :
    (psiM h L w hwL m hm q).det = mkR h m (Quat.norm q) := by
  simp [psiM, Quat.det_toMatrix, Quat.norm_map]

lemma red_psiM (h : P) (L : ℕ) (w : P) (hwL : h ^ L ∣ w ^ 2 + w + 1)
    {m k : ℕ} (hmk : k ≤ m) (hm : m ≤ L) (q : QGlobal) :
    (redR h hmk).mapMatrix (psiM h L w hwL m hm q) =
      psiM h L w hwL k (le_trans hmk hm) q := by
  simp only [psiM, RingHom.comp_apply, Quat.toMatrix_map]
  have hmap : Quat.map (redR h hmk) (mkR h m X) (Quat.map (mkR h m) X q) =
      Quat.map (mkR h k) X q := by apply Quat.ext <;> rfl
  rw [hmap]
  rfl

noncomputable def GammaMat (h : P) (L : ℕ) (w : P) (hwL : h ^ L ∣ w ^ 2 + w + 1)
    (m : ℕ) (hm : m ≤ L) : Submonoid (Matrix (Fin 2) (Fin 2) (RMod h m)) where
  carrier := {M | ∃ q ∈ Lambda, psiM h L w hwL m hm q = M}
  one_mem' := ⟨1, Lambda.one_mem, map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, Lambda.mul_mem hp hq, map_mul _ p q⟩

lemma GammaMat_has_inv (h : P) (L : ℕ) (w : P) (hwL : h ^ L ∣ w ^ 2 + w + 1)
    (hxp1_ord : h ∣ (X + 1) ^ 15 - 1) (m : ℕ) (hm : m ≤ L)
    {M : Matrix (Fin 2) (Fin 2) (RMod h m)} (hM : M ∈ GammaMat h L w hwL m hm) :
    ∃ N ∈ GammaMat h L w hwL m hm, M * N = 1 ∧ N * M = 1 := by
  rcases hM with ⟨q, hq, rfl⟩
  let S : Submonoid QGlobal :=
    { carrier := {q | ∃ r ∈ Lambda,
          psiM h L w hwL m hm q * psiM h L w hwL m hm r = 1 ∧
          psiM h L w hwL m hm r * psiM h L w hwL m hm q = 1}
      one_mem' := ⟨1, Lambda.one_mem, by simp, by simp⟩
      mul_mem' := by
        rintro p q ⟨p', hp', hp1, hp2⟩ ⟨q', hq', hq1, hq2⟩
        refine ⟨q' * p', Lambda.mul_mem hq' hp', ?_, ?_⟩
        · rw [map_mul, map_mul, mul_assoc (psiM _ _ _ _ _ _ p), ← mul_assoc (psiM _ _ _ _ _ _ q),
            hq1, one_mul, hp1]
        · rw [map_mul, map_mul, mul_assoc (psiM _ _ _ _ _ _ q'), ← mul_assoc (psiM _ _ _ _ _ _ p'),
            hp2, one_mul, hq2] }
  have hle : Lambda ≤ S := Submonoid.closure_le.mpr (by
    intro g hg
    have hg_sq : g ^ 2 = ⟨X + 1, 0, 0, 0⟩ := by
      rcases hg with rfl | rfl | rfl
      · exact g0_sq
      · exact g1_sq
      · exact g2_sq
    have hscalar : psiM h L w hwL m hm (g ^ 2) =
        Matrix.scalar (Fin 2) (mkR h m (X + 1)) := by
      rw [hg_sq]
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [psiM, Quat.toMatrix, Matrix.scalar]
    have hpow1 : (psiM h L w hwL m hm g) ^ (2 * (15 * 2 ^ m)) = 1 := by
      rw [pow_mul, ← map_pow, hscalar, ← map_pow, xp1_pow_eq_one_RMod h hxp1_ord m, map_one]
    have hpos : 1 ≤ 2 * (15 * 2 ^ m) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    refine ⟨g ^ (2 * (15 * 2 ^ m) - 1), Lambda.pow_mem (Submonoid.subset_closure hg) _, ?_, ?_⟩
    · rw [map_pow, ← pow_succ', Nat.sub_add_cancel hpos, hpow1]
    · rw [map_pow, ← pow_succ, Nat.sub_add_cancel hpos, hpow1])
  rcases hle hq with ⟨r, hr, h1, h2⟩
  exact ⟨psiM h L w hwL m hm r, ⟨r, hr, rfl⟩, h1, h2⟩

lemma sl2_lift_det_one (h : P) (hirr : Irreducible h) (L : ℕ) (w : P)
    (hwL : h ^ L ∣ w ^ 2 + w + 1) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m + 1 ≤ L)
    (hSLm : ∀ N : Matrix (Fin 2) (Fin 2) (RMod h m), N.det = 1 → N ∈ GammaMat h L w hwL m (by omega))
    (N : Matrix (Fin 2) (Fin 2) (RMod h m)) (hN : N.det = 1) :
    ∃ G ∈ GammaMat h L w hwL (m + 1) hmL,
      G.det = 1 ∧ (redR h (Nat.le_succ m)).mapMatrix G = N := by
  let H : Submonoid (Matrix (Fin 2) (Fin 2) (RMod h m)) :=
    { carrier := {N | ∃ G ∈ GammaMat h L w hwL (m + 1) hmL,
          G.det = 1 ∧ (redR h (Nat.le_succ m)).mapMatrix G = N}
      one_mem' := ⟨1, (GammaMat h L w hwL (m + 1) hmL).one_mem, Matrix.det_one, by simp⟩
      mul_mem' := by
        rintro A B ⟨GA, hGA, hdA, hrA⟩ ⟨GB, hGB, hdB, hrB⟩
        exact ⟨GA * GB, (GammaMat h L w hwL (m + 1) hmL).mul_mem hGA hGB,
          by rw [Matrix.det_mul, hdA, hdB, mul_one], by rw [map_mul, hrA, hrB]⟩ }
  suffices N ∈ H from this
  have lift_comm : ∀ A B : Matrix (Fin 2) (Fin 2) (RMod h m), A.det = 1 → B.det = 1 →
      ∀ A' B' : Matrix (Fin 2) (Fin 2) (RMod h m), A * A' = 1 → B * B' = 1 →
        A * B * A' * B' ∈ H := by
    intro A B hA hB A' B' hAA' hBB'
    rcases hSLm A hA with ⟨qA, hqA, hqA_eq⟩
    rcases hSLm B hB with ⟨qB, hqB, hqB_eq⟩
    set GA := psiM h L w hwL (m + 1) hmL qA
    set GB := psiM h L w hwL (m + 1) hmL qB
    have hGA : GA ∈ GammaMat h L w hwL (m + 1) hmL := ⟨qA, hqA, rfl⟩
    have hGB : GB ∈ GammaMat h L w hwL (m + 1) hmL := ⟨qB, hqB, rfl⟩
    rcases GammaMat_has_inv h L w hwL hxp1_ord (m + 1) hmL hGA with ⟨GA', hGA', hGA1, hGA2⟩
    rcases GammaMat_has_inv h L w hwL hxp1_ord (m + 1) hmL hGB with ⟨GB', hGB', hGB1, hGB2⟩
    refine ⟨GA * GB * GA' * GB', ?_, ?_, ?_⟩
    · exact (GammaMat _ _ _ _ _ _).mul_mem
        ((GammaMat _ _ _ _ _ _).mul_mem ((GammaMat _ _ _ _ _ _).mul_mem hGA hGB) hGA') hGB'
    · have hdA : GA.det * GA'.det = 1 := by rw [← Matrix.det_mul, hGA1, Matrix.det_one]
      have hdB : GB.det * GB'.det = 1 := by rw [← Matrix.det_mul, hGB1, Matrix.det_one]
      calc (GA * GB * GA' * GB').det
          = (GA.det * GA'.det) * (GB.det * GB'.det) := by simp [Matrix.det_mul]; ring
        _ = 1 := by rw [hdA, hdB, one_mul]
    · have hrGA : (redR h (Nat.le_succ m)).mapMatrix GA = A := by
        rw [red_psiM h L w hwL (Nat.le_succ m) hmL qA, hqA_eq]
      have hrGB : (redR h (Nat.le_succ m)).mapMatrix GB = B := by
        rw [red_psiM h L w hwL (Nat.le_succ m) hmL qB, hqB_eq]
      have hrGA' : (redR h (Nat.le_succ m)).mapMatrix GA' = A' := by
        have h1 : A * (redR h (Nat.le_succ m)).mapMatrix GA' = 1 := by
          rw [← hrGA, ← map_mul, hGA1, map_one]
        have h2 : A' * A = 1 := by
          have : (redR h (Nat.le_succ m)).mapMatrix GA' * A = 1 := by
            rw [← hrGA, ← map_mul, hGA2, map_one]
          calc A' * A = ((redR h (Nat.le_succ m)).mapMatrix GA' * A) * (A' * A) := by
                rw [this, one_mul]
            _ = (redR h (Nat.le_succ m)).mapMatrix GA' * (A * A') * A := by simp [mul_assoc]
            _ = 1 := by rw [hAA', mul_one, this]
        calc (redR h (Nat.le_succ m)).mapMatrix GA'
            = (A' * A) * (redR h (Nat.le_succ m)).mapMatrix GA' := by rw [h2, one_mul]
          _ = A' * (A * (redR h (Nat.le_succ m)).mapMatrix GA') := by rw [mul_assoc]
          _ = A' := by rw [h1, mul_one]
      have hrGB' : (redR h (Nat.le_succ m)).mapMatrix GB' = B' := by
        have h1 : B * (redR h (Nat.le_succ m)).mapMatrix GB' = 1 := by
          rw [← hrGB, ← map_mul, hGB1, map_one]
        have h2 : B' * B = 1 := by
          have : (redR h (Nat.le_succ m)).mapMatrix GB' * B = 1 := by
            rw [← hrGB, ← map_mul, hGB2, map_one]
          calc B' * B = ((redR h (Nat.le_succ m)).mapMatrix GB' * B) * (B' * B) := by
                rw [this, one_mul]
            _ = (redR h (Nat.le_succ m)).mapMatrix GB' * (B * B') * B := by simp [mul_assoc]
            _ = 1 := by rw [hBB', mul_one, this]
        calc (redR h (Nat.le_succ m)).mapMatrix GB'
            = (B' * B) * (redR h (Nat.le_succ m)).mapMatrix GB' := by rw [h2, one_mul]
          _ = B' * (B * (redR h (Nat.le_succ m)).mapMatrix GB') := by rw [mul_assoc]
          _ = B' := by rw [h1, mul_one]
      simp only [map_mul, hrGA, hrGB, hrGA', hrGB']
  have h2m := RMod_two_eq_zero h m
  have hwm : (mkR h m w) ^ 2 + mkR h m w + 1 = 0 := w_sq_eq_zero_RMod h L w hwL (by omega)
  have hw_inv : mkR h m w * (mkR h m w + 1) = 1 := by linear_combination hwm - h2m
  have hD1 : DMat (mkR h m w) (mkR h m w + 1) * DMat (mkR h m w + 1) (mkR h m w) = 1 := by
    rw [DMat_mul, hw_inv, mul_comm (mkR h m w + 1), hw_inv]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [DMat]
  have hD2 : DMat (mkR h m w + 1) (mkR h m w) * DMat (mkR h m w) (mkR h m w + 1) = 1 := by
    rw [DMat_mul, hw_inv, mul_comm (mkR h m w + 1), hw_inv]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [DMat]
  refine sl2_RMod_mem_of_E12_E21 h hirr m hm1 H ?_ ?_ N hN
  · intro t
    have ht : mkR h m w * ((mkR h m w + 1) * t) = t := by
      rw [← mul_assoc, hw_inv, one_mul]
    rw [← ht, ← comm_Dw_E12 h2m (mkR h m w) ((mkR h m w + 1) * t) hwm]
    exact lift_comm _ _ (by rw [det_DMat, hw_inv]) (det_E12 _) _ _ hD1 (E12_sq_char2 h2m _)
  · intro t
    have ht : mkR h m w * ((mkR h m w + 1) * t) = t := by
      rw [← mul_assoc, hw_inv, one_mul]
    rw [← ht, ← comm_Dw1_E21 h2m (mkR h m w) ((mkR h m w + 1) * t) hwm]
    exact lift_comm _ _ (by rw [det_DMat, mul_comm, hw_inv]) (det_E21 _) _ _ hD2 (E21_sq_char2 h2m _)

lemma RMod1_pow16_eq_self (h : P) (hx15 : h ∣ X ^ 15 - 1) (t : RMod h 1) : t ^ 16 = t := by
  have h2 := RMod_two_eq_zero h 1
  have hpow16 : ∀ a b : RMod h 1, (a + b) ^ 16 = a ^ 16 + b ^ 16 :=
    char2_add_pow_two_pow h2 4
  have hx16 : (mkR h 1 X) ^ 16 = mkR h 1 X := by
    have hx15' : (mkR h 1 X) ^ 15 = 1 := by
      rw [← map_pow, ← map_one (mkR h 1), mkR_one_eq_iff]
      exact hx15
    rw [show (16 : ℕ) = 15 + 1 from rfl, pow_succ, hx15', one_mul]
  rcases Ideal.Quotient.mk_surjective t with ⟨p, rfl⟩
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, hpow16, ihp, ihq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow]
    have hc : (mkR h 1 (C c)) ^ 16 = mkR h 1 (C c) := by
      rw [← map_pow, ← map_pow]
      have : c ^ 16 = c := by rcases zmod2_cases c with rfl | rfl <;> decide
      rw [this]
    have hxn : ((mkR h 1 X) ^ n) ^ 16 = (mkR h 1 X) ^ n := by
      rw [← pow_mul, mul_comm n 16, pow_mul, hx16]
    rw [hc, hxn]

lemma RMod1_sq_surjective (h : P) (hx15 : h ∣ X ^ 15 - 1) (u : RMod h 1) :
    ∃ t : RMod h 1, t ^ 2 = u :=
  ⟨u ^ 8, by rw [← pow_mul]; exact RMod1_pow16_eq_self h hx15 u⟩

noncomputable def liftK (h : P) (m : ℕ) (A : Matrix (Fin 2) (Fin 2) (RMod h 1)) :
    Matrix (Fin 2) (Fin 2) (RMod h (m + 1)) :=
  Matrix.of fun i j =>
    (1 : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) i j +
      mkR h (m + 1) (h ^ m) * mkR h (m + 1) (Quotient.out (A i j))

lemma liftK_eq_of_mk (h : P) (m : ℕ) (Pmat : Fin 2 → Fin 2 → P) :
    liftK h m (Matrix.of (fun i j => mkR h 1 (Pmat i j))) =
      Matrix.of fun i j =>
        (1 : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) i j +
          mkR h (m + 1) (h ^ m) * mkR h (m + 1) (Pmat i j) := by
  ext i j
  simp only [liftK, Matrix.of_apply]
  congr 1
  have hout : h ∣ Quotient.out (mkR h 1 (Pmat i j)) - Pmat i j :=
    (mkR_one_eq_iff h _ _).mp (Quotient.out_eq _)
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rcases hout with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  calc h ^ m * Quotient.out (mkR h 1 (Pmat i j)) - h ^ m * Pmat i j
      = h ^ m * (Quotient.out (mkR h 1 (Pmat i j)) - Pmat i j) := by ring
    _ = h ^ m * (h * q) := by rw [hq]
    _ = h ^ (m + 1) * q := by rw [pow_succ]; ring

lemma hm_mul_hm_eq_zero (h : P) {m : ℕ} (hm1 : 1 ≤ m) :
    mkR h (m + 1) (h ^ m) * mkR h (m + 1) (h ^ m) = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← pow_add]
  exact pow_dvd_pow h (by omega)

lemma liftK_add (h : P) {m : ℕ} (hm1 : 1 ≤ m) (A B : Matrix (Fin 2) (Fin 2) (RMod h 1)) :
    liftK h m A * liftK h m B = liftK h m (A + B) := by
  let PA : Fin 2 → Fin 2 → P := fun i j => Quotient.out (A i j)
  let PB : Fin 2 → Fin 2 → P := fun i j => Quotient.out (B i j)
  have hA : A = Matrix.of (fun i j => mkR h 1 (PA i j)) := by
    ext i j; exact (Quotient.out_eq (A i j)).symm
  have hB : B = Matrix.of (fun i j => mkR h 1 (PB i j)) := by
    ext i j; exact (Quotient.out_eq (B i j)).symm
  have hAB : A + B = Matrix.of (fun i j => mkR h 1 (PA i j + PB i j)) := by
    ext i j; simp [hA, hB]
  rw [hAB, hA, hB, liftK_eq_of_mk, liftK_eq_of_mk, liftK_eq_of_mk]
  have hc2 := hm_mul_hm_eq_zero h hm1
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), map_add, zero_add] <;>
    linear_combination (mkR h (m + 1) (PA _ 0) * mkR h (m + 1) (PB 0 _) +
      mkR h (m + 1) (PA _ 1) * mkR h (m + 1) (PB 1 _)) * hc2

lemma liftK_conj (h : P) {m : ℕ} (hm1 : 1 ≤ m)
    (U Uinv : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) (hUU : U * Uinv = 1)
    (A : Matrix (Fin 2) (Fin 2) (RMod h 1)) :
    U * liftK h m A * Uinv =
      liftK h m ((redR h (show 1 ≤ m + 1 by omega)).mapMatrix U * A *
                 (redR h (show 1 ≤ m + 1 by omega)).mapMatrix Uinv) := by
  have hm1' : 1 ≤ m + 1 := by omega
  let PU : Fin 2 → Fin 2 → P := fun i j => Quotient.out (U i j)
  let PV : Fin 2 → Fin 2 → P := fun i j => Quotient.out (Uinv i j)
  let PA : Fin 2 → Fin 2 → P := fun i j => Quotient.out (A i j)
  have hU : ∀ i j, U i j = mkR h (m + 1) (PU i j) := fun i j => (Quotient.out_eq (U i j)).symm
  have hV : ∀ i j, Uinv i j = mkR h (m + 1) (PV i j) := fun i j => (Quotient.out_eq (Uinv i j)).symm
  have hA : A = Matrix.of (fun i j => mkR h 1 (PA i j)) := by
    ext i j; exact (Quotient.out_eq (A i j)).symm
  let Pprod : Fin 2 → Fin 2 → P := fun i j =>
    (Matrix.of PU * Matrix.of PA * Matrix.of PV) i j
  have hprod : (redR h hm1').mapMatrix U * A * (redR h hm1').mapMatrix Uinv =
      Matrix.of (fun i j => mkR h 1 (Pprod i j)) := by
    ext i j
    simp only [Pprod, hA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, hU, hV, redR_mkR, map_add, map_mul]
  rw [hprod, hA, liftK_eq_of_mk, liftK_eq_of_mk]
  ext i j
  have hUU_ij := congrFun (congrFun hUU i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hU, hV] at hUU_ij
  simp only [Pprod, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, hU, hV,
    map_add, map_mul]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add] at hUU_ij ⊢ <;>
    linear_combination hUU_ij

lemma exists_liftK_of_red_one (h : P) (hirr : Irreducible h) {m : ℕ} (hm1 : 1 ≤ m)
    (M : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) (hdet : M.det = 1)
    (hred : (redR h (Nat.le_succ m)).mapMatrix M = 1) :
    ∃ A : Matrix (Fin 2) (Fin 2) (RMod h 1), A 0 0 = A 1 1 ∧ M = liftK h m A := by
  have hentry : ∀ i j : Fin 2, ∃ q : P,
      M i j = (1 : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) i j + mkR h (m + 1) (h ^ m * q) := by
    intro i j
    rcases Ideal.Quotient.mk_surjective
      (M i j - (1 : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) i j) with ⟨p, hp⟩
    have h0 : mkR h m p = 0 := by
      have hred_ij := congrFun (congrFun hred i) j
      have : redR h (Nat.le_succ m) (mkR h (m + 1) p) = 0 := by
        rw [hp, map_sub]
        change (redR h (Nat.le_succ m)).mapMatrix M i j -
          (redR h (Nat.le_succ m)) ((1 : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) i j) = 0
        rw [hred_ij]
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
      exact this
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    rcases h0 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [← hq, hp]
    ring
  choose Qmat hQ using hentry
  let A : Matrix (Fin 2) (Fin 2) (RMod h 1) := Matrix.of (fun i j => mkR h 1 (Qmat i j))
  have hM : M = liftK h m A := by
    rw [liftK_eq_of_mk h m Qmat]
    ext i j
    simp [hQ i j, map_mul]
  refine ⟨A, ?_, hM⟩
  have hd : mkR h (m + 1) (h ^ m * (Qmat 0 0 + Qmat 1 1)) = 0 := by
    have hc2 := hm_mul_hm_eq_zero h hm1
    have hdet' : (1 + mkR h (m + 1) (h ^ m) * mkR h (m + 1) (Qmat 0 0)) *
        (1 + mkR h (m + 1) (h ^ m) * mkR h (m + 1) (Qmat 1 1)) -
        (mkR h (m + 1) (h ^ m) * mkR h (m + 1) (Qmat 0 1)) *
        (mkR h (m + 1) (h ^ m) * mkR h (m + 1) (Qmat 1 0)) = 1 := by
      have := hdet
      rw [Matrix.det_fin_two, hQ 0 0, hQ 1 1, hQ 0 1, hQ 1 0] at this
      simpa [map_mul] using this
    rw [map_mul, map_add]
    linear_combination hdet' -
      (mkR h (m + 1) (Qmat 0 0) * mkR h (m + 1) (Qmat 1 1) -
       mkR h (m + 1) (Qmat 0 1) * mkR h (m + 1) (Qmat 1 0)) * hc2
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hd
  rcases hd with ⟨r, hr⟩
  have hhm : h ^ m ≠ 0 := pow_ne_zero m hirr.ne_zero
  have hdvd : h ∣ Qmat 0 0 + Qmat 1 1 := by
    refine ⟨r, ?_⟩
    apply mul_left_cancel₀ hhm
    rw [hr, pow_succ, mul_assoc]
  have hsum : A 0 0 + A 1 1 = 0 := by
    simp only [A, Matrix.of_apply, ← map_add, mkR_one_eq_zero_iff]
    exact hdvd
  have h21 := RMod_two_eq_zero h 1
  linear_combination hsum - A 1 1 * h21

lemma adjoint_generation (h : P) (hirr : Irreducible h) (L : ℕ) (hL1 : 1 ≤ L) (w : P)
    (hwL : h ^ L ∣ w ^ 2 + w + 1) (hx15 : h ∣ X ^ 15 - 1)
    (V : Set (Matrix (Fin 2) (Fin 2) (RMod h 1)))
    (hadd : ∀ A ∈ V, ∀ B ∈ V, A + B ∈ V)
    (hconj : ∀ U Uinv : Matrix (Fin 2) (Fin 2) (RMod h 1),
      U.det = 1 → U * Uinv = 1 → Uinv * U = 1 → ∀ A ∈ V, U * A * Uinv ∈ V)
    (A0 : Matrix (Fin 2) (Fin 2) (RMod h 1)) (hA0V : A0 ∈ V) (hA0tr : A0 0 0 = A0 1 1)
    (hnonsc : A0 0 1 ≠ 0 ∨ A0 1 0 ≠ 0) :
    ∀ A : Matrix (Fin 2) (Fin 2) (RMod h 1), A 0 0 = A 1 1 → A ∈ V := by
  have h2 := RMod_two_eq_zero h 1
  have hex_c : ∃ A1 ∈ V, A1 0 0 = A1 1 1 ∧ A1 1 0 ≠ 0 := by
    rcases hnonsc with hb | hc
    · refine ⟨WMat * A0 * WMat, hconj WMat WMat (det_WMat h2) WMat_sq WMat_sq A0 hA0V, ?_, ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, WMat, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero, hA0tr]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, WMat, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero]
        exact hb
    · exact ⟨A0, hA0V, hA0tr, hc⟩
  rcases hex_c with ⟨A1, hA1V, hA1tr, hcne⟩
  set c := A1 1 0
  have hc_unit : IsUnit c := by
    rcases Ideal.Quotient.mk_surjective c with ⟨pc, hpc⟩
    rw [← hpc, isUnit_RMod_iff h hirr 1 (le_refl 1)]
    intro hd
    apply hcne
    rw [← hpc, mkR_one_eq_zero_iff]
    exact hd
  rcases hc_unit with ⟨uc, huc⟩
  set cinv : RMod h 1 := ↑uc⁻¹
  have hccinv : c * cinv = 1 := by rw [← huc]; exact uc.mul_inv
  have hB : ∀ t : RMod h 1, !![t * c, t ^ 2 * c; 0, t * c] ∈ V := by
    intro t
    have hmem : E12 t * A1 * E12 t + A1 ∈ V :=
      hadd _ (hconj (E12 t) (E12 t) (det_E12 t) (E12_sq_char2 h2 t) (E12_sq_char2 h2 t) A1 hA1V) _ hA1V
    convert hmem using 1
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, E12, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero, c, hA1tr]
    · linear_combination -A1 1 1 * h2
    · linear_combination -(A1 0 1 + t * A1 1 1) * h2
    · linear_combination -A1 1 0 * h2
    · linear_combination -A1 1 1 * h2
  set w1 := mkR h 1 w
  have hw1 : w1 ^ 2 + w1 + 1 = 0 := w_sq_eq_zero_RMod h L w hwL hL1
  have hw1_inv : w1 * (w1 + 1) = 1 := by linear_combination hw1 - h2
  have hw1_sq : w1 ^ 2 + 1 = w1 := by linear_combination hw1 - w1 * h2
  have hD_inv : DMat w1 (w1 + 1) * DMat (w1 + 1) w1 = 1 := by
    rw [DMat_mul, hw1_inv, mul_comm (w1 + 1), hw1_inv]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [DMat]
  have hD_inv' : DMat (w1 + 1) w1 * DMat w1 (w1 + 1) = 1 := by
    rw [DMat_mul, mul_comm (w1 + 1), hw1_inv]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [DMat]
  have hU_raw : ∀ t : RMod h 1, !![0, w1 * t ^ 2 * c; 0, 0] ∈ V := by
    intro t
    have hmem := hadd _ (hconj (DMat w1 (w1 + 1)) (DMat (w1 + 1) w1)
      (by rw [det_DMat, hw1_inv]) hD_inv hD_inv' _ (hB t)) _ (hB t)
    convert hmem using 1
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, DMat, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, mul_zero, zero_add, add_zero]
    · linear_combination -t * c * hw1_inv - t * c * h2
    · linear_combination -t ^ 2 * c * hw1_sq
    · linear_combination -t * c * hw1_inv - t * c * h2
  have hU : ∀ u : RMod h 1, !![0, u; 0, 0] ∈ V := by
    intro u
    rcases RMod1_sq_surjective h hx15 ((w1 + 1) * cinv * u) with ⟨t, ht⟩
    have heq : w1 * t ^ 2 * c = u := by
      rw [ht]
      calc w1 * ((w1 + 1) * cinv * u) * c
          = (w1 * (w1 + 1)) * (c * cinv) * u := by ring
        _ = u := by rw [hw1_inv, hccinv, one_mul, one_mul]
    rw [← heq]
    exact hU_raw t
  have hL_mat : ∀ u : RMod h 1, !![0, 0; u, 0] ∈ V := by
    intro u
    have hmem := hconj WMat WMat (det_WMat h2) WMat_sq WMat_sq _ (hU u)
    convert hmem using 1
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, WMat, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero]
  have hS : ∀ u : RMod h 1, !![u, 0; 0, u] ∈ V := by
    intro u
    have hmem := hadd _ (hB (u * cinv)) _ (hU ((u * cinv) ^ 2 * c))
    convert hmem using 1
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
    · calc u = u * (c * cinv) := by rw [hccinv, mul_one]
        _ = u * cinv * c := by ring
    · exact (char2_add_self h2 _).symm
    · calc u = u * (c * cinv) := by rw [hccinv, mul_one]
        _ = u * cinv * c := by ring
  intro A hAtr
  have hdecomp : A = !![A 0 0, 0; 0, A 0 0] + !![0, A 0 1; 0, 0] + !![0, 0; A 1 0, 0] := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [hAtr]
  rw [hdecomp]
  exact hadd _ (hadd _ (hS (A 0 0)) _ (hU (A 0 1))) _ (hL_mat (A 1 0))

lemma sl2_lift_from_one (h : P) (hirr : Irreducible h) (L : ℕ) (w : P)
    (hwL : h ^ L ∣ w ^ 2 + w + 1) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m + 1 ≤ L)
    (hSLm : ∀ N : Matrix (Fin 2) (Fin 2) (RMod h m), N.det = 1 → N ∈ GammaMat h L w hwL m (by omega))
    (U : Matrix (Fin 2) (Fin 2) (RMod h 1)) (hU : U.det = 1) :
    ∃ G ∈ GammaMat h L w hwL (m + 1) hmL, ∃ Ginv ∈ GammaMat h L w hwL (m + 1) hmL,
      G * Ginv = 1 ∧ (redR h (show 1 ≤ m + 1 by omega)).mapMatrix G = U := by
  let lift1 : Submonoid (Matrix (Fin 2) (Fin 2) (RMod h 1)) :=
    { carrier := {U | ∃ N : Matrix (Fin 2) (Fin 2) (RMod h m),
          N.det = 1 ∧ (redR h hm1).mapMatrix N = U}
      one_mem' := ⟨1, Matrix.det_one, map_one _⟩
      mul_mem' := by
        rintro A B ⟨NA, hdA, hrA⟩ ⟨NB, hdB, hrB⟩
        exact ⟨NA * NB, by rw [Matrix.det_mul, hdA, hdB, mul_one], by rw [map_mul, hrA, hrB]⟩ }
  have hU_lift : U ∈ lift1 := by
    refine sl2_RMod_mem_of_E12_E21 h hirr 1 (le_refl 1) lift1 ?_ ?_ U hU
    · intro t
      rcases Ideal.Quotient.mk_surjective t with ⟨p, rfl⟩
      refine ⟨E12 (mkR h m p), det_E12 _, ?_⟩
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, E12, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          map_one, map_zero, redR_mkR]
    · intro t
      rcases Ideal.Quotient.mk_surjective t with ⟨p, rfl⟩
      refine ⟨E21 (mkR h m p), det_E21 _, ?_⟩
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, E21, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          map_one, map_zero, redR_mkR]
  rcases hU_lift with ⟨Nm, hNm_det, hNm_red⟩
  rcases hSLm Nm hNm_det with ⟨q, hq, hq_eq⟩
  set G := psiM h L w hwL (m + 1) hmL q
  have hG : G ∈ GammaMat h L w hwL (m + 1) hmL := ⟨q, hq, rfl⟩
  rcases GammaMat_has_inv h L w hwL hxp1_ord (m + 1) hmL hG with ⟨Ginv, hGinv, hGG, _⟩
  refine ⟨G, hG, Ginv, hGinv, hGG, ?_⟩
  rw [← redR_mapMatrix_comp h hm1 (Nat.le_succ m) G,
    red_psiM h L w hwL (Nat.le_succ m) hmL q, hq_eq, hNm_red]

lemma liftK_nonscalar_of_offdiag (h : P) {m : ℕ}
    (M0 : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) (A0 : Matrix (Fin 2) (Fin 2) (RMod h 1))
    (hM0eq : M0 = liftK h m A0) (hM0_nonsc : M0 0 1 ≠ 0 ∨ M0 1 0 ≠ 0) :
    A0 0 1 ≠ 0 ∨ A0 1 0 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨h01, h10⟩
  have hzero : ∀ i j : Fin 2, i ≠ j → M0 i j = 0 := by
    intro i j hij
    rw [hM0eq]
    have hAij : A0 i j = 0 := by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact absurd rfl hij
      · exact h01
      · exact h10
      · exact absurd rfl hij
    have hdvd : h ∣ Quotient.out (A0 i j) := by
      have hout : mkR h 1 (Quotient.out (A0 i j)) = A0 i j := Quotient.out_eq (A0 i j)
      rw [← mkR_one_eq_zero_iff, hout, hAij]
    rcases hdvd with ⟨r, hr⟩
    have hprod : mkR h (m + 1) (h ^ m) * mkR h (m + 1) (Quotient.out (A0 i j)) = 0 := by
      rw [← map_mul, hr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨r, ?_⟩
      rw [pow_succ]; ring
    simp only [liftK, Matrix.of_apply, Matrix.one_apply_ne hij, zero_add, hprod]
  rcases hM0_nonsc with h01 | h10
  · exact h01 (hzero 0 1 (by decide))
  · exact h10 (hzero 1 0 (by decide))

lemma lift_step_ker_conj (h : P) (hirr : Irreducible h) (L : ℕ) (w : P)
    (hwL : h ^ L ∣ w ^ 2 + w + 1) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m + 1 ≤ L)
    (hSLm : ∀ N : Matrix (Fin 2) (Fin 2) (RMod h m), N.det = 1 → N ∈ GammaMat h L w hwL m (by omega))
    (U Uinv : Matrix (Fin 2) (Fin 2) (RMod h 1)) (hU : U.det = 1) (hUinvU : Uinv * U = 1)
    (A : Matrix (Fin 2) (Fin 2) (RMod h 1)) (hA : liftK h m A ∈ GammaMat h L w hwL (m + 1) hmL) :
    liftK h m (U * A * Uinv) ∈ GammaMat h L w hwL (m + 1) hmL := by
  have hm1' : 1 ≤ m + 1 := by omega
  rcases sl2_lift_from_one h hirr L w hwL hxp1_ord hm1 hmL hSLm U hU with
    ⟨G, hG, Ginv, hGinv, hGG, hrG⟩
  have hrGinv : (redR h hm1').mapMatrix Ginv = Uinv := by
    have h1 : U * (redR h hm1').mapMatrix Ginv = 1 := by
      rw [← hrG, ← map_mul, hGG, map_one]
    calc (redR h hm1').mapMatrix Ginv
        = (Uinv * U) * (redR h hm1').mapMatrix Ginv := by rw [hUinvU, one_mul]
      _ = Uinv * (U * (redR h hm1').mapMatrix Ginv) := by rw [mul_assoc]
      _ = Uinv := by rw [h1, mul_one]
  have hconj_eq : G * liftK h m A * Ginv = liftK h m (U * A * Uinv) := by
    rw [liftK_conj h hm1 G Ginv hGG A, hrG, hrGinv]
  rw [← hconj_eq]
  exact (GammaMat h L w hwL (m + 1) hmL).mul_mem
    ((GammaMat h L w hwL (m + 1) hmL).mul_mem hG hA) hGinv

lemma lift_step_ker (h : P) (hirr : Irreducible h) (L : ℕ) (hL1 : 1 ≤ L) (w : P)
    (hwL : h ^ L ∣ w ^ 2 + w + 1) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1) (hx15 : h ∣ X ^ 15 - 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m + 1 ≤ L)
    (hSLm : ∀ N : Matrix (Fin 2) (Fin 2) (RMod h m), N.det = 1 → N ∈ GammaMat h L w hwL m (by omega))
    (M0 : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) (hM0_mem : M0 ∈ GammaMat h L w hwL (m + 1) hmL)
    (hM0_det : M0.det = 1) (hM0_red : (redR h (Nat.le_succ m)).mapMatrix M0 = 1)
    (hM0_nonsc : M0 0 1 ≠ 0 ∨ M0 1 0 ≠ 0) :
    ∀ A : Matrix (Fin 2) (Fin 2) (RMod h 1), A 0 0 = A 1 1 →
      liftK h m A ∈ GammaMat h L w hwL (m + 1) hmL := by
  rcases exists_liftK_of_red_one h hirr hm1 M0 hM0_det hM0_red with ⟨A0, hA0tr, hM0eq⟩
  have hA0_nonsc := liftK_nonscalar_of_offdiag h M0 A0 hM0eq hM0_nonsc
  have hA0V : A0 ∈ {A | liftK h m A ∈ GammaMat h L w hwL (m + 1) hmL} :=
    Set.mem_ofPred.mpr (by rwa [← hM0eq])
  have hV := adjoint_generation h hirr L hL1 w hwL hx15
    {A | liftK h m A ∈ GammaMat h L w hwL (m + 1) hmL}
    (fun A hA B hB => Set.mem_ofPred.mpr (by
      rw [← liftK_add h hm1 A B]
      exact (GammaMat h L w hwL (m + 1) hmL).mul_mem
        (Set.mem_ofPred.mp hA) (Set.mem_ofPred.mp hB)))
    (fun U Uinv hU _ hUinvU A hA => Set.mem_ofPred.mpr
      (lift_step_ker_conj h hirr L w hwL hxp1_ord hm1 hmL hSLm U Uinv hU hUinvU A
        (Set.mem_ofPred.mp hA)))
    A0 hA0V hA0tr hA0_nonsc
  exact fun A hA => Set.mem_ofPred.mp (hV A hA)

lemma lift_step (h : P) (hirr : Irreducible h) (L : ℕ) (hL1 : 1 ≤ L) (w : P)
    (hwL : h ^ L ∣ w ^ 2 + w + 1) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1) (hx15 : h ∣ X ^ 15 - 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m + 1 ≤ L)
    (hSLm : ∀ N : Matrix (Fin 2) (Fin 2) (RMod h m), N.det = 1 → N ∈ GammaMat h L w hwL m (by omega))
    (M0 : Matrix (Fin 2) (Fin 2) (RMod h (m + 1))) (hM0_mem : M0 ∈ GammaMat h L w hwL (m + 1) hmL)
    (hM0_det : M0.det = 1) (hM0_red : (redR h (Nat.le_succ m)).mapMatrix M0 = 1)
    (hM0_nonsc : M0 0 1 ≠ 0 ∨ M0 1 0 ≠ 0) :
    ∀ N : Matrix (Fin 2) (Fin 2) (RMod h (m + 1)), N.det = 1 → N ∈ GammaMat h L w hwL (m + 1) hmL := by
  have hV_all := lift_step_ker h hirr L hL1 w hwL hxp1_ord hx15 hm1 hmL hSLm M0 hM0_mem
    hM0_det hM0_red hM0_nonsc
  intro N hN
  have hNred_det : ((redR h (Nat.le_succ m)).mapMatrix N).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ← map_mul, ← map_sub,
      ← Matrix.det_fin_two, hN, map_one]
  rcases sl2_lift_det_one h hirr L w hwL hxp1_ord hm1 hmL hSLm _ hNred_det with
    ⟨G, hG, hG_det, hG_red⟩
  rcases GammaMat_has_inv h L w hwL hxp1_ord (m + 1) hmL hG with ⟨Ginv, hGinv, hGG, hGG'⟩
  have hGinv_det : Ginv.det = 1 := by
    have := congrArg Matrix.det hGG
    rw [Matrix.det_mul, hG_det, one_mul, Matrix.det_one] at this; exact this
  have hNG_det : (N * Ginv).det = 1 := by rw [Matrix.det_mul, hN, hGinv_det, mul_one]
  have hNG_red : (redR h (Nat.le_succ m)).mapMatrix (N * Ginv) = 1 := by
    rw [map_mul, ← hG_red, ← map_mul, hGG, map_one]
  rcases exists_liftK_of_red_one h hirr hm1 (N * Ginv) hNG_det hNG_red with ⟨A, hAtr, hNG_eq⟩
  have hNG_mem : N * Ginv ∈ GammaMat h L w hwL (m + 1) hmL := by
    rw [hNG_eq]; exact hV_all A hAtr
  have heq : N = (N * Ginv) * G := by rw [mul_assoc, hGG', mul_one]
  rw [heq]
  exact (GammaMat h L w hwL (m + 1) hmL).mul_mem hNG_mem hG

lemma exists_diff_hm_mul (h : P) {m : ℕ}
    (A B : Matrix (Fin 2) (Fin 2) (RMod h (m + 1)))
    (hab : (redR h (Nat.le_succ m)).mapMatrix A = (redR h (Nat.le_succ m)).mapMatrix B) :
    ∃ R : Fin 2 → Fin 2 → RMod h (m + 1),
      ∀ i j, A i j = B i j + mkR h (m + 1) (h ^ m) * R i j := by
  have hentry : ∀ i j : Fin 2, ∃ r : RMod h (m + 1),
      A i j = B i j + mkR h (m + 1) (h ^ m) * r := by
    intro i j
    rcases Ideal.Quotient.mk_surjective (A i j - B i j) with ⟨p, hp⟩
    have h0 : mkR h m p = 0 := by
      have hij := congrFun (congrFun hab i) j
      have : redR h (Nat.le_succ m) (mkR h (m + 1) p) = 0 := by
        rw [hp, map_sub]
        change (redR h (Nat.le_succ m)).mapMatrix A i j -
          (redR h (Nat.le_succ m)).mapMatrix B i j = 0
        rw [hij, sub_self]
      exact this
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    rcases h0 with ⟨q, hq⟩
    refine ⟨mkR h (m + 1) q, ?_⟩
    rw [← map_mul, ← hq, hp]; ring
  choose R hR using hentry
  exact ⟨R, hR⟩

lemma hm_mul_eq_of_red1_eq (h : P) {m : ℕ} (hm1 : 1 ≤ m)
    (A B : Matrix (Fin 2) (Fin 2) (RMod h (m + 1)))
    (hred : (redR h (show 1 ≤ m + 1 by omega)).mapMatrix A =
            (redR h (show 1 ≤ m + 1 by omega)).mapMatrix B) :
    ∀ i j : Fin 2, mkR h (m + 1) (h ^ m) * A i j = mkR h (m + 1) (h ^ m) * B i j := by
  intro i j
  have hr : redR h (show 1 ≤ m + 1 by omega) (A i j) =
      redR h (show 1 ≤ m + 1 by omega) (B i j) :=
    congrFun (congrFun hred i) j
  rcases Ideal.Quotient.mk_surjective (A i j - B i j) with ⟨p, hp⟩
  have hdvd : h ∣ p := by
    rw [← mkR_one_eq_zero_iff]
    change redR h (show 1 ≤ m + 1 by omega) (mkR h (m + 1) p) = 0
    rw [hp, map_sub, hr, sub_self]
  rcases hdvd with ⟨r, hr'⟩
  have h0 : mkR h (m + 1) (h ^ m) * (A i j - B i j) = 0 := by
    rw [← hp, ← map_mul, hr', Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨r, by rw [pow_succ]; ring⟩
  linear_combination h0

lemma hm_mul_w_ne_zero (h : P) (hirr : Irreducible h) (L : ℕ) (hL1 : 1 ≤ L) (w : P)
    (hwL : h ^ L ∣ w ^ 2 + w + 1) (m : ℕ) :
    mkR h (m + 1) (h ^ m) * mkR h (m + 1) w ≠ 0 := by
  rw [← map_mul]
  intro h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  rcases h0 with ⟨r, hr⟩
  have hhm_ne : h ^ m ≠ 0 := pow_ne_zero m hirr.ne_zero
  have hdw : h ∣ w := by
    refine ⟨r, ?_⟩
    apply mul_left_cancel₀ hhm_ne
    rw [hr, pow_succ, mul_assoc]
  have h1 : h ∣ 1 := by
    have hw1 : h ∣ w ^ 2 + w + 1 := dvd_trans (dvd_pow_self h (by omega)) hwL
    have hw2 : h ∣ w ^ 2 + w := dvd_add (dvd_pow hdw (by decide)) hdw
    have : (1 : P) = (w ^ 2 + w + 1) - (w ^ 2 + w) := by ring
    rw [this]; exact dvd_sub hw1 hw2
  exact hirr.not_isUnit (isUnit_of_dvd_one h1)

lemma comm_M1_M2_ge_three (h : P) {m : ℕ} (hm3 : 3 ≤ m)
    (M1 M2 M1inv M2inv : Matrix (Fin 2) (Fin 2) (RMod h (m + 1)))
    (hM1_1 : M1 * M1inv = 1) (hM2_1 : M2 * M2inv = 1)
    (hM1_red : (redR h (Nat.le_succ m)).mapMatrix M1 =
      (redR h (Nat.le_succ m)).mapMatrix (E12 (mkR h (m + 1) h)))
    (hM2_red : (redR h (Nat.le_succ m)).mapMatrix M2 =
      (redR h (Nat.le_succ m)).mapMatrix (E21 (mkR h (m + 1) (h ^ (m - 2))))) :
    ∃ eps : P,
      M1 * M2 * M1inv * M2inv =
        !![1 + mkR h (m + 1) h * mkR h (m + 1) (h ^ (m - 2)), mkR h (m + 1) (h ^ m);
           mkR h (m + 1) (h ^ m) * mkR h (m + 1) eps,
             1 + mkR h (m + 1) h * mkR h (m + 1) (h ^ (m - 2))] ∧
      (M1 * M2 * M1inv * M2inv) * (M1 * M2 * M1inv * M2inv) = 1 := by
  have hm1 : 1 ≤ m := by omega
  have h2 := RMod_two_eq_zero h (m + 1)
  have hpow0 : ∀ k : ℕ, m + 1 ≤ k → mkR h (m + 1) (h ^ k) = 0 := by
    intro k hk
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow h hk
  set t := mkR h (m + 1) h
  set s := mkR h (m + 1) (h ^ (m - 2))
  set hm_el := mkR h (m + 1) (h ^ m)
  have ht_hm : t * hm_el = 0 := by
    rw [← map_mul, ← pow_succ']; exact hpow0 (m + 1) (le_refl _)
  have hs_hm : s * hm_el = 0 := by
    rw [← map_mul, ← pow_add]; exact hpow0 ((m - 2) + m) (by omega)
  have hhm_hm : hm_el * hm_el = 0 := hm_mul_hm_eq_zero h hm1
  rcases exists_diff_hm_mul h M1 (E12 t) hM1_red with ⟨R1, hR1⟩
  rcases exists_diff_hm_mul h M2 (E21 s) hM2_red with ⟨R2, hR2⟩
  have hM1_sq : M1 * M1 = 1 := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hR1, E12, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    · linear_combination hm_el * R1 0 0 * h2 + R1 1 0 * ht_hm + (R1 0 0 ^ 2 + R1 0 1 * R1 1 0) * hhm_hm
    · linear_combination (t + hm_el * R1 0 1) * h2 + (R1 0 0 + R1 1 1) * ht_hm +
        (R1 0 0 * R1 0 1 + R1 0 1 * R1 1 1) * hhm_hm
    · linear_combination hm_el * R1 1 0 * h2 + (R1 1 0 * R1 0 0 + R1 1 1 * R1 1 0) * hhm_hm
    · linear_combination hm_el * R1 1 1 * h2 + R1 1 0 * ht_hm + (R1 1 0 * R1 0 1 + R1 1 1 ^ 2) * hhm_hm
  have hM2_sq : M2 * M2 = 1 := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hR2, E21, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    · linear_combination hm_el * R2 0 0 * h2 + R2 0 1 * hs_hm + (R2 0 0 ^ 2 + R2 0 1 * R2 1 0) * hhm_hm
    · linear_combination hm_el * R2 0 1 * h2 + (R2 0 0 * R2 0 1 + R2 0 1 * R2 1 1) * hhm_hm
    · linear_combination (s + hm_el * R2 1 0) * h2 + (R2 0 0 + R2 1 1) * hs_hm +
        (R2 1 0 * R2 0 0 + R2 1 1 * R2 1 0) * hhm_hm
    · linear_combination hm_el * R2 1 1 * h2 + R2 0 1 * hs_hm + (R2 1 0 * R2 0 1 + R2 1 1 ^ 2) * hhm_hm
  have hM1inv_eq : M1inv = M1 := by
    calc M1inv = (M1 * M1) * M1inv := by rw [hM1_sq, one_mul]
      _ = M1 * (M1 * M1inv) := by rw [mul_assoc]
      _ = M1 := by rw [hM1_1, mul_one]
  have hM2inv_eq : M2inv = M2 := by
    calc M2inv = (M2 * M2) * M2inv := by rw [hM2_sq, one_mul]
      _ = M2 * (M2 * M2inv) := by rw [mul_assoc]
      _ = M2 := by rw [hM2_1, mul_one]
  set C := M1 * M2 * M1inv * M2inv
  have ht2s2 : t * t * (s * s) = 0 := by
    have : t * t * (s * s) = mkR h (m + 1) (h ^ (2 + 2 * (m - 2))) := by
      simp only [t, s, ← map_mul, ← pow_add]; congr 1; ring
    rw [this]; exact hpow0 _ (by omega)
  have hts_hm : t * s * hm_el = 0 := by rw [mul_assoc, hs_hm, mul_zero]
  have hM1M2 : ∀ i j, (M1 * M2) i j = (E12 t * E21 s) i j + hm_el * (R1 i j + R2 i j) := by
    intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hR1, hR2, E12, E21, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · linear_combination R1 0 1 * hs_hm + R2 1 0 * ht_hm +
        (R1 0 0 * R2 0 0 + R1 0 1 * R2 1 0) * hhm_hm
    · linear_combination R2 1 1 * ht_hm + (R1 0 0 * R2 0 1 + R1 0 1 * R2 1 1) * hhm_hm
    · linear_combination R1 1 1 * hs_hm + (R1 1 0 * R2 0 0 + R1 1 1 * R2 1 0) * hhm_hm
    · linear_combination (R1 1 0 * R2 0 1 + R1 1 1 * R2 1 1) * hhm_hm
  have ht2s : t ^ 2 * s = hm_el := by
    have hexp : 2 + (m - 2) = m := by omega
    simp only [t, s, hm_el, ← map_pow, ← map_mul, ← pow_add, hexp]
  have hts2 : ∃ eps : P, t * s ^ 2 = hm_el * mkR h (m + 1) eps := by
    refine ⟨h ^ (m - 3), ?_⟩
    simp only [t, s, hm_el, ← map_pow, ← map_mul, ← pow_mul]
    rw [← pow_succ', ← pow_add, show (m - 2) * 2 + 1 = m + (m - 3) by omega]
  rcases hts2 with ⟨eps, heps⟩
  have hC_entries : C = !![1 + t * s, hm_el; hm_el * mkR h (m + 1) eps, 1 + t * s] := by
    have hC1 : C = (M1 * M2) * (M1 * M2) := by simp [C, hM1inv_eq, hM2inv_eq, mul_assoc]
    rw [hC1]
    set Q00 := R1 0 0 + R2 0 0
    set Q01 := R1 0 1 + R2 0 1
    set Q10 := R1 1 0 + R2 1 0
    set Q11 := R1 1 1 + R2 1 1
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hM1M2, E12, E21, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · linear_combination (t * s + hm_el * Q00) * h2 + ht2s2 +
        (2 * Q00) * hts_hm + Q01 * hs_hm + Q10 * ht_hm + (Q00 ^ 2 + Q01 * Q10) * hhm_hm
    · linear_combination ht2s + (t + hm_el * Q01) * h2 + Q01 * hts_hm + (Q00 + Q11) * ht_hm +
        (Q00 * Q01 + Q01 * Q11) * hhm_hm
    · linear_combination heps + (s + hm_el * Q10) * h2 + Q10 * hts_hm + (Q00 + Q11) * hs_hm +
        (Q10 * Q00 + Q11 * Q10) * hhm_hm
    · linear_combination (hm_el * Q11) * h2 + Q01 * hs_hm + Q10 * ht_hm +
        (Q10 * Q01 + Q11 ^ 2) * hhm_hm
  have h1ts_sq : (1 + t * s) * (1 + t * s) = 1 := by
    linear_combination (t * s) * h2 + ht2s2
  have hC_sq : C * C = 1 := by
    rw [hC_entries]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    · linear_combination h1ts_sq + mkR h (m + 1) eps * hhm_hm
    · linear_combination (1 + t * s) * hm_el * h2
    · linear_combination (1 + t * s) * hm_el * mkR h (m + 1) eps * h2
    · linear_combination h1ts_sq + mkR h (m + 1) eps * hhm_hm
  exact ⟨eps, hC_entries, hC_sq⟩

lemma lift_ge_three (h : P) (hirr : Irreducible h) (L : ℕ) (hL1 : 1 ≤ L) (w : P)
    (hwL : h ^ L ∣ w ^ 2 + w + 1) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1) (hx15 : h ∣ X ^ 15 - 1)
    {m : ℕ} (hm3 : 3 ≤ m) (hmL : m + 1 ≤ L)
    (hSLm : ∀ N : Matrix (Fin 2) (Fin 2) (RMod h m), N.det = 1 → N ∈ GammaMat h L w hwL m (by omega)) :
    ∀ N : Matrix (Fin 2) (Fin 2) (RMod h (m + 1)), N.det = 1 → N ∈ GammaMat h L w hwL (m + 1) hmL := by
  have hm1 : 1 ≤ m := by omega
  have h2 := RMod_two_eq_zero h (m + 1)
  rcases hSLm (E12 (mkR h m h)) (det_E12 _) with ⟨q1, hq1, hq1_eq⟩
  rcases hSLm (E21 (mkR h m (h ^ (m - 2)))) (det_E21 _) with ⟨q2, hq2, hq2_eq⟩
  have hwm : (mkR h m w) ^ 2 + mkR h m w + 1 = 0 := w_sq_eq_zero_RMod h L w hwL (by omega)
  have hwm_inv : mkR h m w * (mkR h m w + 1) = 1 := by
    linear_combination hwm - RMod_two_eq_zero h m
  rcases hSLm (DMat (mkR h m w) (mkR h m w + 1)) (by rw [det_DMat, hwm_inv]) with ⟨qD, hqD, hqD_eq⟩
  set M1 := psiM h L w hwL (m + 1) hmL q1
  set M2 := psiM h L w hwL (m + 1) hmL q2
  set MD := psiM h L w hwL (m + 1) hmL qD
  have hM1 : M1 ∈ GammaMat h L w hwL (m + 1) hmL := ⟨q1, hq1, rfl⟩
  have hM2 : M2 ∈ GammaMat h L w hwL (m + 1) hmL := ⟨q2, hq2, rfl⟩
  have hMD : MD ∈ GammaMat h L w hwL (m + 1) hmL := ⟨qD, hqD, rfl⟩
  rcases GammaMat_has_inv h L w hwL hxp1_ord (m + 1) hmL hM1 with ⟨M1inv, hM1inv, hM1_1, _⟩
  rcases GammaMat_has_inv h L w hwL hxp1_ord (m + 1) hmL hM2 with ⟨M2inv, hM2inv, hM2_1, _⟩
  rcases GammaMat_has_inv h L w hwL hxp1_ord (m + 1) hmL hMD with ⟨MDinv, hMDinv, hMD_1, _⟩
  set t := mkR h (m + 1) h
  set s := mkR h (m + 1) (h ^ (m - 2))
  set hm_el := mkR h (m + 1) (h ^ m)
  have hhm_hm : hm_el * hm_el = 0 := hm_mul_hm_eq_zero h hm1
  have hts_hm : t * s * hm_el = 0 := by
    have hs_hm : s * hm_el = 0 := by
      rw [← map_mul, ← pow_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow h (by omega)
    rw [mul_assoc, hs_hm, mul_zero]
  have hM1_red : (redR h (Nat.le_succ m)).mapMatrix M1 =
      (redR h (Nat.le_succ m)).mapMatrix (E12 t) := by
    rw [red_psiM h L w hwL (Nat.le_succ m) hmL q1, hq1_eq]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [E12, t]
  have hM2_red : (redR h (Nat.le_succ m)).mapMatrix M2 =
      (redR h (Nat.le_succ m)).mapMatrix (E21 s) := by
    rw [red_psiM h L w hwL (Nat.le_succ m) hmL q2, hq2_eq]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [E21, s]
  set C := M1 * M2 * M1inv * M2inv
  have hC_mem : C ∈ GammaMat h L w hwL (m + 1) hmL :=
    (GammaMat h L w hwL (m + 1) hmL).mul_mem ((GammaMat h L w hwL (m + 1) hmL).mul_mem
      ((GammaMat h L w hwL (m + 1) hmL).mul_mem hM1 hM2) hM1inv) hM2inv
  rcases comm_M1_M2_ge_three h hm3 M1 M2 M1inv M2inv hM1_1 hM2_1 hM1_red hM2_red with
    ⟨eps, hC_entries, hC_sq⟩
  change C = !![1 + t * s, hm_el; hm_el * mkR h (m + 1) eps, 1 + t * s] at hC_entries
  change C * C = 1 at hC_sq
  set M0 := MD * C * MDinv * C
  have hM0_mem : M0 ∈ GammaMat h L w hwL (m + 1) hmL :=
    (GammaMat h L w hwL (m + 1) hmL).mul_mem ((GammaMat h L w hwL (m + 1) hmL).mul_mem
      ((GammaMat h L w hwL (m + 1) hmL).mul_mem hMD hC_mem) hMDinv) hC_mem
  have hM0_det : M0.det = 1 := by
    have hdD : MD.det * MDinv.det = 1 := by rw [← Matrix.det_mul, hMD_1, Matrix.det_one]
    have hdC : C.det * C.det = 1 := by rw [← Matrix.det_mul, hC_sq, Matrix.det_one]
    calc M0.det = (MD.det * MDinv.det) * (C.det * C.det) := by simp [M0, Matrix.det_mul]; ring
      _ = 1 := by rw [hdD, hdC, one_mul]
  have hC_red : (redR h (Nat.le_succ m)).mapMatrix C =
      Matrix.scalar (Fin 2) (1 + mkR h m h * mkR h m (h ^ (m - 2))) := by
    rw [hC_entries]
    have hhm0 : redR h (Nat.le_succ m) hm_el = 0 := by
      change mkR h m (h ^ m) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Matrix.scalar, t, s, hhm0]
  have hM0_red : (redR h (Nat.le_succ m)).mapMatrix M0 = 1 := by
    have hC_red_sq : (redR h (Nat.le_succ m)).mapMatrix C * (redR h (Nat.le_succ m)).mapMatrix C = 1 := by
      rw [← map_mul, hC_sq, map_one]
    have hcomm_sc : (redR h (Nat.le_succ m)).mapMatrix MD * (redR h (Nat.le_succ m)).mapMatrix C =
        (redR h (Nat.le_succ m)).mapMatrix C * (redR h (Nat.le_succ m)).mapMatrix MD := by
      rw [hC_red]
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        (simp only [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
          ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]; ring)
    simp only [M0, map_mul]
    calc (redR h (Nat.le_succ m)).mapMatrix MD * (redR h (Nat.le_succ m)).mapMatrix C *
          (redR h (Nat.le_succ m)).mapMatrix MDinv * (redR h (Nat.le_succ m)).mapMatrix C
        = (redR h (Nat.le_succ m)).mapMatrix C *
          ((redR h (Nat.le_succ m)).mapMatrix MD * (redR h (Nat.le_succ m)).mapMatrix MDinv) *
          (redR h (Nat.le_succ m)).mapMatrix C := by rw [hcomm_sc]; simp only [mul_assoc]
      _ = (redR h (Nat.le_succ m)).mapMatrix C * (redR h (Nat.le_succ m)).mapMatrix C := by
          rw [← map_mul, hMD_1, map_one, mul_one]
      _ = 1 := hC_red_sq
  have hD1_eq : (redR h (show 1 ≤ m + 1 by omega)).mapMatrix MD =
      DMat (mkR h 1 w) (mkR h 1 w + 1) := by
    rw [← redR_mapMatrix_comp h hm1 (Nat.le_succ m) MD,
      red_psiM h L w hwL (Nat.le_succ m) hmL qD, hqD_eq]
    ext r s'; rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
      simp [DMat]
  have hMD_mod1 : ∀ i j : Fin 2, hm_el * MD i j =
      hm_el * DMat (mkR h (m + 1) w) (mkR h (m + 1) w + 1) i j := by
    refine hm_mul_eq_of_red1_eq h hm1 MD (DMat (mkR h (m + 1) w) (mkR h (m + 1) w + 1)) ?_
    rw [hD1_eq]
    ext r s'; rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
      simp [DMat]
  have hMDinv_mod1 : ∀ i j : Fin 2, hm_el * MDinv i j =
      hm_el * DMat (mkR h (m + 1) w + 1) (mkR h (m + 1) w) i j := by
    refine hm_mul_eq_of_red1_eq h hm1 MDinv (DMat (mkR h (m + 1) w + 1) (mkR h (m + 1) w)) ?_
    have hprod1 : DMat (mkR h 1 w) (mkR h 1 w + 1) *
        (redR h (show 1 ≤ m + 1 by omega)).mapMatrix MDinv = 1 := by
      rw [← hD1_eq, ← map_mul, hMD_1, map_one]
    have hw1 : (mkR h 1 w) ^ 2 + mkR h 1 w + 1 = 0 := w_sq_eq_zero_RMod h L w hwL hL1
    have hw1_inv : mkR h 1 w * (mkR h 1 w + 1) = 1 := by
      linear_combination hw1 - RMod_two_eq_zero h 1
    have hD1_inv : DMat (mkR h 1 w + 1) (mkR h 1 w) * DMat (mkR h 1 w) (mkR h 1 w + 1) = 1 := by
      rw [DMat_mul, mul_comm (mkR h 1 w + 1), hw1_inv]
      ext r s'; rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
        simp [DMat]
    have hEq : (redR h (show 1 ≤ m + 1 by omega)).mapMatrix MDinv =
        DMat (mkR h 1 w + 1) (mkR h 1 w) := by
      calc (redR h (show 1 ≤ m + 1 by omega)).mapMatrix MDinv
          = (DMat (mkR h 1 w + 1) (mkR h 1 w) * DMat (mkR h 1 w) (mkR h 1 w + 1)) *
              (redR h (show 1 ≤ m + 1 by omega)).mapMatrix MDinv := by rw [hD1_inv, one_mul]
        _ = DMat (mkR h 1 w + 1) (mkR h 1 w) *
              (DMat (mkR h 1 w) (mkR h 1 w + 1) *
                (redR h (show 1 ≤ m + 1 by omega)).mapMatrix MDinv) := by rw [mul_assoc]
        _ = DMat (mkR h 1 w + 1) (mkR h 1 w) := by rw [hprod1, mul_one]
    rw [hEq]
    ext r s'; rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
      simp [DMat]
  have hM0_01 : M0 0 1 = hm_el * mkR h (m + 1) w := by
    have hw_m1 : (mkR h (m + 1) w) ^ 2 + mkR h (m + 1) w + 1 = 0 := w_sq_eq_zero_RMod h L w hwL hmL
    have hMD00 : hm_el * MD 0 0 = hm_el * mkR h (m + 1) w := by simpa [DMat] using hMD_mod1 0 0
    have hMD01 : hm_el * MD 0 1 = 0 := by simpa [DMat] using hMD_mod1 0 1
    have hMDinv11 : hm_el * MDinv 1 1 = hm_el * mkR h (m + 1) w := by simpa [DMat] using hMDinv_mod1 1 1
    have hDD00 : MD 0 0 * MDinv 0 0 + MD 0 1 * MDinv 1 0 = 1 := by
      have := congrFun (congrFun hMD_1 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have hDD01 : MD 0 0 * MDinv 0 1 + MD 0 1 * MDinv 1 1 = 0 := by
      have := congrFun (congrFun hMD_1 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    set B := MD * C * MDinv
    have hB00 : B 0 0 * hm_el = hm_el := by
      have h0 : B 0 0 = (1 + t * s) * (MD 0 0 * MDinv 0 0 + MD 0 1 * MDinv 1 0) +
          hm_el * (MD 0 0 * MDinv 1 0 + MD 0 1 * mkR h (m + 1) eps * MDinv 0 0) := by
        simp only [B, hC_entries, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [h0, hDD00, mul_one]
      linear_combination hts_hm + (MD 0 0 * MDinv 1 0 + MD 0 1 * mkR h (m + 1) eps * MDinv 0 0) * hhm_hm
    have hB01 : B 0 1 = hm_el * (mkR h (m + 1) w) ^ 2 := by
      have h0 : B 0 1 = (1 + t * s) * (MD 0 0 * MDinv 0 1 + MD 0 1 * MDinv 1 1) +
          (hm_el * MD 0 0) * MDinv 1 1 + (hm_el * MD 0 1) * (mkR h (m + 1) eps * MDinv 0 1) := by
        simp only [B, hC_entries, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [h0, hDD01, mul_zero, zero_add, hMD01, zero_mul, add_zero, hMD00]
      calc hm_el * mkR h (m + 1) w * MDinv 1 1
          = mkR h (m + 1) w * (hm_el * MDinv 1 1) := by ring
        _ = mkR h (m + 1) w * (hm_el * mkR h (m + 1) w) := by rw [hMDinv11]
        _ = hm_el * (mkR h (m + 1) w) ^ 2 := by ring
    have hM0_step : M0 0 1 = B 0 0 * hm_el + B 0 1 * (1 + t * s) := by
      simp only [M0, B, hC_entries, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hM0_step, hB00, hB01]
    linear_combination (mkR h (m + 1) w) ^ 2 * hts_hm + hm_el * hw_m1 -
      hm_el * mkR h (m + 1) w * h2
  have hM0_01_ne : M0 0 1 ≠ 0 := by
    rw [hM0_01]
    exact hm_mul_w_ne_zero h hirr L hL1 w hwL m
  exact lift_step h hirr L hL1 w hwL hxp1_ord hx15 hm1 hmL hSLm M0 hM0_mem hM0_det hM0_red
    (Or.inl hM0_01_ne)

end LiftingEngine

/-! ### Section 9: Base case `m = 1, 2, 3` from computable witnesses -/

section BaseWitnesses

lemma sl2_base_of_words (h : P) (hirr : Irreducible h) (hdeg : h.natDegree = 4)
    (L : ℕ) (hL1 : 1 ≤ L) (w0L m_lo1 : List Bool) (w : P)
    (hh1 : h = X ^ 4 + toPoly m_lo1) (hm1_len : m_lo1.length ≤ 4) (hw0_len : w0L.length ≤ 4)
    (hwL : h ^ L ∣ w ^ 2 + w + 1) (hw_mod : h ∣ w - toPoly w0L)
    (wE1 wEx wEx2 wEx3 wW : List ℕ)
    (hE1 : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wE1) =
      ([true, false, false, false], [true, false, false, false],
       [false, false, false, false], [true, false, false, false]))
    (hEx : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wEx) =
      ([true, false, false, false], [false, true, false, false],
       [false, false, false, false], [true, false, false, false]))
    (hEx2 : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wEx2) =
      ([true, false, false, false], [false, false, true, false],
       [false, false, false, false], [true, false, false, false]))
    (hEx3 : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wEx3) =
      ([true, false, false, false], [false, false, false, true],
       [false, false, false, false], [true, false, false, false]))
    (hW : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wW) =
      ([false, false, false, false], [true, false, false, false],
       [true, false, false, false], [false, false, false, false])) :
    ∀ M : Matrix (Fin 2) (Fin 2) (RMod h 1), M.det = 1 → M ∈ GammaMat h L w hwL 1 hL1 := by
  have hh1' : h ^ 1 = X ^ 4 + toPoly m_lo1 := by rw [pow_one]; exact hh1
  have hw_eq : mkR h 1 w = mkR h 1 (toPoly w0L) := (mkR_one_eq_iff h _ _).mpr hw_mod
  have hw0_sq : (mkR h 1 (toPoly w0L)) ^ 2 + mkR h 1 (toPoly w0L) + 1 = 0 := by
    rw [← hw_eq]; exact w_sq_eq_zero_RMod h L w hwL hL1
  have eval_word_eq : ∀ (word : List ℕ) (r : List Bool × List Bool × List Bool × List Bool),
      psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 word) = r →
      psiM h L w hwL 1 hL1 (evalWord word) =
        !![mkR h 1 (toPoly r.1), mkR h 1 (toPoly r.2.1);
           mkR h 1 (toPoly r.2.2.1), mkR h 1 (toPoly r.2.2.2)] := by
    intro word r hr
    have hq_eq : Quat.map (mkR h 1) X (evalWordL 4 m_lo1 word).toQGlobal =
        Quat.map (mkR h 1) X (evalWord word) :=
      evalWordL_map_eq 4 m_lo1 (h ^ 1) (by omega) hh1' hm1_len word
    have hpsi := psiL_eq_toMatrix 4 m_lo1 w0L (h ^ 1) hh1' hm1_len hw0_len (by omega)
      hw0_sq (evalWordL 4 m_lo1 word) (evalWordL_lenLe 4 m_lo1 (by omega) hm1_len word)
    rw [hr] at hpsi
    have hmat_eq : psiM h L w hwL 1 hL1 (evalWord word) =
        Quat.toMatrix (x := mkR h 1 X) (mkR h 1 (toPoly w0L)) hw0_sq
          (Quat.map (mkR h 1) X (evalWordL 4 m_lo1 word).toQGlobal) := by
      rw [hq_eq]
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [psiM, Quat.toMatrix, hw_eq]
    rw [hmat_eq, hpsi]
  have hE12_1 : E12 (1 : RMod h 1) ∈ GammaMat h L w hwL 1 hL1 := by
    refine ⟨evalWord wE1, evalWord_mem wE1, ?_⟩
    rw [eval_word_eq wE1 _ hE1]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [E12, toPoly]
  have hE12_x : E12 (mkR h 1 X) ∈ GammaMat h L w hwL 1 hL1 := by
    refine ⟨evalWord wEx, evalWord_mem wEx, ?_⟩
    rw [eval_word_eq wEx _ hEx]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [E12, toPoly]
  have hE12_x2 : E12 (mkR h 1 (X ^ 2)) ∈ GammaMat h L w hwL 1 hL1 := by
    refine ⟨evalWord wEx2, evalWord_mem wEx2, ?_⟩
    rw [eval_word_eq wEx2 _ hEx2]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [E12, toPoly, sq]
  have hE12_x3 : E12 (mkR h 1 (X ^ 3)) ∈ GammaMat h L w hwL 1 hL1 := by
    refine ⟨evalWord wEx3, evalWord_mem wEx3, ?_⟩
    rw [eval_word_eq wEx3 _ hEx3]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [E12, toPoly, pow_succ, mul_assoc]
  have hW_mem : (WMat : Matrix (Fin 2) (Fin 2) (RMod h 1)) ∈ GammaMat h L w hwL 1 hL1 := by
    refine ⟨evalWord wW, evalWord_mem wW, ?_⟩
    rw [eval_word_eq wW _ hW]
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [WMat, toPoly]
  have hmon : h.Monic := by
    rw [Polynomial.Monic]
    have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    rcases zmod2_cases h.leadingCoeff with h0 | h1'
    · exact absurd h0 hlc_ne
    · exact h1'
  have hE12_all : ∀ t : RMod h 1, E12 t ∈ GammaMat h L w hwL 1 hL1 := by
    intro t
    rcases Ideal.Quotient.mk_surjective t with ⟨p, rfl⟩
    have hmod_eq : mkR h 1 p = mkR h 1 (p %ₘ h) := by
      rw [mkR_one_eq_iff]
      refine ⟨p /ₘ h, ?_⟩
      have hdiv := Polynomial.modByMonic_add_div p h
      linear_combination -hdiv
    rw [hmod_eq]
    set q := p %ₘ h
    have hq_deg : q.degree < 4 := by
      have := Polynomial.degree_modByMonic_lt p hmon
      rwa [Polynomial.degree_eq_natDegree hirr.ne_zero, hdeg] at this
    have hq_exp : q = C (q.coeff 0) + C (q.coeff 1) * X + C (q.coeff 2) * X ^ 2 +
        C (q.coeff 3) * X ^ 3 := by
      by_cases h0 : q = 0
      · rw [h0]; simp
      · have hlt : q.natDegree < 4 := by
          rw [Polynomial.degree_eq_natDegree h0] at hq_deg
          exact WithBot.coe_lt_coe.mp hq_deg
        have hsum := Polynomial.as_sum_range_C_mul_X_pow q
        have hzero : ∀ k, q.natDegree < k → q.coeff k = 0 :=
          fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk
        interval_cases hd : q.natDegree
        · simp [hzero 1 (by omega),
            hzero 2 (by omega), hzero 3 (by omega)] at hsum ⊢; exact hsum
        · simp [Finset.sum_range_succ, hzero 2 (by omega),
            hzero 3 (by omega)] at hsum ⊢; exact hsum
        · simp [Finset.sum_range_succ, hzero 3 (by omega)] at hsum ⊢; exact hsum
        · simp [Finset.sum_range_succ] at hsum ⊢; exact hsum
    rw [hq_exp]
    simp only [map_add, map_mul]
    rw [← E12_add, ← E12_add, ← E12_add]
    have hterm : ∀ (c : ZMod 2) (u : RMod h 1), E12 u ∈ GammaMat h L w hwL 1 hL1 →
        E12 (mkR h 1 (C c) * u) ∈ GammaMat h L w hwL 1 hL1 := by
      intro c u hu
      rcases zmod2_cases c with rfl | rfl
      · simp [E12_zero, (GammaMat _ _ _ _ _ _).one_mem]
      · simpa using hu
    refine (GammaMat _ _ _ _ _ _).mul_mem
      ((GammaMat _ _ _ _ _ _).mul_mem
        ((GammaMat _ _ _ _ _ _).mul_mem ?_ ?_) ?_) ?_
    · have := hterm (q.coeff 0) 1 hE12_1; simpa using this
    · exact hterm (q.coeff 1) (mkR h 1 X) hE12_x
    · exact hterm (q.coeff 2) (mkR h 1 (X ^ 2)) hE12_x2
    · exact hterm (q.coeff 3) (mkR h 1 (X ^ 3)) hE12_x3
  have hE21_all : ∀ t : RMod h 1, E21 t ∈ GammaMat h L w hwL 1 hL1 := by
    intro t
    rw [← WMat_conj_E12]
    exact (GammaMat _ _ _ _ _ _).mul_mem ((GammaMat _ _ _ _ _ _).mul_mem hW_mem (hE12_all t)) hW_mem
  exact sl2_RMod_mem_of_E12_E21 h hirr 1 (le_refl 1) (GammaMat h L w hwL 1 hL1) hE12_all hE21_all

lemma lift_m2_of_witness (h : P) (hirr : Irreducible h) (hdeg : h.natDegree = 4)
    (L : ℕ) (hL2 : 2 ≤ L) (w : P) (hwL : h ^ L ∣ w ^ 2 + w + 1)
    (hnotX : ¬ h ∣ X) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1) (hx15 : h ∣ X ^ 15 - 1)
    (m_lo1 m_lo2 : List Bool) (hh1 : h = X ^ 4 + toPoly m_lo1) (hh2 : h ^ 2 = X ^ 8 + toPoly m_lo2)
    (hm1_len : m_lo1.length ≤ 4) (hm2_len : m_lo2.length ≤ 8)
    (w_list : List ℕ) (o1Bits ginv2Bits : List Bool) (ox1 : ℕ)
    (hox1 : h ∣ (X + 1) ^ ox1 - 1) (hox1_pos : 1 ≤ ox1)
    (hginv2_bits : bitsToNat ginv2Bits = 4 * ox1 - 1)
    (hord1 : qIsOneL (qPowBits 4 m_lo1 (evalWordL 4 m_lo1 w_list) o1Bits) = true)
    (hcomm2_nz : (let p2 := qPowBits 8 m_lo2 (evalWordL 8 m_lo2 w_list) o1Bits
                  let ginv := qPowBits 8 m_lo2 g0L ginv2Bits
                  qMulMod 8 m_lo2 (qMulMod 8 m_lo2 g0L p2) (qMulMod 8 m_lo2 ginv p2)).c.any id = true)
    (hSL1 : ∀ N : Matrix (Fin 2) (Fin 2) (RMod h 1), N.det = 1 → N ∈ GammaMat h L w hwL 1 (by omega)) :
    ∀ N : Matrix (Fin 2) (Fin 2) (RMod h 2), N.det = 1 → N ∈ GammaMat h L w hwL 2 hL2 := by
  have hh1' : h ^ 1 = X ^ 4 + toPoly m_lo1 := by rw [pow_one]; exact hh1
  set o1 := bitsToNat o1Bits
  set p := (evalWord w_list) ^ o1
  have hp_mem : p ∈ Lambda := Lambda.pow_mem (evalWord_mem w_list) o1
  have hp_red1 : Quat.map (mkR h 1) X p = 1 := by
    have h1 := evalWordL_map_eq 4 m_lo1 (h ^ 1) (by omega) hh1' hm1_len w_list
    have h2 := qPowBits_map_eq 4 m_lo1 (h ^ 1) (by omega) hh1' hm1_len (evalWordL 4 m_lo1 w_list)
      (evalWordL_lenLe 4 m_lo1 (by omega) hm1_len w_list) o1Bits
    have hone : (qPowBits 4 m_lo1 (evalWordL 4 m_lo1 w_list) o1Bits).toQGlobal = 1 :=
      toQGlobal_eq_one_of_qIsOneL _ hord1
    dsimp only at h1 h2
    rw [hone, map_one] at h2
    change Quat.map (mkR h 1) X ((evalWord w_list) ^ o1) = 1
    rw [map_pow, ← h1, ← h2]
  set comm := g0 * p * g0 ^ (4 * ox1 - 1) * p
  have hcomm_mem : comm ∈ Lambda :=
    Lambda.mul_mem (Lambda.mul_mem (Lambda.mul_mem g0_mem hp_mem) (Lambda.pow_mem g0_mem _)) hp_mem
  have hxp1_2 : (mkR h 2 (X + 1)) ^ (2 * ox1) = 1 := by
    rw [← map_pow, ← map_one (mkR h 2), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have h1 : h ^ 2 ∣ ((X + 1 : P) ^ ox1 - 1) ^ 2 := pow_dvd_pow_of_dvd hox1 2
    have h2 : ((X + 1 : P) ^ ox1 - 1) ^ 2 = (X + 1 : P) ^ (2 * ox1) - 1 := by
      have := char2_sub_pow_two_pow P_two_eq_zero 1 ((X + 1 : P) ^ ox1) 1
      simpa [← pow_mul, mul_comm ox1 2] using this
    rwa [h2] at h1
  have hM0_det : (psiM h L w hwL 2 hL2 comm).det = 1 := by
    rw [det_psiM]
    simp only [comm, Quat.norm_mul, Quat.norm_pow, norm_g0, map_mul, map_pow]
    have hg0_prod : mkR h 2 (X + 1) * (mkR h 2 (X + 1)) ^ (4 * ox1 - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega),
        show 4 * ox1 = 2 * ox1 * 2 by omega, pow_mul, hxp1_2, one_pow]
    have hp_norm2 : (mkR h 2 (Quat.norm p)) ^ 2 = 1 := by
      have hp_norm1 : h ∣ Quat.norm p - 1 := by
        rw [← mkR_one_eq_iff, map_one, ← Quat.norm_map, hp_red1, Quat.norm_one]
      rw [← map_pow, ← map_one (mkR h 2), Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have h1 : h ^ 2 ∣ (Quat.norm p - 1) ^ 2 := pow_dvd_pow_of_dvd hp_norm1 2
      have h2 : (Quat.norm p - 1) ^ 2 = (Quat.norm p) ^ 2 - 1 := by
        linear_combination -(Quat.norm p - 1) * P_two_eq_zero
      rwa [h2] at h1
    calc mkR h 2 (X + 1) * mkR h 2 (Quat.norm p) * (mkR h 2 (X + 1)) ^ (4 * ox1 - 1) *
          mkR h 2 (Quat.norm p)
        = (mkR h 2 (X + 1) * (mkR h 2 (X + 1)) ^ (4 * ox1 - 1)) * (mkR h 2 (Quat.norm p)) ^ 2 := by
            ring
      _ = 1 := by rw [hg0_prod, hp_norm2, one_mul]
  have hM0_red : (redR h (Nat.le_succ 1)).mapMatrix (psiM h L w hwL 2 hL2 comm) = 1 := by
    rw [red_psiM h L w hwL (Nat.le_succ 1) hL2 comm]
    have hg0_4 : (Quat.map (mkR h 1) X g0) ^ (4 * ox1) = 1 := by
      rw [show 4 * ox1 = 2 * (2 * ox1) by omega, pow_mul, ← map_pow, g0_sq]
      have hxp1_1 : (mkR h 1 (X + 1)) ^ (2 * ox1) = 1 := by
        have := congrArg (redR h (Nat.le_succ 1)) hxp1_2
        simpa using this
      change (⟨mkR h 1 (X + 1), 0, 0, 0⟩ : Quat (mkR h 1 X)) ^ (2 * ox1) = 1
      rw [Quat.scalar_pow, hxp1_1]; apply Quat.ext <;> simp
    have hcomm_q : Quat.map (mkR h 1) X comm = 1 := by
      simp only [comm, map_mul, map_pow, hp_red1, mul_one]
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hg0_4]
    rw [psiM, RingHom.comp_apply, hcomm_q, map_one]
  set p2L := qPowBits 8 m_lo2 (evalWordL 8 m_lo2 w_list) o1Bits
  set ginvL := qPowBits 8 m_lo2 g0L ginv2Bits
  set commL := qMulMod 8 m_lo2 (qMulMod 8 m_lo2 g0L p2L) (qMulMod 8 m_lo2 ginvL p2L)
  have hp2L_len : p2L.lenLe 8 :=
    qPowBits_lenLe 8 m_lo2 (by omega) hm2_len _ (evalWordL_lenLe 8 m_lo2 (by omega) hm2_len w_list) o1Bits
  have hginvL_len : ginvL.lenLe 8 :=
    qPowBits_lenLe 8 m_lo2 (by omega) hm2_len g0L (genLOfNat_lenLe 0 8 (by omega)) ginv2Bits
  have hg0L_len : g0L.lenLe 8 := genLOfNat_lenLe 0 8 (by omega)
  have hcommL_len : commL.lenLe 8 :=
    qMulMod_lenLe 8 m_lo2 _ _ hm2_len (qMulMod_lenLe 8 m_lo2 _ _ hm2_len hg0L_len hp2L_len)
      (qMulMod_lenLe 8 m_lo2 _ _ hm2_len hginvL_len hp2L_len)
  have hcommL_eq : Quat.map (mkR h 2) X commL.toQGlobal = Quat.map (mkR h 2) X comm := by
    have h1 := evalWordL_map_eq 8 m_lo2 (h ^ 2) (by omega) hh2 hm2_len w_list
    have h2 := qPowBits_map_eq 8 m_lo2 (h ^ 2) (by omega) hh2 hm2_len _
      (evalWordL_lenLe 8 m_lo2 (by omega) hm2_len w_list) o1Bits
    have h3 := qPowBits_map_eq 8 m_lo2 (h ^ 2) (by omega) hh2 hm2_len g0L hg0L_len ginv2Bits
    have h4 := qMulMod_map_eq 8 m_lo2 (h ^ 2) hh2 hm2_len g0L p2L hg0L_len hp2L_len
    have h5 := qMulMod_map_eq 8 m_lo2 (h ^ 2) hh2 hm2_len ginvL p2L hginvL_len hp2L_len
    have h6 := qMulMod_map_eq 8 m_lo2 (h ^ 2) hh2 hm2_len _ _
      (qMulMod_lenLe 8 m_lo2 _ _ hm2_len hg0L_len hp2L_len)
      (qMulMod_lenLe 8 m_lo2 _ _ hm2_len hginvL_len hp2L_len)
    change Quat.map (mkR h 2) X commL.toQGlobal = _
    rw [h6, h4, h5, h2, h1, h3, hginv2_bits]
    have hg0eq : g0L.toQGlobal = g0 := genLOfNat_toQGlobal 0
    rw [hg0eq]
    simp [comm, p, o1, map_mul, map_pow, mul_assoc]
  have hc_ne : (Quat.map (mkR h 2) X comm).c ≠ 0 := by
    rw [← hcommL_eq]
    simp only [Quat.map_c, QuatL.toQGlobal]
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have hdeg2 : (h ^ 2).degree = 8 := by
      rw [Polynomial.degree_pow, Polynomial.degree_eq_natDegree hirr.ne_zero, hdeg]; rfl
    exact not_dvd_toPoly_of_any (h ^ 2) 8 hdeg2 commL.c hcommL_len.2.2.1 hcomm2_nz h0
  rcases isUnit_in_RMod_of_not_dvd h hirr 2 X hnotX with ⟨ux, hux⟩
  have hM0_nonsc : psiM h L w hwL 2 hL2 comm 0 1 ≠ 0 ∨ psiM h L w hwL 2 hL2 comm 1 0 ≠ 0 := by
    dsimp [psiM]
    exact Quat.toMatrix_offdiag_ne_zero_of_c_ne_zero (RMod_two_eq_zero h 2) (mkR h 2 w)
      (↑ux⁻¹ : RMod h 2) (w_sq_eq_zero_RMod h L w hwL hL2) (by rw [← hux]; exact ux.inv_mul) _ hc_ne
  exact lift_step h hirr L (by omega) w hwL hxp1_ord hx15 (le_refl 1) hL2 hSL1
    (psiM h L w hwL 2 hL2 comm) ⟨comm, hcomm_mem, rfl⟩ hM0_det hM0_red hM0_nonsc

lemma lift_m3_of_witness (h : P) (hirr : Irreducible h) (hdeg : h.natDegree = 4)
    (L : ℕ) (hL3 : 3 ≤ L) (w : P) (hwL : h ^ L ∣ w ^ 2 + w + 1)
    (hnotX : ¬ h ∣ X) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1) (hx15 : h ∣ X ^ 15 - 1)
    (m_lo1 m_lo3 : List Bool) (hh1 : h = X ^ 4 + toPoly m_lo1) (hh3 : h ^ 3 = X ^ 12 + toPoly m_lo3)
    (hm1_len : m_lo1.length ≤ 4) (hm3_len : m_lo3.length ≤ 12)
    (w_list : List ℕ) (o1Bits ginv3Bits : List Bool) (ox1 : ℕ)
    (hox1 : h ∣ (X + 1) ^ ox1 - 1) (hox1_pos : 1 ≤ ox1)
    (hginv3_bits : bitsToNat ginv3Bits = 8 * ox1 - 1)
    (hord1 : qIsOneL (qPowBits 4 m_lo1 (evalWordL 4 m_lo1 w_list) o1Bits) = true)
    (hcomm3_nz : (let p3 := qPowBits 12 m_lo3 (evalWordL 12 m_lo3 w_list) (false :: o1Bits)
                  let ginv := qPowBits 12 m_lo3 g0L ginv3Bits
                  qMulMod 12 m_lo3 (qMulMod 12 m_lo3 g0L p3) (qMulMod 12 m_lo3 ginv p3)).c.any id = true)
    (hSL2 : ∀ N : Matrix (Fin 2) (Fin 2) (RMod h 2), N.det = 1 → N ∈ GammaMat h L w hwL 2 (by omega)) :
    ∀ N : Matrix (Fin 2) (Fin 2) (RMod h 3), N.det = 1 → N ∈ GammaMat h L w hwL 3 hL3 := by
  have hh1' : h ^ 1 = X ^ 4 + toPoly m_lo1 := by rw [pow_one]; exact hh1
  set o1 := bitsToNat o1Bits
  set p := (evalWord w_list) ^ o1
  set p3 := (evalWord w_list) ^ (2 * o1)
  have hp3_eq : p3 = p ^ 2 := by rw [← pow_mul, mul_comm o1 2]
  have hp3_mem : p3 ∈ Lambda := Lambda.pow_mem (evalWord_mem w_list) (2 * o1)
  have hp_red1 : Quat.map (mkR h 1) X p = 1 := by
    have h1 := evalWordL_map_eq 4 m_lo1 (h ^ 1) (by omega) hh1' hm1_len w_list
    have h2 := qPowBits_map_eq 4 m_lo1 (h ^ 1) (by omega) hh1' hm1_len (evalWordL 4 m_lo1 w_list)
      (evalWordL_lenLe 4 m_lo1 (by omega) hm1_len w_list) o1Bits
    have hone : (qPowBits 4 m_lo1 (evalWordL 4 m_lo1 w_list) o1Bits).toQGlobal = 1 :=
      toQGlobal_eq_one_of_qIsOneL _ hord1
    dsimp only at h1 h2
    rw [hone, map_one] at h2
    change Quat.map (mkR h 1) X ((evalWord w_list) ^ o1) = 1
    rw [map_pow, ← h1, ← h2]
  have hp3_red2 : Quat.map (mkR h 2) X p3 = 1 := by
    rcases isUnit_in_RMod_of_not_dvd h hirr 2 X hnotX with ⟨ux, hux⟩
    apply Quat.toMatrix_injective (RMod_two_eq_zero h 2) (mkR h 2 w) (↑ux⁻¹ : RMod h 2)
      (w_sq_eq_zero_RMod h L w hwL (by omega)) (by rw [← hux]; exact ux.inv_mul)
    rw [map_one]
    change psiM h L w hwL 2 (by omega) p3 = 1
    rw [hp3_eq, map_pow, sq]
    set M := psiM h L w hwL 2 (by omega) p
    have hM_red1 : (redR h (Nat.le_succ 1)).mapMatrix M = 1 := by
      rw [red_psiM h L w hwL (Nat.le_succ 1) (by omega) p]
      simp [psiM, hp_red1]
    have hentry : ∀ i j : Fin 2, ∃ r : RMod h 2,
        M i j = (1 : Matrix (Fin 2) (Fin 2) (RMod h 2)) i j + mkR h 2 h * r := by
      intro i j
      rcases Ideal.Quotient.mk_surjective
        (M i j - (1 : Matrix (Fin 2) (Fin 2) (RMod h 2)) i j) with ⟨q, hq⟩
      have h0 : h ∣ q := by
        rw [← mkR_one_eq_zero_iff]
        have hij := congrFun (congrFun hM_red1 i) j
        change redR h (Nat.le_succ 1) (mkR h 2 q) = 0
        rw [hq, map_sub]
        change (redR h (Nat.le_succ 1)).mapMatrix M i j -
          redR h (Nat.le_succ 1) ((1 : Matrix (Fin 2) (Fin 2) (RMod h 2)) i j) = 0
        rw [hij]; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
      rcases h0 with ⟨r, hr⟩
      exact ⟨mkR h 2 r, by rw [← map_mul, ← hr, hq]; ring⟩
    choose R hR using hentry
    have hh2_0 : mkR h 2 h * mkR h 2 h = 0 := by
      rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have h2_2 := RMod_two_eq_zero h 2
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hR,
        Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    · linear_combination (mkR h 2 h * R 0 0) * h2_2 + (R 0 0 ^ 2 + R 0 1 * R 1 0) * hh2_0
    · linear_combination (mkR h 2 h * R 0 1) * h2_2 + (R 0 0 * R 0 1 + R 0 1 * R 1 1) * hh2_0
    · linear_combination (mkR h 2 h * R 1 0) * h2_2 + (R 1 0 * R 0 0 + R 1 1 * R 1 0) * hh2_0
    · linear_combination (mkR h 2 h * R 1 1) * h2_2 + (R 1 0 * R 0 1 + R 1 1 ^ 2) * hh2_0
  set comm := g0 * p3 * g0 ^ (8 * ox1 - 1) * p3
  have hcomm_mem : comm ∈ Lambda :=
    Lambda.mul_mem (Lambda.mul_mem (Lambda.mul_mem g0_mem hp3_mem) (Lambda.pow_mem g0_mem _)) hp3_mem
  have hxp1_4 : (mkR h 3 (X + 1)) ^ (4 * ox1) = 1 := by
    rw [← map_pow, ← map_one (mkR h 3), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have h1 : h ^ 4 ∣ ((X + 1 : P) ^ ox1 - 1) ^ 4 := pow_dvd_pow_of_dvd hox1 4
    have h2 : ((X + 1 : P) ^ ox1 - 1) ^ 4 = (X + 1 : P) ^ (4 * ox1) - 1 := by
      have := char2_sub_pow_two_pow P_two_eq_zero 2 ((X + 1 : P) ^ ox1) 1
      have h4 : (2 : ℕ) ^ 2 = 4 := rfl
      rw [h4, ← pow_mul, mul_comm ox1 4, one_pow] at this
      exact this
    rw [h2] at h1
    exact dvd_trans (pow_dvd_pow h (by omega)) h1
  have hM0_det : (psiM h L w hwL 3 hL3 comm).det = 1 := by
    rw [det_psiM]
    simp only [comm, Quat.norm_mul, Quat.norm_pow, norm_g0, map_mul, map_pow]
    have hg0_prod : mkR h 3 (X + 1) * (mkR h 3 (X + 1)) ^ (8 * ox1 - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega),
        show 8 * ox1 = 4 * ox1 * 2 by omega, pow_mul, hxp1_4, one_pow]
    have hp3_norm2 : (mkR h 3 (Quat.norm p3)) ^ 2 = 1 := by
      have hp3_norm_m2 : mkR h 2 (Quat.norm p3) = 1 := by
        rw [← Quat.norm_map, hp3_red2, Quat.norm_one]
      rw [← map_one (mkR h 2), Ideal.Quotient.eq, Ideal.mem_span_singleton] at hp3_norm_m2
      rw [← map_pow, ← map_one (mkR h 3), Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have h1 : (h ^ 2) ^ 2 ∣ (Quat.norm p3 - 1) ^ 2 := pow_dvd_pow_of_dvd hp3_norm_m2 2
      have h2 : (Quat.norm p3 - 1) ^ 2 = (Quat.norm p3) ^ 2 - 1 := by
        linear_combination -(Quat.norm p3 - 1) * P_two_eq_zero
      rw [h2, ← pow_mul] at h1
      exact dvd_trans (pow_dvd_pow h (by omega)) h1
    calc mkR h 3 (X + 1) * mkR h 3 (Quat.norm p3) * (mkR h 3 (X + 1)) ^ (8 * ox1 - 1) *
          mkR h 3 (Quat.norm p3)
        = (mkR h 3 (X + 1) * (mkR h 3 (X + 1)) ^ (8 * ox1 - 1)) * (mkR h 3 (Quat.norm p3)) ^ 2 := by
            ring
      _ = 1 := by rw [hg0_prod, hp3_norm2, one_mul]
  have hM0_red : (redR h (Nat.le_succ 2)).mapMatrix (psiM h L w hwL 3 hL3 comm) = 1 := by
    rw [red_psiM h L w hwL (Nat.le_succ 2) hL3 comm]
    have hg0_8 : (Quat.map (mkR h 2) X g0) ^ (8 * ox1) = 1 := by
      rw [show 8 * ox1 = 2 * (4 * ox1) by omega, pow_mul, ← map_pow, g0_sq]
      have hxp1_2 : (mkR h 2 (X + 1)) ^ (4 * ox1) = 1 := by
        have := congrArg (redR h (Nat.le_succ 2)) hxp1_4
        simpa using this
      change (⟨mkR h 2 (X + 1), 0, 0, 0⟩ : Quat (mkR h 2 X)) ^ (4 * ox1) = 1
      rw [Quat.scalar_pow, hxp1_2]; apply Quat.ext <;> simp
    have hcomm_q : Quat.map (mkR h 2) X comm = 1 := by
      simp only [comm, map_mul, map_pow, hp3_red2, mul_one]
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hg0_8]
    rw [psiM, RingHom.comp_apply, hcomm_q, map_one]
  set p3L := qPowBits 12 m_lo3 (evalWordL 12 m_lo3 w_list) (false :: o1Bits)
  set ginvL := qPowBits 12 m_lo3 g0L ginv3Bits
  set commL := qMulMod 12 m_lo3 (qMulMod 12 m_lo3 g0L p3L) (qMulMod 12 m_lo3 ginvL p3L)
  have hp3L_len : p3L.lenLe 12 :=
    qPowBits_lenLe 12 m_lo3 (by omega) hm3_len _ (evalWordL_lenLe 12 m_lo3 (by omega) hm3_len w_list) _
  have hginvL_len : ginvL.lenLe 12 :=
    qPowBits_lenLe 12 m_lo3 (by omega) hm3_len g0L (genLOfNat_lenLe 0 12 (by omega)) ginv3Bits
  have hg0L_len : g0L.lenLe 12 := genLOfNat_lenLe 0 12 (by omega)
  have hcommL_len : commL.lenLe 12 :=
    qMulMod_lenLe 12 m_lo3 _ _ hm3_len (qMulMod_lenLe 12 m_lo3 _ _ hm3_len hg0L_len hp3L_len)
      (qMulMod_lenLe 12 m_lo3 _ _ hm3_len hginvL_len hp3L_len)
  have hcommL_eq : Quat.map (mkR h 3) X commL.toQGlobal = Quat.map (mkR h 3) X comm := by
    have h1 := evalWordL_map_eq 12 m_lo3 (h ^ 3) (by omega) hh3 hm3_len w_list
    have h2 := qPowBits_map_eq 12 m_lo3 (h ^ 3) (by omega) hh3 hm3_len _
      (evalWordL_lenLe 12 m_lo3 (by omega) hm3_len w_list) (false :: o1Bits)
    have h3 := qPowBits_map_eq 12 m_lo3 (h ^ 3) (by omega) hh3 hm3_len g0L hg0L_len ginv3Bits
    have h4 := qMulMod_map_eq 12 m_lo3 (h ^ 3) hh3 hm3_len g0L p3L hg0L_len hp3L_len
    have h5 := qMulMod_map_eq 12 m_lo3 (h ^ 3) hh3 hm3_len ginvL p3L hginvL_len hp3L_len
    have h6 := qMulMod_map_eq 12 m_lo3 (h ^ 3) hh3 hm3_len _ _
      (qMulMod_lenLe 12 m_lo3 _ _ hm3_len hg0L_len hp3L_len)
      (qMulMod_lenLe 12 m_lo3 _ _ hm3_len hginvL_len hp3L_len)
    change Quat.map (mkR h 3) X commL.toQGlobal = _
    rw [h6, h4, h5, h2, h1, h3, hginv3_bits]
    have hg0eq : g0L.toQGlobal = g0 := genLOfNat_toQGlobal 0
    have h2o1 : bitsToNat (false :: o1Bits) = 2 * o1 := by simp [bitsToNat, o1]
    rw [hg0eq, h2o1]
    simp [comm, p3, map_mul, map_pow, mul_assoc]
  have hc_ne : (Quat.map (mkR h 3) X comm).c ≠ 0 := by
    rw [← hcommL_eq]
    simp only [Quat.map_c, QuatL.toQGlobal]
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have hdeg3 : (h ^ 3).degree = 12 := by
      rw [Polynomial.degree_pow, Polynomial.degree_eq_natDegree hirr.ne_zero, hdeg]; rfl
    exact not_dvd_toPoly_of_any (h ^ 3) 12 hdeg3 commL.c hcommL_len.2.2.1 hcomm3_nz h0
  rcases isUnit_in_RMod_of_not_dvd h hirr 3 X hnotX with ⟨ux, hux⟩
  have hM0_nonsc : psiM h L w hwL 3 hL3 comm 0 1 ≠ 0 ∨ psiM h L w hwL 3 hL3 comm 1 0 ≠ 0 := by
    dsimp [psiM]
    exact Quat.toMatrix_offdiag_ne_zero_of_c_ne_zero (RMod_two_eq_zero h 3) (mkR h 3 w)
      (↑ux⁻¹ : RMod h 3) (w_sq_eq_zero_RMod h L w hwL hL3) (by rw [← hux]; exact ux.inv_mul) _ hc_ne
  exact lift_step h hirr L (by omega) w hwL hxp1_ord hx15 (by omega) hL3 hSL2
    (psiM h L w hwL 3 hL3 comm) ⟨comm, hcomm_mem, rfl⟩ hM0_det hM0_red hM0_nonsc

lemma solve_quartic (h : P) (hirr : Irreducible h) (hdeg : h.natDegree = 4)
    (w0L m_lo1 m_lo2 m_lo3 : List Bool)
    (hh1 : h = X ^ 4 + toPoly m_lo1) (hh2 : h ^ 2 = X ^ 8 + toPoly m_lo2)
    (hh3 : h ^ 3 = X ^ 12 + toPoly m_lo3)
    (hm1_len : m_lo1.length ≤ 4) (hm2_len : m_lo2.length ≤ 8) (hm3_len : m_lo3.length ≤ 12)
    (hw0_len : w0L.length ≤ 4)
    (hw0_sq : h ∣ (toPoly w0L) ^ 2 + toPoly w0L + 1)
    (hnotX : ¬ h ∣ X) (hxp1_ord : h ∣ (X + 1) ^ 15 - 1) (hx15 : h ∣ X ^ 15 - 1)
    (wE1 wEx wEx2 wEx3 wW : List ℕ)
    (hE1 : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wE1) =
      ([true, false, false, false], [true, false, false, false],
       [false, false, false, false], [true, false, false, false]))
    (hEx : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wEx) =
      ([true, false, false, false], [false, true, false, false],
       [false, false, false, false], [true, false, false, false]))
    (hEx2 : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wEx2) =
      ([true, false, false, false], [false, false, true, false],
       [false, false, false, false], [true, false, false, false]))
    (hEx3 : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wEx3) =
      ([true, false, false, false], [false, false, false, true],
       [false, false, false, false], [true, false, false, false]))
    (hW : psiL 4 m_lo1 w0L (evalWordL 4 m_lo1 wW) =
      ([false, false, false, false], [true, false, false, false],
       [true, false, false, false], [false, false, false, false]))
    (w_list : List ℕ) (o1Bits ginv2Bits ginv3Bits : List Bool) (ox1 : ℕ)
    (hox1 : h ∣ (X + 1) ^ ox1 - 1) (hox1_pos : 1 ≤ ox1)
    (hginv2_bits : bitsToNat ginv2Bits = 4 * ox1 - 1)
    (hginv3_bits : bitsToNat ginv3Bits = 8 * ox1 - 1)
    (hord1 : qIsOneL (qPowBits 4 m_lo1 (evalWordL 4 m_lo1 w_list) o1Bits) = true)
    (hcomm2_nz : (let p2 := qPowBits 8 m_lo2 (evalWordL 8 m_lo2 w_list) o1Bits
                  let ginv := qPowBits 8 m_lo2 g0L ginv2Bits
                  qMulMod 8 m_lo2 (qMulMod 8 m_lo2 g0L p2) (qMulMod 8 m_lo2 ginv p2)).c.any id = true)
    (hcomm3_nz : (let p3 := qPowBits 12 m_lo3 (evalWordL 12 m_lo3 w_list) (false :: o1Bits)
                  let ginv := qPowBits 12 m_lo3 g0L ginv3Bits
                  qMulMod 12 m_lo3 (qMulMod 12 m_lo3 g0L p3) (qMulMod 12 m_lo3 ginv p3)).c.any id = true)
    (r L : ℕ) (a b c d : P) (hQ : h ^ L ∣ Q a b c d - (X + 1) ^ r) :
    ∃ (A B C D : P) (r' : ℕ), Q A B C D = (X + 1) ^ r' ∧
      X ∣ A - 1 ∧ X ∣ B ∧
      h ^ L ∣ A - a ∧ h ^ L ∣ B - b ∧ h ^ L ∣ C - c ∧ h ^ L ∣ D - d := by
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨1, 0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Q]
  have hL1 : 1 ≤ L := by omega
  set w := newtonOmega (toPoly w0L) L
  have hwL : h ^ L ∣ w ^ 2 + w + 1 :=
    dvd_trans (pow_dvd_pow h (nat_le_two_pow L)) (newtonOmega_dvd h (toPoly w0L) hw0_sq L)
  have hw_mod : h ∣ w - toPoly w0L := newtonOmega_mod_h h (toPoly w0L) hw0_sq L
  have hSL : ∀ m, 1 ≤ m → (hm : m ≤ L) →
      ∀ M : Matrix (Fin 2) (Fin 2) (RMod h m), M.det = 1 → M ∈ GammaMat h L w hwL m hm := by
    intro m
    induction m with
    | zero => intro hm1; omega
    | succ m ih =>
      intro _ hmL
      match m with
      | 0 =>
        exact sl2_base_of_words h hirr hdeg L hL1 w0L m_lo1 w hh1 hm1_len hw0_len hwL hw_mod
          wE1 wEx wEx2 wEx3 wW hE1 hEx hEx2 hEx3 hW
      | 1 =>
        exact lift_m2_of_witness h hirr hdeg L hmL w hwL hnotX hxp1_ord hx15 m_lo1 m_lo2 hh1 hh2
          hm1_len hm2_len w_list o1Bits ginv2Bits ox1 hox1 hox1_pos hginv2_bits hord1 hcomm2_nz
          (ih (by omega) (by omega))
      | 2 =>
        exact lift_m3_of_witness h hirr hdeg L hmL w hwL hnotX hxp1_ord hx15 m_lo1 m_lo3 hh1 hh3
          hm1_len hm3_len w_list o1Bits ginv3Bits ox1 hox1 hox1_pos hginv3_bits hord1 hcomm3_nz
          (ih (by omega) (by omega))
      | k + 3 =>
        exact lift_ge_three h hirr L hL1 w hwL hxp1_ord hx15 (by omega) hmL (ih (by omega) (by omega))
  set q0 : QGlobal := ⟨a, b, c, d⟩
  set M := psiM h L w hwL L (le_refl L) q0
  set G0 := psiM h L w hwL L (le_refl L) (g0 ^ r)
  have hG0 : G0 ∈ GammaMat h L w hwL L (le_refl L) := ⟨g0 ^ r, Lambda.pow_mem g0_mem r, rfl⟩
  rcases GammaMat_has_inv h L w hwL hxp1_ord L (le_refl L) hG0 with ⟨G0inv, _, hG0_1, hG0_2⟩
  have hdet_eq : M.det = G0.det := by
    rw [det_psiM, det_psiM, QGlobal_norm_eq_Q, Quat.norm_pow, norm_g0,
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hQ
  have hMG_det : (M * G0inv).det = 1 := by
    rw [Matrix.det_mul, hdet_eq, ← Matrix.det_mul, hG0_1, Matrix.det_one]
  have hMG_mem : M * G0inv ∈ GammaMat h L w hwL L (le_refl L) :=
    hSL L hL1 (le_refl L) (M * G0inv) hMG_det
  have hM_mem : M ∈ GammaMat h L w hwL L (le_refl L) := by
    have : M = (M * G0inv) * G0 := by rw [mul_assoc, hG0_2, mul_one]
    rw [this]
    exact (GammaMat _ _ _ _ _ _).mul_mem hMG_mem hG0
  rcases hM_mem with ⟨q, hq_lam, hq_mat⟩
  rcases isUnit_in_RMod_of_not_dvd h hirr L X hnotX with ⟨ux, hux⟩
  have hq_map : Quat.map (mkR h L) X q = Quat.map (mkR h L) X q0 :=
    Quat.toMatrix_injective (RMod_two_eq_zero h L) (mkR h L w) (↑ux⁻¹ : RMod h L)
      (w_sq_eq_zero_RMod h L w hwL (le_refl L)) (by rw [← hux]; exact ux.inv_mul) hq_mat
  rcases lambda_props hq_lam with ⟨⟨r', hr'⟩, hXa, hXb⟩
  refine ⟨q.a, q.b, q.c, q.d, r', hr', hXa, hXb, ?_, ?_, ?_, ?_⟩
  · have := congrArg Quat.a hq_map
    simpa [q0, Ideal.Quotient.eq, Ideal.mem_span_singleton] using this
  · have := congrArg Quat.b hq_map
    simpa [q0, Ideal.Quotient.eq, Ideal.mem_span_singleton] using this
  · have := congrArg Quat.c hq_map
    simpa [q0, Ideal.Quotient.eq, Ideal.mem_span_singleton] using this
  · have := congrArg Quat.d hq_map
    simpa [q0, Ideal.Quotient.eq, Ideal.mem_span_singleton] using this

end BaseWitnesses

/-! ### Section 10: Concrete verification for `h1`, `h2`, `h3` -/

section ThreeQuartics

lemma xp1_pow15_sub_one :
    (X + 1 : P) ^ 15 - 1 = X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 +
      X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X := by
  have h2z := P_two_eq_zero
  have h16 : (X + 1 : P) ^ 16 = X ^ 16 + 1 := by
    rw [show (16 : ℕ) = 2 ^ 4 by rfl, char2_add_pow_two_pow h2z 4, one_pow]
  have hmul : (X + 1 : P) * ((X + 1) ^ 15 - 1) =
      (X + 1) * (X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 +
      X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) := by
    calc (X + 1 : P) * ((X + 1) ^ 15 - 1) = (X + 1) ^ 16 - (X + 1) := by ring
      _ = X ^ 16 + 1 - (X + 1) := by rw [h16]
      _ = (X + 1) * (X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 +
            X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) := by
            linear_combination -(X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 +
              X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * h2z
  have hne : (X + 1 : P) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
  exact mul_left_cancel₀ hne hmul

lemma h1_dvd_helper :
    h1 ∣ (toPoly [false, true, true]) ^ 2 + toPoly [false, true, true] + 1 ∧
    h1 ∣ (X + 1) ^ 15 - 1 ∧
    h1 ∣ X ^ 15 - 1 := by
  have h2z := P_two_eq_zero
  refine ⟨⟨1, ?_⟩, ⟨X ^ 11 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 3 + X, ?_⟩,
          ⟨X ^ 11 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1, ?_⟩⟩
  · simp [h1, toPoly]; linear_combination (X ^ 3 + X ^ 2) * h2z
  · rw [xp1_pow15_sub_one]; simp only [h1]
    linear_combination (-X ^ 11 - X ^ 10 - X ^ 7) * h2z
  · simp only [h1]
    linear_combination (-X ^ 12 - X ^ 11 - X ^ 9 - X ^ 8 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 -
      X ^ 3 - X ^ 2 - X - 1) * h2z

lemma h2_dvd_helper :
    h2 ∣ (toPoly [false, true, false, true]) ^ 2 + toPoly [false, true, false, true] + 1 ∧
    h2 ∣ (X + 1) ^ 5 - 1 ∧
    h2 ∣ (X + 1) ^ 15 - 1 ∧
    h2 ∣ X ^ 15 - 1 := by
  have h2z := P_two_eq_zero
  have h5 : h2 ∣ (X + 1) ^ 5 - 1 := by
    refine ⟨X, ?_⟩
    simp only [h2]
    linear_combination (2 * X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 2 * X) * h2z
  refine ⟨⟨X ^ 2 + X + 1, ?_⟩, h5, ?_,
          ⟨X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + 1, ?_⟩⟩
  · simp [h2, toPoly]
    linear_combination (-X ^ 5) * h2z
  · have h15 : (X + 1 : P) ^ 15 - 1 = ((X + 1) ^ 5 - 1) * ((X + 1) ^ 10 + (X + 1) ^ 5 + 1) := by ring
    rw [h15]; exact dvd_mul_of_dvd_left h5 _
  · simp only [h2]
    linear_combination (-X ^ 14 - X ^ 13 - X ^ 12 - X ^ 11 - X ^ 10 - X ^ 9 - X ^ 8 - X ^ 7 -
      X ^ 6 - X ^ 4 - X ^ 3 - 1) * h2z

lemma h3_dvd_helper :
    h3 ∣ (toPoly [false, false, true, true]) ^ 2 + toPoly [false, false, true, true] + 1 ∧
    h3 ∣ (X + 1) ^ 15 - 1 ∧
    h3 ∣ X ^ 15 - 1 := by
  have h2z := P_two_eq_zero
  refine ⟨⟨X ^ 2 + X + 1, ?_⟩,
          ⟨X ^ 11 + X ^ 6 + X, ?_⟩,
          ⟨X ^ 11 + X ^ 10 + X ^ 6 + X ^ 5 + X + 1, ?_⟩⟩
  · simp [h3, toPoly]
    linear_combination (-X ^ 4 - X ^ 3 - X ^ 2 - X) * h2z
  · rw [xp1_pow15_sub_one]; simp only [h3]; ring
  · simp only [h3]
    linear_combination (-X ^ 14 - X ^ 13 - X ^ 12 - X ^ 11 - X ^ 10 - X ^ 9 - X ^ 8 - X ^ 7 -
      X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 - X ^ 2 - X - 1) * h2z

lemma not_dvd_X_of_irred_deg4 (h : P) (hirr : Irreducible h) (hdeg : h.natDegree = 4) : ¬ h ∣ X := by
  rintro ⟨q, hq⟩
  have hqne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact Polynomial.X_ne_zero hq
  have := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hirr.ne_zero hqne, hdeg] at this
  omega

lemma h1_forms :
    h1 = X ^ 4 + toPoly [true, true, false, false] ∧
    h1 ^ 2 = X ^ 8 + toPoly [true, false, true, false, false, false, false, false] ∧
    h1 ^ 3 = X ^ 12 + toPoly [true, true, true, true, true, false, true, false, true, true, false, false] := by
  have h2z := P_two_eq_zero
  refine ⟨?_, ?_, ?_⟩ <;> simp [h1, toPoly]
  · ring
  · linear_combination (X ^ 5 + X ^ 4 + X) * h2z
  · linear_combination (X ^ 9 + X ^ 8 + X ^ 6 + 3 * X ^ 5 + X ^ 4 + X ^ 2 + X) * h2z

lemma h2_forms :
    h2 = X ^ 4 + toPoly [true, false, false, true] ∧
    h2 ^ 2 = X ^ 8 + toPoly [true, false, false, false, false, false, true, false] ∧
    h2 ^ 3 = X ^ 12 + toPoly [true, false, false, true, true, false, true, false, true, true, true, true] := by
  have h2z := P_two_eq_zero
  refine ⟨?_, ?_, ?_⟩ <;> simp [h2, toPoly]
  · ring
  · linear_combination (X ^ 7 + X ^ 4 + X ^ 3) * h2z
  · linear_combination (X ^ 11 + X ^ 10 + X ^ 8 + 3 * X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3) * h2z

lemma h3_forms :
    h3 = X ^ 4 + toPoly [true, true, true, true] ∧
    h3 ^ 2 = X ^ 8 + toPoly [true, false, true, false, true, false, true, false] ∧
    h3 ^ 3 = X ^ 12 + toPoly [true, true, false, false, true, false, true, false, true, false, false, true] := by
  have h2z := P_two_eq_zero
  refine ⟨?_, ?_, ?_⟩ <;> simp [h3, toPoly]
  · ring
  · linear_combination (X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X) * h2z
  · linear_combination (X ^ 11 + 3 * X ^ 10 + 5 * X ^ 9 + 7 * X ^ 8 + 9 * X ^ 7 + 9 * X ^ 6 +
      9 * X ^ 5 + 7 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + X) * h2z

end ThreeQuartics

end OMA.P_mo_296160

open OMA.P_mo_296160 in
theorem OMA.solution : type_of% @OMA.S_mo_296160.main := by
  intro h hirr hdeg r l a b c d hQ
  have hnotX := not_dvd_X_of_irred_deg4 h hirr hdeg
  rcases irred_quartic_cases h hirr hdeg with rfl | rfl | rfl
  · rcases h1_forms with ⟨hf1, hf2, hf3⟩
    rcases h1_dvd_helper with ⟨hw0, hxp1, hx15⟩
    exact solve_quartic h1 hirr hdeg
      [false, true, true]
      [true, true, false, false]
      [true, false, true, false, false, false, false, false]
      [true, true, true, true, true, false, true, false, true, true, false, false]
      hf1 hf2 hf3 (by decide) (by decide) (by decide) (by decide)
      hw0 hnotX hxp1 hx15
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1]
      [0, 0, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1]
      [0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 2, 0, 1, 2, 0]
      [0, 0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0]
      [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1]
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      [0, 1, 2]
      [true, false, true]
      [true, true, false, true, true, true]
      [true, true, true, false, true, true, true]
      15 hxp1 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      r l a b c d hQ
  · rcases h2_forms with ⟨hf1, hf2, hf3⟩
    rcases h2_dvd_helper with ⟨hw0, hox1, hxp1, hx15⟩
    exact solve_quartic h2 hirr hdeg
      [false, true, false, true]
      [true, false, false, true]
      [true, false, false, false, false, false, true, false]
      [true, false, false, true, true, false, true, false, true, true, true, true]
      hf1 hf2 hf3 (by decide) (by decide) (by decide) (by decide)
      hw0 hnotX hxp1 hx15
      [0, 0, 0, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]
      [0, 0, 2, 0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 1, 2]
      [2, 1, 0, 1, 2]
      [0, 0, 0, 1, 2, 0, 2, 0, 2, 1, 2, 0, 1, 0, 1]
      [0, 0, 0, 0, 1, 2, 0, 2, 0, 2, 1, 0, 2, 1, 2]
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      [0, 1, 0, 1, 2]
      [true, true, true, true]
      [true, true, false, false, true]
      [true, true, true, false, false, true]
      5 hox1 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      r l a b c d hQ
  · rcases h3_forms with ⟨hf1, hf2, hf3⟩
    rcases h3_dvd_helper with ⟨hw0, hxp1, hx15⟩
    exact solve_quartic h3 hirr hdeg
      [false, false, true, true]
      [true, true, true, true]
      [true, false, true, false, true, false, true, false]
      [true, true, false, false, true, false, true, false, true, false, false, true]
      hf1 hf2 hf3 (by decide) (by decide) (by decide) (by decide)
      hw0 hnotX hxp1 hx15
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2, 1]
      [0, 0, 0, 2, 1, 0, 2, 0, 2, 1, 2, 1, 0, 1, 2]
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 0, 1]
      [0, 0, 0, 0, 1, 2, 0, 1, 2, 1, 2, 1, 0, 2, 1]
      [0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 2, 1, 0]
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      [0, 1, 0, 1, 0, 1, 2]
      [true, true, true, true]
      [true, true, false, true, true, true]
      [true, true, true, false, true, true, true]
      15 hxp1 (by decide) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      r l a b c d hQ
