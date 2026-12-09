import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! # Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2` -/

namespace OMA.W315R1H2R1H3R1H3R1H1R1H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))


private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h


private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 218)) s
    Masked 218 g pm ∧
    ((∃ p < 218, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 218) (g := g) le_rfl s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 218, AtBit j (pickMask g (tiles g (low 218)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 218 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 218)
    let bj := Nat.land s.2 (low 218)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 218 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 218 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 218 ≤ 218 := le_rfl
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 218)
      let bj := Nat.land s.2 (low 218)
      have hvr : Fact 218 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 218 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 218)) (Nat.land s.2 (low 218))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx218 : x < 218 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 218 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 218)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 218)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 218)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 218 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 218 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 218)) rStep s
    have hs1 : ValidM 218 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 218)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 218 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 218 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 218 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 218 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 218 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 218 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 218 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 218 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 218 c j (z.red, z.blue) := by
  have hN : 218 ≤ 218 := le_rfl
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · -- RIGHT_LEAF
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 218 c → Valid 218 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 218)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  have hvm : ValidM 218 c 0 0 (Nat.land s.1 (tiles 0 (low 218)), Nat.land s.2 (tiles 0 (low 218))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 218)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 218 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 218)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 218))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩



def initR : Nat := 0x201080000000000000000000000000
def initB : Nat := 0x20000000000000000000000001fe000080000000000000000000000

def palCh0 : Nat := 0xabb5b32a2f27af7aa4235e6bb037356a302c2baaac36a879a53165a9a69d2e56869f32443334a27c486176a06999829e60943b3a783c663f383d52a3885c98427f545fa1648a8c395a9c5597505784403e96588f4349904d4c809a877b927d855d8b818e41469b5145954789538d4a93914f4e4b
def palNc0 : Nat := 0x2bafa72aa4b0305e2c657a6b6a2ea9abac79a5a69d35a837aa3633566132343144a03b9fa2a366863a99489e9464767c7f789860a13c5238823f575f979c405c54693d395d8a7d495580903e4243878f5a8881459b508c41964d4c8492858b7b95468e9a4a588d5193474e91894b4f53

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro r h108 h117 hgap_108_117 h91 h103 noRed noBlue
  by_contra hnoTail
  let c : Nat → Bool := fun i => if h : i < 217 then r ⟨i, h⟩ else false
  have hc_lt : ∀ (i : Nat) (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    simp only [c, dif_pos hi]
    congr 1
    ext
    exact (Nat.mod_eq_of_lt hi).symm
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hlt, hall⟩
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      have h217 : a + 2 * d < 217 := by
        by_contra hge
        have heq : a + 2 * d = 217 := by omega
        have hct : c 217 = true := by
          have := hall ⟨2, by omega⟩ (by dsimp; omega)
          simpa [heq] using this
        simp [c] at hct
      apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
      intro t
      have hi : a + t.val * d < 217 := by
        have := t.isLt
        nlinarith
      rw [← hc_lt _ hi]
      exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      by_cases h217 : a + 14 * d < 217
      · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
        intro t
        have hi : a + t.val * d < 217 := by
          have := t.isLt
          nlinarith
        rw [← hc_lt _ hi]
        exact hall t (by omega)
      · have heq : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hnoTail
        refine ⟨⟨d, hd16⟩, hd, ?_⟩
        intro t
        have hpos : 0 < (14 - t.val) * d := Nat.mul_pos (by have := t.isLt; omega) hd
        have hi : 217 - (14 - t.val) * d < 217 := by omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          have := t.isLt
          have hmul : (14 - t.val) * d + t.val * d = 14 * d := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [← hc_lt _ hi, hidx]
        exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
  apply hclosed c hn
  constructor
  · intro x hx hbit
    have bits : ∀ i : Fin 218, initR.testBit i.val = true →
        i.val = 108 ∨ i.val = 117 ∨ i.val = 103 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl | rfl
    · simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
    · rw [hc_lt 117 (by decide)]; exact h117
    · rw [hc_lt 103 (by decide)]; exact h103
  · intro x hx hbit
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 91 ∨ i.val = 217 ∨ (108 < i.val ∧ i.val < 117) := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl | ⟨hlo, hhi⟩
    · rw [hc_lt 91 (by decide)]; exact h91
    · simp [c]
    · dsimp only at hlo hhi
      simp only [c, dif_pos (by omega : x < 217)]
      exact hgap_108_117 ⟨x, by omega⟩ hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 104 (s 118 (s 95 (k 7 9 23 0x44ced40a9cc6317a66b1e88f17d431ab023a44b9c0b698b8711c53a6042b3475c090b8ad06edc08a13f0c402a67d18d724bab8a45dd86c14d071c681ab2ac6b4a2cb842d5a34a3141954a71bce995129031339b4cf65aee22e01fb5ac82d1f5c40e310c7696218b641697d1e4bf30416c1bf46d5c0cf96ac0e8e9a5d524bc1194947c025ab5a00452901a3b189cd178c1698b2808f855ae443aa001a834b5a070c011d1977b6698a4841d4d38694637284592882e480d67449b46a5a2e9070435013a52fd24540139a129ceecea18cda838262f8a855455c47cff680e1e40e20f3bb35924795e2168dabca052b2bc413172208d47b4eb2d525aba038219254c322354071279b93021c8df04a322613405d02024a294665d6539e0af6571ad7cf7ca030896c10756986b8a518a62ae908756382f53260218935e938cc6dd7855026560189f2f4020163b688ab28c34011d8014763eb24c7046d194959d66ad1075188a62016034256e584d850dbe038448a4502d928a42dc6c4e35c9c033280a4b8b05b04f00c73b563b446a321b443e3b08f5b3010d2a0a1f18809d4fc0cad30eeb1dafc366508e4972a5af37592e242ea10e4071a06408aa884f9d80189a980852e6bb2ea1514d29688be062b51504aa650044ab772e7344271d76aa95828182997da4b4450539a62739a2e20a40d0a46ac72bc42923ad0d463e1993 (by decide +kernel)) (s 125 (k 7 9 20 0x1e9613c8a1138823584c50498efa463d25bb0f2e195d47169b8c4d20262c91a17add0b0a918e0718010ab851397dba82715bac89ae50f210520386089b4c0097465fadd452b22c02e5c7619692494805d5984ae1ea5e182a9afadcb04c859a9b63d101674ac5573b6a96895b2b17c4ce146e295b1869714a3548c98350b18955aed623092aa164312b2e789609561cb0e6d765dd2ff41414b04c422064c3102d2ff530c0384c4bcc887d3972a6cae201608aa177901443e980534b026a95aae5338f60d443e94724d14bdaacf2d08d2014a74658c4e504476216e11813922a46a8b94bd08c46e55052d469cd6278785dcd9e2678f7a071095804d2c1b90e40bd53b218ac2649694125643926936b8e4424120286348f8eb67685249980228f26a4b3659d4c48420698b321a5c9e41028c5f94581caad58a37fbe1f090815a5b93cd161f06924c476556925725f921c1a39251011b0edb542c52f6bda7f96e3932ad7105855eb89c627ab6c50b4826e0739317b090b5932aba4b0d0e1d27241316b72acc8266b1a998e529c90c5fd6eb0cfc231a05515a398a81854f66124512298070cb723960592a831c1a82815993 (by decide +kernel)) (s 140 (k 7 8 23 0x1342929d0f4010529f0e147d173e2929cd2857224914ac75cdac05366914de17e32d00086c978b25d504142a14c182ce5689d4140c15e0a5ed76cd949904c5299a6d1b029d57b4e06d52f34a467cc26ca706d741d5f5c9ea43d4b6bc93207cf48058706a93b51598557a2d70a3083469850449e0710410410e2b0805e3921cb1552206c5390d2e5975ad09c02b628721a8a2664b4a078ac98e405f5870d4fb9072a6493a5aa09843e98a4390d4ed5a8af49eb7b843eb184ac31089262af0f19f56371843f1e900b0e20d7a001aee20dee6300f8a7a10c3980c604e052d5bfebd81484a70cf5c0a4572c3a7281b5dd3 (by decide +kernel)) (k 7 9 27 0x2ca842f498227349a31863ba396a5a8f8c4e1a34c4c1a2e927002d630f8051c0a601a2262c854e411b1cb48f98c62197f5ea9c0a9276493e9c01209af3a0231a544359f45f80680e18f49238688da305cc27d48627c341b0d33e9008e7d72f54b00555d087d41e0520f9ea6286454c8da231758a8a4ca373853369e9493da6201f5e98e6b7f5086260bac0e282fc01d9c7fad21a6ad4b31ba43a51ac90c932e3583e8c9ca41d692ab0dbf4d5631da14c7d20d3ea06a354b69dbab1c19402a211c801aad70192840b524c140031f96394351ebd80a3afa620d7e932510480e9cbd24831dd6db5c516a704f2c20103485c2ac2a61c92ef494c8f54e8f8b5b5e21c02fa1be4310470c004e39598272f59392a62512902b5b813ed62100452aa0731854bae07c2ee65cacad7238e1c90b629678dab26e3259541159d02358a0899d70daa4d281a32d48074a34e05865220b4788043a701cf09c90344c33e720315a349c917598cc9fa812553874a2490f52da72481acd788044e297d39212041a2075b598f57a814e5b20b8078e7c425fadb6b8e0e42e15009c1774e2b4ca1188d5cb0534d7ad19606230c6f3e1aa24d884038d102b289689935d263981059a5a491eadd7d0b0d45864c4f4889ae1302a2905c0e16fb038a4760ad6e41f65b89c2d7a45e024013da3ad25d364b5ef95a694d2f209c29008c4f699d3 (by decide +kernel))))) (s 122 (s 121 (k 7 8 17 0x2969a80d2a83f500d0a5e2de2ead0540086636a44e90431225c69249896b6a12e8e692fc877630520512dab6b15b15d6f006464ed2672270d5aa8aa4ec845c30272a070e6308f0d2884aa9392601c294464d160a1365979a0985465d50050f6aa6f002715a8dd3812f98e9d89abdda5c9a8629002772639fa9d25f80205104e4b3dc3d06391bc08954be0122b4439a4c2a63f08804609c22e55898fa412deb (by decide +kernel)) (s 96 (k 7 8 22 0x2fbabc53bede2b2bab26693a9c997aaa4b4f4e8ac994451b5cf9415a2dd401be8a15829de9cad8021908bcddc2e0570a8ab275b54d26758964ccc680bbcd995db9191230f1a49e04d01e34944ea3202304462b12515a8d89830cc52cf450166af18196118523714b65ad514e0d5b80cc475613d679c2b104606fca655e7c651720841d7158178a375421a097c2ca32e253dd68dd3d2a4195da0af3530ab18c16a2b48e30044da9a65a63c0c4d09eaa9c4984fc15a014bc4af73a80fc2a1a3800648900d44cc28c2eb552a6d3445122a0b495426ea4149da87c1552e984ae16fc00e3223d7a3 (by decide +kernel)) (s 101 (k 7 9 23 0x5e48f0608de18ad163d5094930398d2801e0c709e67965ad3591c934b4e75a093621656e6af5318cc20a08cac14001187afc313155e283a45591026050d4d9475610108a9cce814b295b3d64f86e97237282f06b494365b2e4c2050eb86448ace6cf2e3451d3132e72a9c1a962f14780a09003280962b14e75b445ba7c2f28310b056e52083d801b0aac5051c5613401d309a4923fad26f9e50ce858c4f06594e61029a5a93a270ebb2424080229181435e1d1e989b8ed24cd2062d3bed07080c1c777c870e424269ea2c0e5560f2b1a39be7b034f430d54b78e4434efb6bca0e3d79b5c0d2d36439b5831645615ea42b088b2f77c6400d678c436214d2c9df11083a126e923c00d814b6cac16056a68e146189c562342f2e4905039646a402f313c0e594570c58f5a1394b0e221ac08511d9c534e1b102b130e277c848a01d8144386bcc2519e546012e002a93bc1ec020731c591162418570e8673580b09982d79d7118b5b2c20fb428837a173a4d338a7da15ad71c6a5543beee6a8f0b5c5c7265071bd7a3 (by decide +kernel)) (k 7 9 29 0x5e648c90b9acd3d010d32988506af421b8fc1a28323addfa7469e616e960d2a96318e30353d00b895924a04b32266097bc490c566d68eb3446e71590c270e9351580b6897aa0a02602c5182bd102d0031244180971668c724ce966fd03420ef8c5292e6ac541585825cd5e95d608b1455013a4c3a23244d120f034aa08e86cb9785e9c6ad2ac850112ea251405825c7365267841ccab622a469e4a3e69c857d3181a5dfa7789661c98ab591269e6a0f86344454dbc869534877ba54939d2354513983364c5308efa08a4dcbcd7c06fa4d498ca6d45442639524d644f4959e6935243280dc8717e1a113c85785322a2cd26379a42264aed5ac4ff1b041ec4db994485bc31853e1eae90680185194d2251303a28e2d1e2eae930905a5e4d181c156c4c498b1526249f9a40a220445ede28c43001f6f8d1626db6c230f37c18f6614f869cc66892a8204f54b8c28018ba50efdf1656ddf06029f0c8bb67b080189af0c4d0996d1a3abace401444e437620942d409c30fcadab4440a7c5c3d1bd7a36cb4180498ddb7ca2732a905a43a2d5968d3835e2dc63813cc69691a829825c8153560431e3999133d4e83077e2812d782ea36e91c1d68baea0841cf04a8703 (by decide +kernel))))) (s 134 (s 90 (s 136 (k 7 8 25 0x94298698e0b4426172d46369b977bba79a04b4a1a0d92a183cbf441113c4436552636875a05a4132238e144409380937af80200b655a055aec221f04c074dc029e4862815bab2143a90e492a2802188098624058005b4c050e06b141695ae5c615d40da0d411841d93185a3452029c06c02ee979b08531a2482da316e0c489e68d02e6943fae9fa7c517c7238824134d57501d3b53414910481c09df8a19303126604b (by decide +kernel)) (s 88 (k 7 7 13 0x9421882293afd089ad22081dd3a42884701789684a61c9da8f88af232141461e5117d4ed2f30fa10256b9ea3e00a2e1e2b1e0354d45433e6e090b440c27994c5cd179f5ed3 (by decide +kernel)) (k 7 9 25 0x4931d4da9a125921c76a24029026808158d1d3ab2480c2ca405c02092c8468981cc0c4bc7987405c4b48014121102408c48c73e40a3b1c9148525894251d5a28502b8080d874da6696ee04c4c1166c327c3b4b8923174a111268f9149c017d932e2374db6220a40ed274604b478b985fa880218d45aa212fe49242c28004636bae632754c301481865008cc9f0d39da4e8d4abcc82612852da67b443f24111a56a99208a4bae69814a21936da07c2bbd5cda20c4e028d64b423228da7c35273970424a180386d732093cc971a845d12a6e957c3a645994e576c26a531c1b30b852a5c2d4971600ada63ddb9da44045df875db864e67d49048452364893f28968eb8532e70e070362f12c2414c31e8c7260a68050142c058670319f0480a88c990451a0bdaac91468b8742fc8382d570dca614da231230a0d68fb29c92300425c0f89da66b29f84368536f8218493ba1ccd76d5ac584248c40dd30c5aa21165075a188a3e0142831684fb884012291711092c197028f935c2e15d6521725082ad318c2924f949f215524a0f347c01b2402d69d992b4c0e68c664f87c96a19068ef84c26f9c1e68bc0229a458b93507218485ad6b48a9c90a52e106a2861b16f22da20624e5688dc1a91f431f6d505b8c4d22ae9680371cac1c14cbc83db0c3a5158ed2da818933025a13 (by decide +kernel)))) (s 94 (k 7 8 18 0x4b65dabd49a42a1936a305360864fc500ce18139a362b9162a7e51011cb0da67f050548321a2b57568948843c1018110d2165a982c02aae232fa8b9a203f3548432f4193c71867c71166f50032a0b247cb5435c57f9aa71faa184716022cea32ea80996d34f2b77d30a38cb6d37561c89da74ea48cb6a72dd6a827161948c06bf019448a283a32795828918fe750d0c691e29a4420009b536170688f481180321a4d6e5a25d98a84a22a60eae1901a1570e00a35227554458c206a72c94b8b425da746cb6582219daa06a1025a1c0d703126c366f41ab5848189a8035003007030a939d3 (by decide +kernel)) (s 86 (k 7 9 20 0x39c4e8c8693cdae204b94d84409361f0c98644452d2024a0b1c142e1f3da60097a6ad454831813e1e0e1568a08361c010d2713539714ae0d4cbda77459d24a2e641062419eafa9126e5f6412b5000d2b8ee0dc8959732265a190ab1d83a2d25a350533e74325b205233547de41852d96f1fe9d864e2ba2a172aac920c20c9428622bd5a620daf71d70a49e6d0051feb03190587dcb9852c895a28d7a395a2c3da7de0181a32f83b30ad347762934aeb8c8d170d994861d7634c69485272e94d679160d1c6922748b51401c3518aa0e888878bb5cc2d0b1469380124034c9a168b05a4d2baf0715e8df3e16948a5a624df63902967b4983318565684cb2045a0518a9a048610e8902aa909f09051d8010f320b308820d6ad26e00a43e401695cd68d92b4d5011d3a6cb7eb4e9010ae1f208dccb9fd0542dc6cb2d17bd0eb8a44ade6851092041d6d013c3a68783cadcb (by decide +kernel)) (k 7 9 24 0x328130f598a121138ff0099adc50cc32dba70754700aa24f085884c76e500f40cb49e98a70804998c2d1fa648040c4983a22c08134e9e1cd7aba1030089571d6ac241698c0179be280c922270c427375b45d56bb890f96451949084a3a70d519e28a16057c94afa702c3241aae3028581940246e35251733e743d58a4221f4bc24e92442f188849412115624f556b56a8894a29c8a198c2d1ed31dbd46c2a1220c600928eb0e03509a2b568cc98e5090b4c8759d212d791324afa6ed46474ce81705f2c7192f0830302484c49d50106b3cb5788201204406562c2acc0013c523561404212bb8edd39ebb56e94e10280887816759885a045e50121a41e26c1c9668f74d4d4c290b01bf4953cebd008c06a0ae7d308d4e4a3a92abc7ab5d93863cadcb (by decide +kernel))))) (s 94 (s 120 (k 7 8 18 0xcd7015851c8aca65ca8a2e5832da8131dc49a249bbbe1069b182d82d2c48003227260082f01484bcacd1210e1a786223d8464e046b3407839ae468549ee5e66e689a2276483bfea865e03ba169659aab2c02f9d96a00e089be09039e8d0acb05c169e0db5058ddf664244212daa07c9523d0ad01e9f293561324c5a35b63fbe5c65a0e6f4c3e882ecf423af27a8d84c01871abc572755541f6c12c570f15dd3 (by decide +kernel)) (s 125 (k 7 8 23 0x6a769486ca6370f8846a749510e1cfa82a4ba819ec73e847b084e4c3065cb2c2ae49a7c8e5367b2428aea4b0936784604064551d8f4278e21455912f32ce609885b37ab8b0809d91f26b04eb0915b5247c9270cdf6c165d60e0ac50a82c9207243175793aed6df6e4a49f50fe090401322783b57e15110a9873620ae17e424de74f424a0a9fe11552d88404b1c233c9f1394038c3708bce23104d5d590d86f13d1f8236b77dbac5177363bef0736a94883904aa039243e01206af0f843c184d9a131448623accb72d1285d055171caca4193 (by decide +kernel)) (s 95 (k 7 8 17 0x528d1df11ef4b230046a6b640c8a316495e10f12bca277de2f906998d23887e51197f91c98910563a3a8d02821a9223ca3b234d51888ba8076a445c5a71003e690cb77e8d0a7c70564239adcb5db6c20d41c4582d2031aa6f74b710f022a4928e888628d372ec8d64e7c062b34b2ac12b4206f3a351a71e1cf1fc42e6cd0804b4bc173629340c1277ff86a04810d73b5a88196f302012d1c13968cd091b302d0e749a9068821272e40d117a9a53cc537a9a62129e72701b04e5a159703 (by decide +kernel)) (k 7 9 21 0x749882b21edc3b5208f89c5a1b3ea4864852981c2fcbcc39d0862020326800948959bc0640c26ef01935d97aaef9c188005f97060a819c4c5034b512a1df471211f005930ed4a175fa8349c22f15dff650464042c226244a938044439b72ddfbc288080bd54f34855a3aacfa49528170096fbe1b1b9e1099640880ca4b8d116a193a41a76312df678ad1a22ee9a2546b6dbc08e83185781ae916ebe0682a77dd8d77f9127372ceb2186d4e1822904bb4648e215d34687009cb28ea1fb45dcc8f4ea0639070c597832c93088f9a37499f04d2789270e7e8309c2ad1a448e5deb5d602bc0175a4e1cd31a17206b3c9e50b2a1f34b8af66805a952277fe16f9b2423e42487f2801483e3becb244c4876f129da8010c2eadcbe069f21f08ad8b5a08919862110b62ea03f039b15e10bc80e751b14883494922c08882b6588ed41945c0f8030b3268a42abbe7c9c08824210b4466f0aa2821e93a5422021a8987cc5c5d2183e5027c44c98e5e1212192a4580ee9c25dfe24e7ad4a4bf2d697c2c813fcc1364624880278089080c394261824b415245fb4b953141e881a84a192ce04492d1bbee8b61bc1688a4b1e1a4e5a2cb01ea45335a484c884b522485c0690d20a2a116445af1b9b34c4804ba5d1d9685c0deb (by decide +kernel))))) (s 138 (s 86 (k 7 9 21 0x1e9321204d83e7396afa007dc4611d072418da60b14648991e400e0f988fc91e6a407088c5644b0264cde9570bea186c3a7bf55a9046cd21122e13d66575c88abc8d2e8a91520f9ead9133d1c2de4ad0d9856dcf9b812fa7bca99360b8d5f4f444123e4567409f05c91928d1d0511093bfcd9a49db55e42282c9864c9b2204f88855dd7caefa0901b2cb7a94621c05dd8c1dfb0480d84c2abaccac77851340845fd725690af728c6404c599d48cadcbcce35ce242052b36391822dc68de2bbe564906e4e04b45da21391d715a366ac45086dd6c2b8741462496b1889dbe32439241c84acaed2a445b7b6d1ae808aeb320053d6e177aa30aa4055c888720f9d0ca6970800f658f0f799433c8a4a1958dc06d8e228cc308f940065b4de9dfa64e0c616b58b032ec16228b0b82561eb0123e51a1732f8a7a127120f992850938012c3a5229213256bcb86d12f4854ec0d0ed81c64c62b85dac832d5975a13 (by decide +kernel)) (k 7 9 25 0xc93e8e0304146ca0a77494312922da25a423c6523548d10b884b0083a59cb6d91f1cb288473a124c3302cc58c90ce8c7a1a48186508010528024559cd161d25f45a029c4a538d56055df7244309aef9d487d62c45aaa095e56734e841260e1077c15a288c9c297b4d95b885fe948d96ca71d8bc26c3504e1e9644c420704669ea52e03308a84c2df2c3449d90730948c31648ce691e740a2e6cf0d215d20363bfd38b4604825b8b269a540165ebb18caee9650ef0ca218255af062d814ddf6242c42a2d09c0ce687229e964e0f84de329de47a458158039b2ce28e691157a9833e6e286f953e07110f18580ea18eff3084f69b28d2d0d9195a37008bcc1a0d8abbe951ab8164dc0e41324f9c8c0e088898660f6af01c29b60449033294205d20dc06685852e6c91c27073d1a8803839b00108b432489875bbee1b268d60220072ca78c5fd73b60493bfdd360d924e2286b16096e5d27d224fb261dfb056444fa2e270c073360ad0a68503ecbd101d0f8a4a165cd9aaa40a6eff306963cd8622ad93cfada6b88a4e183a59113da7f991f960a5ddf7154977f9b3b1e9f78a423877c808a0bf0e5e8deb (by decide +kernel))) (s 142 (s 90 (s 136 (k 7 8 23 0xca42e8e22a328401d24818fb24089df63b5ce3b7e986a451a35d040a9808354828861d38d2b457802b81c2a5092171af3a8621089df6934984f9f9b4fab3fb92e358ec175c8a0b77ea80e213e8c6dcf1b3c4b4b8074a006c711093140ddf70a4259848431dd729c227db5456dcd4bf6d13e6a365beea6a095b7523161084edc2102ef63a0b5a496efd0561ba80fd2ef8874319bb423f81e2b65b812f05c62564efbe8499f3c4980750bc2251090392c77f824d9a4f68d4f0639341c71523 (by decide +kernel)) (k 7 9 24 0x1234c824aa37001f2485349f5513975c29a98873e1d2f66a989fc60041b64c73745dc0407e5798504226265230f696fd2552e9c6d3ae2baca4ae2d028845367b971a18b5ed3b7ea05bc39a57f9f0b4ea52072eb81912f1282f55487cb1c75d9a184d556954112c81a4421c935073b7cefb65ab5a452227714981a8efa09dfb0502a825a704835c8ecc83e526ff6912ad802b75262b907c12ba799ca664398f86a3bfed9f4e129ab90b96e3d1f98029f47cd79c2d617c5e452d1f10a478e1e16d35ce92e894dc0a31ec940c567969c0904b52819d3d53e28925b0871cb6dd1c60ab5ea9d00779d2124ba5a5174707b7b9003814c1c16340bb1b2c3254593e0e9f4d2074145ac2b2e4940ed27de0610395d96f926efb4272b5424dd780a820e28e1a9372f30d3be31e25e95cb6383a16490f80a7c5264c64df3096f1295a6254f1cf0563986e49da243e6a46a326634e8584c3e1889ac55da98a4be3f2fb35102d1f0c998d5bde987402ca26a022c3e6d56b75c932e7c952130c8e78240c9207cc13a1dcc425f4e493f68f6cf1e97c7e112eb40d6b749138105bcc774e524c9db8dce8fc62fa76782187a2a5c2c98c331be97e151d985a0261916b852124faeabac39caef04986917b8005a63d18f2c93c4899d2d125f329dd0cd81d6588898d6a3499a45aadedd5b6ee5d3abc2d0b039d2f51d78b9da414e52eb2d60b5c7237089c0c14e824cc48ecb (by decide +kernel))) (k 7 9 27 0x36c57365f286ab08fc3c138308b825274a430436ee1c72d2b05b6483adb542c2fd8594765d6c3d91a69936c91d599455766f158430f04d4b25f27880070c8b5ac2919502c521b029e34882b08071d410b6e1b4050c28959f3424825f20b36829874233838782e56b9eb47ce2bc6b94cc2aa1277cbdd48d490d42294a8d54a54418890dcf287b76a560614579e6a40e3548426a5a8d5afcaded42e3d1a9050ddff8940d563d73d03515322ef57081e520b5522c65e40032b2fc6bb0bbc5e4bb083885de809d2211cb90a463bae16c535028d860a893b5c868a64325175c852420d67b429bb8b158b376847985ae06d1cf98512f2a4e32580090efafbad5e2db1f293ccc0188a2b1e94c866f3e9f36790a0a5865ef33d1df780e4500490c1d6910765853871983cad52293865c186d33e22c0e9cfa190c15aa005080951259547c63a10014bb79659ed4c5040029e87c64b0cc9e91df5d759aa32e7b548e4c2626f389272e98d3a905625f7c4e6d377cefd91a96ea4012b58d31d0a2801d326624 (by decide +kernel))) (s 90 (k 7 9 26 0x2933447bbe8285b6eb40100b08fb266114380931d5c7cb05915e1df10d2647b8b05c8251bd02b0e0de93e00454b26b058d4a6a824512ddf1170bb47e1710f659339224df21cd9e5a622759b4d3c7a60c56c90ad52764b4c95913beacd978a224d7f238cd8dc8da51b48026844202c2202f194a7a692eb840b925c96e99a94bcc898724e16ebc00e2b6f14820a869120b0709ba71452562b668400180e01722493f01904e3b1adb439c140e21184efb51e077eab2efd164138ca764c93745a013830a345d2432c4d4949312dcb45bab6f3c82900b7193c23d6b3a107509b905c982b667491e218b509703982eadbea7826e2d79300e334c892f5d9c8c5d3f1961864ba9020199d1b89348715b7961d146efb159ae1425429260b596a8124e289c56cc48a394cd49751745ac4b4270378e1372b992c3709332d92783cda813862cb36ed3cdb74f940270b34350ac89b70e28fc5227d9931a921167b6181c81a8c0c086f14c12d07332564405377dd2dae0e05138e30bf0172e9640b5410643600da5d22b24ad0b29374038492cbe96b9a94048b45c8271c33048eb30b22e9d924c1650592c93beeb34406455d2c96b12d099272fba1148f0148c93c18fd6791574006173649e571c8dcc2965e24256237075c606082cb71c83574cb7afce4c132a31c8b37245964a6cee908e345c2fa203da6019c0d1004e16eb81b3c30a3055258f439fd1870e90c588678f96cb73512515851248021c72377db6544012390093921c59e9245c18c4b72ceb (by decide +kernel)) (k 7 7 19 0x10d1389289273d588b6057c5b332b260ba0170da44499582c26695951640bab05844d4342afa223be501599b0a7daf3444053acc933c0d444a009b964391eba42104c201d6aede4c0065a4b1b9ea0aaeb529553da8c395886605499750072764d17865eeb224d213 (by decide +kernel))))))))) (s 119 (s 106 (s 86 (k 7 9 23 0xe5665300511ad125689eaba2a50a58d7920dba1a664043e1249e929f243aa449304a3cd052c76bd67ceb215638c495f0e94869e84bd5b7354a87e5ce778acc23500ba61d5e43d75e1112a8e3599912588d2e18f2bd2c96a54f2c7900b2833810352e998358be480873d74cf81177ce1e15d45442322020a8192ea11e42838e630058ab4de1802c2deb52d925c21d04e2ea4a21ab4d402702e8486aab35b25d0375f0ae99212f7c9900be796235697ccaf965887ad2414ef2b0640386de68055cc8010d0743626a9cbf4fb10b2302a602b4d60706a401057c4fc90b6fd1692e4c41d084153b1f2430b52e990c7aeaae99884cd5f2d435cb04c4aa0083e5605c3ac877499a2023a802188a40e780bccb087bb03e9598407c10d6c007966bc435f2d0a4982afb2c7695270b0fccbe0d2f2186483c290ebf2c710a17269b118293a9080b218ed01d474bcb17584d6a2e07107823dd19302a749763776a020a9083eb78e45628c544e94c143574dd2901492d7203464872542e61d48c0395ce0979a443a1e570a438a8c008094d2085018775f2a1484040088bb03fa118649f070817731c782c47ee4394417fa011481c32c7215184042e4bcdaa1d86b49f7135695e621f909a6881480a16e012c29d6fbc95c86efb728801293eb92d0906cb1fbe0f0b7adcb (by decide +kernel)) (s 92 (k 7 8 18 0x152539e97894ccf17487305c550bdf2095389b0a198d60ccf08c6dae438d158d4c25998cad1215c985c5200208378510d736506a00acd28f99cd225b6aa0e625993a32238942d504942575803510db4c8a710eeb0ac01250ad4a451a451f89402ea69973c583af2b31bf40b5e6c90e258050423127adcb45120a5dae4ba0188d664b66a68fcca3dad4ea3181ee70110dc2e0a5cadaa18a2b1e65a8518c0d2868a7417b1613d70bbf586b5c197635e9c85470740555c2ef0c996d4d79b2494d8e415f2c12d34b0755484ac7264b40195ea68316b2a8c9f89499326e4d96625613f0068311b13 (by decide +kernel)) (s 90 (k 7 9 19 0xa5b637d8a3c396d3649486cc1f3a0aa7d39ee94181cf0aee68df9910a942d21b5c05572a9a30e25709e22a2f38352541fe9d97b78988ab2263a4143a800c21b1371b35e28514310626694110d9c4ae78966b911b9eeb60eec224d2a6e0223333afad2ae25f247cd13619d99c249f3c144934d1adf9dd084261b52fd192da10314a83dd61112d27463ae2d33347e0a188d33c1251f24bbda6c92421d6133342d72757584cc11be61ba7083c252f0b412bd1b13018946d8a6f01120649f88595610d60921847594daa4104685d98d4f93a663512d41251b4e909c51abb99b0f825a59ad6aa3d45c7599e2cc0afe039a5a57990e0d690168c96d6fd88c8b431402bb5309a95241078bb7ae191a84714c5c8eddf8d540d9a38db044b42baa093b02b8840a9d1a56c4d4b (by decide +kernel)) (s 94 (k 7 8 19 0x5bc1ab82d3a0bca9e7c0c4846b82a7cc10d79e81a8441ed7c2a05b273acad9823a0c4dd28541d21caa508a14ecbc29c0531f1d13f086e5c3bc222b142d249d9830b2ad72f1a612409dcf3e40362933a6b94220b43a1085fcf41a21023a3e48a105e7b9639b592c81d39fdcd2cad7688b074fd38580c8fce00c723ae29a11e7b5214122e31d6561921b1332dc699fe8865ee943e4497d0820e5e962d065092cbc821f6028c4f46a7c8ccc272583a603 (by decide +kernel)) (k 7 9 21 0x109f04b84cd6291a5c724870b4818bf9e24d494e56347865397c386a7ca0d88ab59d6f448c271a9e36490b8a19012d31352e06092a56084ae0434a9c4804313752a4227382646a03121f14626a5dd6bb544d5529f742016a87eee20492508b154e5b6da27a5aeb7c64a268468528909a505755d2e60155d4d29667d662ab4f3e6893539e480ea68c0c8ce7906556798640e490b4ca09a4f3cfcaaa29732e846c4c06736bb58ef17db2f721275b3ded365ed4234049452439f54b43a7345ab27958ca973541f1c07044f77cd76f01cba106b14cbe01f28f44c51998932e8fb9e97614b9cc52d2ccc126788a2e76a1f5c92fab0935065660066adcc0e5dc0e1134695dae8babe15411894f75ba00106253ca9b404a865c2c1243100a2d062ac48040300e14a4548495178c4b4a44358b4841528b32fcb352184920a2a2906d4065a1f899e04404795965c833536c353872d6ac824b469a645a0578272ccf971924c1ca0f458536db478036332ab4a44011a00db5cc082c9a34ad89a4d4a2a0ad3832c3514fac9d1b9049599d063f065b6df15bbd98a95a9f814771485c119e6c28623af6ca240d4da60046dd5c6b1d540c70a7d8da050360cbb96b8284628801ed1078ab564c1601895b13d6743 (by decide +kernel)))))) (s 86 (s 136 (s 134 (k 7 9 20 0x3d6a130757006c8c0e2459d067d5c2116e2602e75c12fa1ad164051142f015629da1102438c02454134009155d68b042e56e102414558008433ae0a115a1c901c568f058465c455853cd323a1ad076b346cb90821f08075bd0a01400af42575b7a89554d46404a9c1db442d70d60f53ad081465b5da7bb53318a44639c38502bb4e0e4230dc185610ea46e954a13933ca1496d3f9902de99483a42e20d0468389b2b640800410615840a6d6ae0e879592cd0884845196c80a39287030806835bbe0c2b4c7500c0568bd4b25f2c7612090053a5c97584c2b9e035e6593068c6bf2d92e26ac1ad8040ead48f35024bf21da3788f3505e1dcc99ac2745e4050248478e325c0f279a05983ac2e19bcd03ce82980c20c3e0b691be41203a21ae586535f804458e9081524850301b044421e9d1128a1882f905e591e9211af3649d602adeb (by decide +kernel)) (s 146 (k 7 9 20 0x32708f4d5b6f82bcb4a40b9009b4837b58bb80c9f202da516d092bba030c912d0b3daf5fd467f6973cbd1b0db57235342b206d385a84d3a1093b5c2f1303c996d8c2d09f8f582a16108d72611c37720d916f3eb410768b4a639ea924041b07a469d494cbfa9956a3f5d0634b7289a7e3777a7508ad6e0eae5c127a682adeb84b963a4fca5e5f944ec2aae0708634fa9ac21e5e8877d58d298e60796c3d1a14244216af048544143b321a941191015a949b6170325c6a1242dd9ee7282322102aaac7244fdec7a4144002b61135e157287205f2c71d7a109ab2336c724edbe5befa84c4119d1e4756c404cb2c4fbf619d5438f7bf12b29e1114486881f96cd9be56c60f5ab00b9a639761051e40c9d6950dfd7c984c5d34226c333940184378a2f0817e32e23ae66ac0cc10de20c41f84cc0690b2377616d89894caac62bb4a48005cb97b8522520f24512b22b10016f4816fbd1bceeb (by decide +kernel)) (k 7 9 20 0x597480959e6e20301c9182bb3e6bb5b72290a4ff224f4a2aed349055658abf18151bbbd08b0576ea663688c68e6bbc4514d3026094db9444bc919076465ed4847c80256283d1b9d92248a42f308458cbec70d1c6ab30bcb120276a81e824e012e029b9e47ce414d9aeacb004cebe260a5dd4825e09aa24f5e50532dca41cad32cbc481419a870681585944280090e20d41953baec76196a12781222c1214137884c9212b3dddf44fca2efecbe290f9f83ae1614061373eb1ea073c0f59a6e30530073c0935248f92557401ea03083cea41a7050aa71f829a8325601cfcbd2e26c8301c11d422cdcc0959a4f9e149d941a46e18919d6a772240e1d79572bb7645592cf77220b212fa482ba50c12bc80604a9e20e5d6912bed6935326b8f4dc9136e9a95585c4d495c968eacf2ff24be31267424053cc8bbced115243b1c08c8d34ae5f0388a549a6a4157109817d56d415cf20212596593ef2028dc40e37eb526c931e2b8803895bd7a3 (by decide +kernel)))) (s 124 (k 7 9 25 0x552cb13515b6aad87b481f351197a485035acbe41cc909d8c0a8f21585ad6a598fc917e4eb857a110851d474ac0060a81cc3db381f0c9f2d0f5245f9561d644c2eebf523f1814d201c4e0c590a409c61ed729595148cf2a545c96a64569e25243288c6c4e268958f65aeea5529413c429166465b5d5565233e624c956b08289789dd11724c8687dd699375e14ad9f3c3ac8a369114a0844d195061ecbab5c6300506814b523d2e36e0a05194ac1d595f34f49ab52b47c18d0c9230aae313455a172d8b4ac4558f9b2b0b44bb7a3538cb11692185b1a8a16b07090b3c88e94aab69828ca62ab4f4565548c2073f6b0f96eb51858d795ea599879ae144155b7072bb0818f0b6a1f3b32a55df9f50461fa446515313058529fd83adc9e341f374c1e462bac02badf6e53d316f87523a2c2ecb04b714d83bb16860b7496548420c6d91d86364b815bdea3137914d4616a5c3c28969871e2bc2074b0c622174b87864d1f0028d65d664deb557ac385597115367996f218a450453c52aa3ac56eb86e884f750479d17029dcb20a95a7c82e0857454fa7af4689da29093a84496168a01431d4452044a045e0d67e9c55a6165c44907a551738b04690cd6d35c963fa61dae11958d0a334d9c48e42260f5a0f6f706f4f0b9a45250c08886831dd69370965d5045c52962871f57dcc5143f424e4635a53 (by decide +kernel)) (s 142 (k 7 9 21 0xe974fd1f7d261e15b75ad3d32ee14c56bbb85106bd70a05003e7e0c48ed347f2f9568b4e3c5561cbca527264540140b76acf2dcab28692d6c712556e74bab48b4f5c2a6a0792553136810d601eaeb4c80de3d2d052950eac2da28f59d2dae0129285537257f84049404613bcb1c9f6d3731207b520aeb9a55e66056713cb12767889455f2f89e96bd5adc7ab1de9553507355d224d5bc8823c5327ba537a529196732acef80504d46e30a6f2a4faeb6a43509202d14b1ac8bdc891ab96fd63780c76a5f04933601518f4494fe712d6d482e9ebd5b07c08136f16b7892e946bb0aab8a4bafa7bd9894f2022630c6b1c89369c6708e0f988d86130a801dfc495b347bca838d4e44a7e43482ab569d41fcaa96bf560e420f7ab218555402eb2e75b559dc5293e07955152e808e99802b6ddff08b40454f281748350601eb1248ecb49a992e6352302a40a4171a964861f2330792b2d85c0a8296974246629769205c2aa1fe5b965a0557c45ac72ec0ae1c50ce2090c652aa33456450340aa1f97792e0d24e4b6f9678d6836c96789d984cb214ca895b13 (by decide +kernel)) (s 134 (k 7 8 24 0x2e4c1d4f02b91151019701957cbceed0896b948f7e5029d20e00111596395bdc092a8d74afbd16b1071922e290a0111597acc1957d922cab545f2c805625a986fdc1075804ac842cf44f9e6048eb00d248c9c2e109388870d07c4c14bcc332293554a455457da05a7057169a8c825c6865e4c2ea000ca228ca567cd57187c5a10da2df2b014302165cf9819895980adf3acd29a86146e0943ba5bff20887a979484da233ce92eb95a35d469333cb8150cb9cf001b0c30cce015994940e178794d156b2c5d00e96b70abc1147910d0743 (by decide +kernel)) (k 7 9 25 0xcb58257aced3092b811ef250212713aa3ad46937ea32711eab6993ebc9354464cc9089662d6f44a62451b7cbbe58043991a0c6bada87e20dedc12151c550160c32ac0ca1252cb07397aeabd673b4544cf8859a2ae71246316a68cb09bc4a635916a37c2f2e3077da213d52a9679525e0d0a5e9cadbae22a55795d65e8a94a4a56e14b0548716e0185c7660133225b742432b123f5ab525c4ca7b7780422143cafca020eb23b689e8559940050a05d4b10e154309a87e26e90a2a563a56b9029bad4899f2ad201221170a9eb06258a887a71e4ec3200240e61513300bd2bd157d03824526648ecb5daa5e554c001005f25ae6092059f87ccdd602153d2042a092559ede9e656b6955da9314b22e1b3176a8d61c17831b1a292ed92e2c2227278999a94d34dbf5f26cfb1d51574fd0a5a24da21a17390bcca2221c4d96992532708a4e22d3f824e596614f56cb2cb58b1ce0b9c2d1057f2c891324940198a559e240fca47433e7a582749eb9971faab292526069552252f2966170daaa12196d1e9957190efc1eb8158b25911f686800b805d81914873397a105642ab0cb8573c2a11600b85575f913321b35645c02ec000111f18091a351101172ebf295a5ce1f2ed04855e0d47664ac51152d0772e24dd226077da057ca60b9254401074351a475a0223da41a5deb452a02940b45534de22609612f302a47b7d8c32194d0d6c31202f42a302a9ac4cf0685422c86cd093b9bc7a291906bbac4b3db618e8285248a09c00d820ef42c18d05d7b40ad29eb3 (by decide +kernel)))))) (s 122 (s 96 (k 7 8 20 0x26688c403c3514e14524a3d0d6b52eb0235edcacaf249eba1513712940c79b4f24fb8a01d3d774a55927db494cb2946e0700940c61584d5a7a69336ce6c9e0ba50559a5ab8b68081350030eb5180737593385ba325adaa27a50cd2f5dcd2173b20545d77ef253a08bc63f5032e9018121d694c4bdc99e08294a1f104e214a500acc3d775591024706046bd00f2f48a34260b7aa08088a103d832ba43d0ecb9d053333cd205307e459818c323be86d182cc17ea15ad69109b13 (by decide +kernel)) (k 7 9 26 0x2ed623a0d1729b6e968e96494d1a8649105750c5b2e9e97dac8a3402d4a684debaa6622a92b2c895efbb0c561de84ecf5580c999b5b6db3bd19827b51d138e4426822dbe4808016d5a29d7424d468dee39048b40414455912d443c5b57585e0c2842689d1f9c58575a37ad76902a71224a93597e227298b1f2db0496ac85274f959874d1a4f170f11a452d43d745aa208844b4c279386a630c22f9e0dec8e8d4a5e0fe6261c12e565d624c39956c461ac186ef208a5e82db54ac114466390888934a4c342106b2a30d04a11698802b32a04b135da9ddf2c484ebbac504de313a500c4d1a97b3412b44435b114624f97b2a474624e628f4d41572b248421937cb2f81526d725308848e0c772d71b606bad04e43045dcea0d6c9f2706029833ba50c9b5fe93134273953803a5d313465b7428a6051337ae078b3956331445289ab0ad218c51c951d10693263ae82a3a197034a50c09192a02154a263136b75b3c4cabe94eba8b9ac4c3261134694c54384adaf452f5ae348199da5a5af148268e96c284a63d06c4c89098956905743656a387da94b4e1061404fd4af6e2823d8961123d8854c4d4a1e2d2a8213282531a458883d59a025024400b4c55826f105080a1c351ab3a614b48f02ac5435298b42a0a4aa1b13d1aa58e5561a80cdcb1346935280561492426f5ed3 (by decide +kernel))) (s 102 (k 7 9 28 0x3526dc08ebb9a90ad1a4a0a49483529efa5623a09360a5a2aacbbcd042f8a0c521d37a606cd1695ce72184aef3bc3c7b34f9a12aa524ab2c76d03efec302554a499c14139e84a2daa49415b130a7032da272245385139503173e34d11c3c173a899659d77e371f6e0cacc00c33dcd22d13158942ad06d959f41a7c00ceb8881e6508590397168c8ab2989867c08d3c9934eb6884ba8ae37565004a6269452e86e34d8c5ecb187a1f099f3728802965d900e94b1c019414968b6e85aca1314a16a534eb565b11794187b9d2156444ac4b90462f3307a78c3c1cc249092d6861a235e6cd22cc504a2b020ab09ecd27a3498cba31252b2f46af2c89895c0deb9c89594244969498998448856250f855a51cd4ab4e976baa908229fae3f3d7bd29705600ecbc54aaa626b425031272374df1a8e4ca792893544a4c1d2c5c99e1a8c15794aa4df428db1a798022db6761a348eb0a19d462655bd6a3d4afc2187114227806f2329a88b91ab08049dceaa9899d3f6bb3aa029e53a1857b177a2b347649424fb3646147d25305a446a040351564c844b76ba4db88d0763539cab9309d5cc221b7d1b130cd93e6c94ac900908371e176902668e07658aa53e2635a2418c5de94a827214e18325a61813 (by decide +kernel)) (s 94 (s 92 (k 6 7 16 0x6a2405a4314139d97121121cc48b802c726337d959a40e75c12c18131280a8522443edd20a8254d733221e56fb749c9232fa205415b2101991d335338d0a75909334cb3cbeadcb (by decide +kernel)) (s 81 (k 7 9 19 0x7db34dcf64640acf82c568e86f067b138847c627e5e2bb44f19c45a18843bfc9383582509c16f3e3959789de4586f22a1c18990e924b65b11c941d305ba7c33449a12358545368a9a8c4e127c95918179e249b68bc010dfc0f843b2cd2ac3e09783bdcbe58a0931702f0fb54096921361be0f8a2288544200c120272e13c2128589596f5825a828635092372955e49ce8944203a52396c4ed2d4428647ad12d053b2cc4ed8159d3b1fe7b8a108454a87b0c4ff27441a8c994b65886033875597a9b3a12274ec4ec8e980f268338754886211a6a13a8496902b1785b44a4271e81c404bc7f5788a20124e391cbb5d459b39dae4b1ca0ce2485f0220c12d0e58d62922d974f950e6056b812e5915e66a7b890308ad748e12e435d963931b342565a2fb30092702982db5fde6522174e601164d48019690659096e58290e104862d6f2f3207bf46eb539a0dbe2895978b90ea2824a1cb69aa1c0331ac8989893 (by decide +kernel)) (s 96 (k 7 7 16 0x1a4989c1a9243fc0107245af50de24192c907fc8d5c7bd6e5f0b22552e05c7ff1f884d5b5d56be5947e55069d88364675c32b6276313c66cbf39567bd099a8a18d050c4ccb1540206fa07c468ac63a5c4431f9a2d0c219674c4dd36c2dc856586d7a11130f82b62944fcb2d0862d81b5e884a2b242e83d603 (by decide +kernel)) (k 7 9 23 0xd3bc22caa261a943a59732ce4540b7622424c466308988ac4103dbcfe64664fe27e184a651849a402e05b50914ef6c12c665e2379165e7cd15cc5627098621f2b0851849d5659d10853dd14301bcd2290ac92062a55294e612b5611c78b6013d674208423b1f9028d11d2408c6fa05232f7a1474e9ecadd200a8b2213c51f9c5c3642441588589326624c17240825d3a9730837a5b146bf088f964624272d9c7d5049b0d52ee048c5de85c265b0e9832800fb21dca73820d14002560184398f346fb001398aa8cf965d98cf97ec91a6dca6267432d726c62fa567f20d3448227a113cb96ce5bad83b78f12644bb53841d965e5a11d0464be4620322964e0e8e4f1f592b8dc04019e5d906428c4ce87465e246f6159c894709b2f03b7e8415281cd9bef94081d7d313b24444f112a644b1e57a114896ccab2f024f575589e83a603eadcbc6eb214dfb585658e9527cd2ff2e7a025d1a10e9f992f57a74b87a72a6a0b84524b0232c00664f6b9f8ac2034c1e7b5093bca1765826cf150eac7612073d6bc8384ba5a11d2f7c170105cda127500f242b2ec6bb4cfda10e901a5d0a49f8a0864a1b4cb06284a6735cbcb7af4d93925158237220b98159231a35281262b76acf02f542602d65bf3288051472ec635b8df2513a629e10d2d48e119f248d06711652ca1c007eafc13812d61513800b1fa883af53a7c0cbe9a0c4e09514d281a22e77cf5139cc72614361d0d1cb43c5205a0c754df54a20d0e8cb126c4cab (by decide +kernel))))) (s 90 (s 142 (k 7 9 25 0x5b5884435e24707da74bbd7204c4303582db2525240beb15afce81518924e5b0dd50ae72d0b8216bc0d15769c631751c08b6052f6962525cb309586d9147f8caa9244605ba7462782272df9c0e16d91162629770fc314a344cbaa0fc312315afc2231173c375ae7f70988492a1b0da69169250eb27225164e1d069ae5878882989b67b9814702a184ae060322ee52c978fc84c451f9238cb9f47d9110732049686f71bbc0e01256ea8441c8d4b2c170c4d79b8d6259f64e1c0fd5fbde764e84e555ecb452db5cc640be350c44d72ca804e08a8772445362655893b52679184a6a3a3d266dcd5c984264587cd3122f77267a43e5061c8db2f900401d24d68d1bc4186f996684bcf13a50cf9e3b49f18940c256089381a6d5ac9b2189859f10bb32c621f20655a96295a1db15df8b452b9d9b31928cad69391ca4690d815e39e25073c5c8d43e512584c423959609a220528d22d25ac76c9669507c221162ae10c927e7a3481d72220053e71951fe56bf1b8d73c38f4862570369a45b040e049de07c0a393f335ab4a08982a08042cf3e052d113eb54b80a22fa35bf5c3626a4c1ae5ce34870b76332a05a341c76783a2dc15235a50c47dae581753416a0629a29ee5e3aa495a68f9a755ad07036317264d149eaad2b8c740844fa4b16a62e6895d0db6bf70e2d512690a0ffc23c037010cd3c3926db00bf7738a4b02f77e7051eaa9e876bb5fc21dc921cb8da626559e589a88f109252c49ed3 (by decide +kernel)) (s 134 (k 7 9 24 0x12b67223e613b702856226db53cd2c5a85b9785f9d8a59109311ac58413488744465ce97c41b958c70d45c92f261b5047b442ca54869451c920b82402c0ddc3a493013e07b4e5a4449ba5c282402313c919a4e86c02da6450f678f5004cd97464f864b2500088b09b4852db2ce148b5536b25c5fa4ac7842114e8b931b584705fb81d2f9929b32212655e0e14c6d1095bb52c75a41f5bee31b207e44000e6d7f5b844addac1904acc056c9966d701c993ee8060c82d288f9c287c0f2bab2f147cdf206904923fca94528849b4c820e871371964e2bac2cdb1b4d9d958c733cea18f26e0e678bcce8c3858f0c2ae2302491f2e07efcab50c102dfc0dc5e4f06b86462462c8092e1d06ffa3e44f233e093819a6890c81c046c91850e79024c1225e0305211dd1932580e90a597b47c0a01aa4c20bda684dd24404e9290b91a4500c12e8a8d8c3a93cbe4002f21caf34db020824ec6c85e3831a2fb0b8e26886d75b60b426393125343981e64d9b5202824c4bd1a0441a9067b67e641e584269f3540210e02760931536216ab8ae0ce23c8580b71369aef984c006ab05e582d2ac470809a288506572697455f42d804533db14c06c43d2b69b563f5ae1b7cbc42f0a6a56c335fa2269095c7b34bc0f3243b28d860a730e14465b42ac765150c2f046d745d0dcb (by decide +kernel)) (s 146 (k 7 9 20 0xa34035fa474647ca90072606b55ae252ea44cecb0a300b6b6e0b2d409605998a1d131f965449422f72e9aec036bb453b2ec90b90c07089bf04abbb95e79819f8950ccc8334a1b372c7061d7e2c7099e09369a444062009091a98422bb4f128699a4a19004f21963faa2ed4425048f6911834dc2ca253b1a8e76e103b966b81c1189006e0d259e6184b2cf485a27725967e60b3cf4526d59d372c36f9392686415ecc03a0060236d8e4f1f96533229765e29d936e245791395d0086191924443cb4838c74dbbc1cc2d989b923322961b7b90c22364140ceb30a9dae00c62641b04ac08b262679146a773863921129d381ce569dcfe314d4312864c56c851a08245380ac840711529043a071cbc7b95e6c3a2e1c024e50cc4ad4b0e86c227e4304a062ac3ba20942a51a13 (by decide +kernel)) (k 7 9 26 0x28d3641491e6c705ed40e694b1ba4d1a24ba004fb3094326c9daf756006140205c05a831188772e3b04b41b441c4a0060e7bbd6396aeb7d04a4765b2d0e08da2a0be08d85c9e4ad0e41f65893b374016ab9e45cb3e0928e7c1234260b449b80c29be205764053669a4c48484b0018c4244dcd95da29d962b6061550d546178f261a10a81263a84372a3c2366fcc72d4b1d94240dca7b2c2ef6392bcb0a19b4417303123e680c692451669122e304061bbdf3c1f2ea47375195e79342a5649f10ca79129e6541825e2da9618a2ef80cc9748a219e27d9b4d4405cea0826c6dcabb1aa90c2b0a33360c825fa8509009c1040238601372c54f9648452fcb1f84018244998fcf9593ad5aa242740c30ff3dc6a220a12b0a4eb41962ca4a19d4e084c99037cd9e7c0a7ae54fca13053c99fa4981452907dd69a46ab4c83ef04b230fc0708a87e9c17c2a4d36d6242a3e494bb10c427b4e76bb107822208405b24d424dd3719e86c52ee986d92c70c2af369b722be430ef25361d0edda3a86795ed854b3b24f874da2a1d05789195e7979a8bc0444c527f9b659384824a8c3bab1853368ac381181372f4b (by decide +kernel))))) (s 134 (k 7 9 20 0x2daa4eb548f9a08a492bdaf44ba7593c09c4b1b814e5f906715cb2232c836526a0f4e5348b5125923288338d8209ca914866eb47d0c18bc72c8ad5f8440c23c09402301c2074a7c4222d3e08cb8caa182e8c1fc7610422a3960cfda9ca3f8107608f69be443f069240258eb46802070d1216558936cb538de1b646a06f004f312ecd04a11c200e98a0210c0d69352326e9aa40647c3a6d7a21903274e029076482011d11cb52f20276a23e87c83fb10b98d25dd45c4215139b4105b6f89cfad08ab34983a6ac84025072a657d0051b9763769832db547cca4ae05b4482b296aa8c10883b1294bc1b5c254277e61d2459767289982c0c0b874d288b289672d8e6174650423cc89681cbf202619b54ae18a1cdcad26813cb8542c19cf14bd448c3ad9e01d41f3cbf54e10642cad6ad768429684c8bbd53c8388764931097f5125a1084814b2aec7a84b5c43982d0309321fa483be48b1555657f36b3cc9551f86404ca11f0cc9b0d823509775a9df48465705eab4e028959d3d254c483d1bc288a7056196e41201efb4d9ee6597954b1437229854ad1175043250e7ca0a84b8833a60a15daf024095b96aa152c0089f61517e967518d272b469543211b148d32c53dd00010d5204b856913283d7086580621208caf564802d26815e29cb95b59f1025664cd4ebc5348639409a4c26566c4a41b443b1b143e2032f7442f8bcf2e8763 (by decide +kernel)) (k 7 7 20 0xe5dbe6bf29c12be26d23d85746378bc987142a3962009a926680861978170cd53091e1c2f0880bc092b2ff274ac9270b41c224ac06a700baa994528724a5ed334b91561b6ea68133574a59d2caa86b75c220a0a8aa3465ab069340acca97dc01a0356860cb0a10eca4905a4ae6b42ac984b4e095ed3ba4552f6b9c985a25f4301a332137 (by decide +kernel))))))))) (s 107 (s 94 (s 86 (k 7 9 23 0x116e98a87460d2e86790d0a826165422fd2a42e7000d56348723586d71a20801d6470a32113566a8a4842903815a429f6191168cee01253150e70fac6093456ac06c73cc84454e1a54a15e5743740952cd12549dc3ac265091586583d2d07b6aa695824d184358022d6be2e338cd0145cee0118353a0aee45649e083048d61b4986318619e2c0a32533ea29d02a2b0eb80a4c697958924719022e1161a9a65517d11c0111d24505d59f917935236c5111c038465d3ab2600d1a08264528a59d447b185d0d54917600b8604f921c9e65532816ee1342004742922c2c4854a4a30c2d0c97412d22204df1e9a3e86b0ae2c5884db22cdac3fd4b0a997888ccd497f0bf431c511648be820bf55309c8ea3014e1894cd960d04814c571cf124075f0220c9532186dfa11dc8672291c00688fa2a70e2c49b13 (by decide +kernel)) (s 121 (k 7 8 20 0x176d0aa32621ee245504843230de2000348196099dab28855445de5cb35202c91e72a08628a281efa9427b9aadcac6a4d56c130b4397106d408c23a52c7f46cd769df81ab491223a91323125da4109c8228b22390f315ae444aab0a1298a8f72a8a39113d6359afb2b83476551c84c1232b22a7413722a5a638fa027add70806b58b040ad7a1555584afc3a888cf10995a6201c8ecbc4973ea83659989764d6a0470c898e148f1445a9a224241c66990018995896b2208e18a484810b44c9a12c79813 (by decide +kernel)) (s 96 (k 7 8 19 0x326a4db28bc621a6d61292082329fb91644dcb9090d21345c6171411e8972f01de4a8a229c001a310cd5015e242b1923b1eade6899344a08f441bc5dde7084859a2f485e4dea1619f842159a314b7080e090d1d9934cb56033094644c6b1e6e36698b0701ef04f55cbc8960943cc6ea1cd09c529e2a5266822627e2577a1198c9a828bb964ae687201c8dab0acb8cb70c2200550f62f1552008cb1a8adc89669381b569210196632b12251a86685029827d32847ebe49ab5da1c2832ed6a89cc18a85e4dcec44a87d0c46580c79b2917aa39dc80e4b8c1ef055c5a1af8fa20f28480846f5b13 (by decide +kernel)) (k 7 9 22 0xa6d0f0e3ab80557168535c20c88668931a131069574a1a5e824c8b8fea1a7023cfc11ecde104f5314246259efb72b466248f0a6ea21bd42bc5a53118cd01f024ead099996d9523f0cbeb8fc5fdae3ecb17d68412049032d899a78f1a7823c5b9f827aa62704f048fc1383344523089e865933170640331233543e8e2404c5432c47005cb819f01544220d2c7439009209429cf434166fcdcc54506987c2fb24048e80bc84a3e4684b9012e2c6823252e550d0a7c64b589d788b9e560b599628415945645d4840064b5084f90a0ace2c1a4d0862508444108d9b80212ec8d7640991c42462665f56e582244a1d3d6e48397a109a896b531096139e84e16336fd91045c99356254cb3acbfb2c52ca2216d117329e4520120cfd003a321a090837372f4032c1628427e91197c8f148b1ac139514748470392e754ea848afc5841cd6fea14bd69c486246e565924169463a6665e65d5090cd1272922f35f4f5fa526d50119eec62fa10425854cac119a23ca62fa126334c097da163f1d82790fa7adcb29a341212200db822b9d08ea864998873aea6212665c8f101d46386c4cab (by decide +kernel))))) (s 134 (s 96 (k 7 9 23 0x1342b685888118ac6d9aa4e6862020b0a992d704a290353a609d1c66d8d1a6654457f1031a8441206c5670242443543037631011470a22c49312769f1aca3e175082a592cf0e14935033709cfb3a84e6b036c506944d2d10999794cace6837724ad9740501c682482096d2029a85840dd8953f481cd083010326534449a08e4b2683762de19e224a6803b4a73a8e5242d868249a50ec694d35c050175cb712867684251772186242110006a31e6eb60f859564764d013b3caecce96909954249c32480b424cd08985e43a09b95a730a9025abd436e69a2c08dc41d8e5284136690661aad728a08966062340102b44e5450928e2f9b23c610139a62c79f0d5452b43dd384503028a6239bc7d5049b3629e2060462760b08b61347b916501c58c5041206d81f576b569344e0291ea601017924ad8aa98971879a1ee44c460ddf3bcf0e0285b41e28bf75289a120b2690926d9481c84673656c51ca09b2dc1d8e8733416c9138e4043a11c33c51055a239fd09c8621f8c62ee4104ba5716225d2b580c11c904b84c278f1bc4fbc3109375ea16709fa48d1241235a85936f0c504118a893961904440ce064a37a4ac0ae7609cd2539f903f063682c41f0deb (by decide +kernel)) (s 136 (k 7 9 20 0x665c6d120ab86cda40bceb28a804981000b24257d71494c326b112c16e1f682c75a4be209d424c80d300591ee44f1160969376b895d0f209d440cba1b676b2f62027f252824a28b90a702c213cc1433a624fc5cf86392956845e093fae058d0694ebbe89d508c3705de2ae18252595671263c4a006b344104220edc189291286804c0691ef041000139ac0ca8f24590404a32e870b43080013eb6668b63bc40c20100410128382fa55a95cd2a528e9aa8496d7664d08d5ae80c35410870ef24a47835acc4ad0960ca68a9e56134eb08410f65700b2f4a32bad86e82a8034c35c6292a81835cc51734c2afeb19a2582958939260f8bbd3cfa41136d15b96822c42598bc81439218d9e1e480137240b2ef7044a04ddc08233650d044ea6dd0910a1bb73059c19aa5420edd4d10582a350f7227432ad0ca024804237182d7a0a0937c3890820846cbd533608198881a56eb201da315d30adc034679220125490f251a192402fa2540c472b754a74030c312166c9638502c850feb81b0403dc4d5916bc8add638c412012deb (by decide +kernel)) (s 101 (k 7 9 26 0x5edaa8af4a2ced447541030c0d0a56bc110060b5a206655d474cb6d8fac2946e2689689c2cedcd2225906928eb811846f34156595540b201be55909ea906d52528e687981344ded28d350c110d19a2812d2568c73a4035199e6cf20416e9a2a404a02227cce19d14dca5a6278e548bd68746cc6a02139262b24b483409e2ca88ecc6687c38102d52020b1cc7522e6cca9acf4b8d61640f522560ce17a9ccd23a828afa025f770a430b402e1a73054a800a0dd7861068b218289a7d0a9ac4282784a800504e08bf331694e6e402a4d03315de1d3e1a332dad58dec903a75bf5053b2d21579b0fe3e1f0d61c35081bd8e18d12ed53a780a1d0d5ce42eae08bc71daa070d4044ac79da4e86b6c94924e1f3116a570480e33280f274ec949f5e8deb21a0c356ae6beaa6f171c69a08a08a31265fd456c0446d5e4839aa018624080a010d9830ab494e9a28441bb5784900b507a5c3facae13038ff435da2b3a832e08870a127c411099d3053a194514fa524fa0a5112b11a74141094035459ed28481a5080ac06cd2c71f7894742006643ced542aef13800d9831ce80d26ab3f829ca0b74d386db769a9e289142c8260a605814f04f96f3a106b527d1441c940e2691723d078a41180374af46af166785168c298ff5bd743 (by decide +kernel)) (k 7 9 22 0xe511044ad0c599864d6812e402beb002c1e7a6b80dd299648e85895cc1ee1441b0704cae24939ac82fa4660b45f504b46346f5e647bc1571a883037fa7bce8c8ab336bab845c1be8f07545e52680a864b74e6078d344ac8d967f4f0ae78ea01af048ebd50411a2dae56402d57119f671964d1e298d86391024b5652424eaf00b7798cab2c892c996c43002075b6cc04785a121d3ee3aa563cc66e9452ef4000c2334525fe30891801068e06f5e201681baf30f0a5654ea83890b395c661c0aa8e998955c120916d1e60aa000f71a554d62c026aa014082a7b1c0d3c0b02f29e89380561e29543b7c0d3d8c3160f3ae765684b29a348408b42a0970824304b1142575cd6e41620d2a94ab4888cb25ba5f4e26ab834be037224a3527d73629d4e18d04157d20cb6e9153284495c2eb81d0e470b59ca32822f06945251563fbc88e87909110753d93e741d04212c8af61bc5675155348ca20630d3a6519867378acf448c061d2a8a340feb1262c00eb041ee693a554d330ea46b9c48c0f361813c4c01452d037c56955a8a765ec8b9578770ab8dc4028518f164b4c7402aa24a07831e6335d92544a04be8e54afead060787425bd6358e48bd511650a9c0cb0bd2d4243402121d0e4c051ab0b878314de429fd052b4c2aa5ad2b463930806895420b0207321b8448386649500a94cc8bc4dc1642a20d0e052804864616b4afa1b3aa4664b7018f4f932b81b7917a20019304436e359510982d9aa242f002929ab462b81212583123a1c93 (by decide +kernel))))) (s 124 (s 86 (k 7 9 21 0x6e568746425334c8435a84a69f4acca1d0931af082807280c22d3c1d1908b7334f456070ce45c4758432050d665958ae0466266994a2d22280641adb3838231f8e59420df404549a332c25301392a70d2006422d6225cb911906bcafa992d4662c16022124a719222b149638f122a126d99a35168a9302c0e6202801908b2b85b6e47ac09158546a2c20670ac21119656358a85610d0012403ad46a34974108fe901f1f8a95d581cc105c688cc50149467e268551592d2a12e33b4b1d7bbc69665f4d1a22127a94523c682a09d85002062c44c8f94ae6431e29082ea4458d0502fd6962cc2d6b45f9d47597950542841588ce54bbd71b6e56ac3a0e69604254b95a90a615966a9590386168d222d56c660b5a2504b4a26d5e1c22366567414e582a1586b4ab1cd878a153459758382a5a50ac2ee8cc488a93a598d16c4b02986b3800c76a9693850b41444742a5425990240b1aeeb (by decide +kernel)) (k 7 9 24 0x155081984e288284ae82c01747453f062912970a3aa1fa8960e5aacad8848490a1232774834c0140ba6d13981a894fc000590b805969b037513864c6bb182d9e4a193581d98420cbdd772a848078d32d0208a190776096288561141c4990baba0b06b518f7055161c8546712e149aaab61d691d02a0e1dd1601928167a4c858a7e8e2dae89f2dce2d17c4e3d3eff4b8f0a333ad0931ac072ed365718422fd47a0de25e2858e5a3319b97c51882701501196751e95a7efc54414aad2b2838f1a8922421abc40710567a22a72c49a0d8a70e56ab3cd5940c79b580a174667cb6729b8341140e28ca68ab6e86fe2d4873183cd0a132d7d8e0e731587565a4941ad1845031268963a7049a837bf0a84515c5b58b001e44915434ccf0b8cc3ab2771483df49936129e8a3e160ba78a0c2a45ba0e82be4c5747da7eaa494948880014bca603a956551058202b01051475d8f1403d188685902154ba2c3309c053bc511c152d340550d4a72c4556ca281e128cc9eb3 (by decide +kernel))) (s 84 (k 7 9 25 0x1568407516750e9c2c70ad4c28b9a95ac28acb2531ab544a0e18618d2b2749ac4ae98404eb274e1a555dca5b2170e95960e5c086bba3555597a355413415204974800bb2421c485565981295be2e80087150d6023888517004bb3740ab47a01764c54725dca34326bd5f01461865b4194503526e5827c40b22db1574b56d88ba906d5acab1459b2c85439b44a40b273d4980d1240b2e1b17a5bf0f3436f96ca0d5924483862e8092f36487caf700fcdcbd2ee0eda210025500208974c3824ecdd06bc6e771172e855d25cba52abafb2836061c91d970b24a5e8deb45bbc050c034e22dcd442abc055834a92c132a68de14d286741b995b9eaaf4a273d52d5c5555d8cb4e0289d7fbe8aa61581a397e292004289cbb2e071424ea942618d01b7f9a2284c7230d6ac51249f8a4f7bb28195d3d5ba40c2415461ab8442a828478817460f41ac0502ad99caf10115215e5f64d0d5caeb52837ff2e825435b9b0f4a2880b15204e66e97816089e65e152372e49a841a65a55921d5439e2f5b5c5c30949ae2aab0b5a4150ce47288ee86bcbd87d98be41d71037f02ad1389be4d58e821298c2842a480b038bb5866524a4a364947212b25e20ad2d5485801a42c9155e5724c7245ec71097160dea9a2054d2eac10ecbc87129009822c8ac29124d5374e5d48140564d0c716256e58a55843e83b559a2aadb194924396140e40d46817c18793e1a48e2725568fe0b31264042caa72ee9a33 (by decide +kernel)) (s 129 (s 86 (k 6 7 17 0x6e608591229766c452950e0617aed3082b864c84285cea1238924a7accc290098913112e282bb363f227ac1a534b14e908dc2da00a04214005350809208a95445a8c285bdc3970a95540813186a98acc68ef342c18d7e3d1498285374a0ca91f9412986dce281055614e1266aa44a223f083d604dcb (by decide +kernel)) (s 92 (k 7 8 20 0x1552f12a1a62f8c0284b862a9c225d7360509049c854d489601baf306f42609281adeb0522057209726c709596221aedb779620a004494a4ea9f24413b1130b7a278a315832774124cdd2d6a07211656452ef09188123db41a08f065b6aacbac5884e173b0ca24c66104e539c79b6fb596be45271009635a8c4685283a3145100cc520f04464c016db02441a974f863cf32ac06056242aa819d5a01a09c4ac39fc0d2249c79a35a836554122d1a4189ee9b33 (by decide +kernel)) (s 96 (k 7 8 18 0x4985252155913236a5ee5bd0e68d20b2306c0a171cb46f7e6d2e71ea9c000a133cf64410b129505cb928b180526243b4190c9afc9565110117b2c24f4526113147a06bc57e171e8a45239ae3441f6a88a54386098ae4cdc6e1ea819ede1629080d8313934e38c5e9a3c235266a34ac798ad818497b115583cd84a0d77c14bd3c154a405a20f705ee112c995288d9d9d1e0520252a8a84052ea6c3656045447a2907be8be3648f17369a043b307db7c09fab2a08d8d48622deaca6a173a231655d92fd2ca229097844c51eb3 (by decide +kernel)) (k 7 9 24 0x9cb1f45a0146f2fdadcab2a112ed865517e63dc2510116b1444794995c1171a2958066a3e10775ba07895c006bd2944879d3f53881284999a960837b51efa4742a0254e1a563d1032ca10d721142ac4a6899ed774002b5c2274662931295b009ba866256546c1232a73a94400e442e8a5c7bc1151b2c719aa213960a04760aa96a89b41f98498a710e2a102671089ab0032c9cdb26b4228ca0cb9a4744aaa8accf543180516ef209e596229c229468cd1568f69eb3a1baf159693652f9a491172e97336069051b9e7c67b2d3c7ee20d805293822050a2712b1e7646b498c208a5278f107830a205071a3da78ae20916e2fd1f83ce18040837b81471916b365b75949a7224165a2d63ed85b68797aec0a0c226a349aa422d2bba6a34ab5bd958b669111012d16e88aae6e6cfe2288896c8d121d3f114bc361159682278345a7350782c912668a530456e0ae3d1cb982220c3d9bddf489982068dd306695964aac50d2ab23d347939addba0c3d1b86c2628ef8e351ba13857a510f708e345b08987d9b0a312c6b39b7c8a1bcd94096fd2c8458a40ebcf0c270886f36113a18305ae5c838dc6e8104c52633419c44962c0e2425b440ca1a2065368fc18a6c9e11311904ad55e93c6eefc71a04b72deb (by decide +kernel))))) (s 139 (s 133 (k 7 6 18 0x352bb66bd9348a5dfb434e250b4bb42bf5550722897d809a0c1ad456e29c64e40f3660a4592343827da50538c9eb386d954b9c2cd6f54538c493 (by decide +kernel)) (k 7 9 21 0x372cc7e500dbd4527a370e999432f92700c84992237d0cc3270c980346fb650ee38d0e1d2458e25aac0023c0b00bbf1cbf57a6629368f41ad53c036a8aa21a94cea870b1c93cacc903726c3a4241643045e0e1280c3dfb9f54a0b2aa528155418ea9570aab6bcaf69c522d932f72d19b3292211b9d3df81698aea0659aa7a501a2054a92373aa0dccad9924d2b704b2b5079cc753c3de76bb2df271283274159bce3dd0af1d2863d14990e315c192a072d49d256a859c96c70136661fb98ad29d44a242dbd99ea2cbbd220352c7b0026bd58e72182261cc86a9244011ad3d095078354b33c28321ed7a81de76a45d4042b1e88511b8c6bf5338a5589971e118ab68fbec4c56053bc8d7295183345098bc45bd5331b9c0d55579854266005691ea103e2c294f160c20215386231284c5e6d1a1488e28c4a3da7b952ef4a14cd0ebb58501e9a099b658130bf2b01b88752a1822dc4c36809e8e1aa646a04a130474462528a28cc9bcda04c520172cb7372d2b1e72992e2b874a71b910c4a26b0490a938c08b726940d6929563d14a4bd522d7a41b5829d0d2ab6a0635c2a842415c54a8b66b44be69b23de491565d690344073c1d25f944f12369bd0f16310807bad345ce718addacc9e2944668da92410ea46d5607a78403de481c4e38f1545b10150e89bbf0768b314aad72572061c4e3d01bbd7436a4895925431000542da4103118524d2e1ad369eb3 (by decide +kernel))) (s 144 (k 7 9 25 0xf6e9d55d80c26cfce60f7d242cbf868332a09c8cb80e013312ec8dfcc8845c0035a194c8831cac0210f38265da6b1c624942a519aa9f37af098fc20344a5100a9c999ca469a5b4ba3913002339ce87e3b0a9ca16e9282544ea9bc96956492a221220a3e272127743cbd1691594e48c167a94bf59b4c016f50a2818679107be504a6f3ae24e3919305c8d41bd48933f0c9345b688bc226a772060f75a15036a720ac83689694ccc09b16193a2945382a0944d3177811039f0c52cbf1822c8493902e80199991450d6628f62d06b2939acc9204b212c4810488217b37295a5cec990081ce868516898752311e286c1398e391bc4c70a190c89974102c12f686b414056882a1d197210ca17403ac80eaf06542b285c4036a85934e431ca6bb2a09075daf8bac21601147958f3f5f51be063de29486c8230e5b405b23448b344dd3008cec68ac30226b975813c48cbca941cfd663016e5f74d2457291742a78286a5346624095004d62ad12413535be2756c72f65d306254346b021160112a2f002373aae589a2630b1ea30a83490e590d02729d2f2b11c93 (by decide +kernel)) (s 79 (s 154 (k 7 9 26 0x9724823d58dc538f7d07405a1ccad0f7890e9b4562338272b5b542a8c895f01be5306e99423c1448c440e83cd475d8369d346f7a30c86b15b04e454cc00fcdd2e78274b462895bdce02cc242cbc49c19036bde004b9864260d63cec743789a8e4656a1d0492371494084347035a3e2c381a1a730c98f7c78ef54c7a077725d75a1d5d21656a7c48c48641aa04592aed060d63dcd9634a8731987425c1425d8f7ab048888809b0ccdcb026e9e5a4388a8e80b73d42046025e9a41ddc89780adda9123978f69a9da253c1b107594123bda95ef69579472020d645ca6e758ef257148dc90e7d0d2cae498e518749c95b9474a000c8871e65505a313c0afa627018c5291ac7884ea4c502b50b3277412e56dd246a52cf7041c0d4a0d69c22f59ca4c8dc4ae9594017404b8b1ccea02e3cc5205d29a00529939a267a920ce543505d2e607d475950d5cf5c9011712e944cd19ed02392937aecb (by decide +kernel)) (k 7 8 22 0x3da75a45597e2b8d2e162858e63bcdb1d232dc2c2074da028032fb4a24bf499842c1d30b09aa46134e46631f2056a8e0c4031a7a25527f0831d3802a818c9c827b3494961b92009b9068648cee996dd6f415689082578a40e845f5960682c1ae068e1190065231ea094fd3225fa47434cca371a0a6d37a66013bc9d3418f3edaf5d43398a0819401cf4a72c36980d80a75250be1932d721514b197ca666519a9019dd3a5a8c7a1219139eed506c6e3d2eb89284916874643da9c5261e75c31a013900e9e4bcd62f71eb1ac8b25a54444446625cb1c379b08948f5d0d0cb0f09010926a9b18d8e903cc57d96da98cc9174d484404dcb (by decide +kernel))) (k 7 8 18 0xe9255db24c088de2bc4edde5aee2705941065ee0c40ba6962b528f99aea1225143d03301791661113a9a4bae82cb4913262963b799ace1b144962fa7800860299970c94c88457d1c6835287575da685336850c889c34439b9107c98ad1224c01c91d0d5a93e1201ace9d2a96d651718a45249865cc22709a0533260f5e80586434dacaa18f374830c82c462ad7a1a1e649f6572981c9195d2d41ba5c450d10013dcbd2d00428b089b8a074dcb (by decide +kernel)))))))))) (s 101 (s 84 (s 134 (s 86 (k 7 8 20 0x95e2b4cf444213c3221b3c116b40bab8b08859053a8dc5a0b387835231bc790a0a3e44e6516320b771533984188854f5903236ff92dd946e352020345ee214b41a6148859679aaf47791bc5f89f681a610140102caa2064099652979cc1cbfc6d158127015251fa220d642a2dc40dbd87ae790f01a650215e129684f95f203ce1ad0a1a13ec2e08934295563908233997b578827080870217c851843e4693c2ac49c2d1107adcb (by decide +kernel)) (s 90 (k 7 8 17 0x1b6128a3b401965c3152dcecf25eda16545bdf86e4036591f972794d547ec9565bda1c5db52a8516f3e19ad2fc0cc1609a81bd738b8596c3b9b39062f1ca064aa7b94d0f3a5e6273a949cac67972b2f0b7c89083110a3bc079be6866b4368935e66bc2cb45a59ea9e3913824f1c51829112c6a462df2e4bdc189cde4e483030799102ac29086a9200b02ac272d1f84e2a48312e203c06012ef2906d52d1dae4ac0691200d10fe60b1f53923cc015135080cd09c8eec5e6409549a5bc19d4c2e2b8491d8756170b2c0b (by decide +kernel)) (k 7 9 24 0x75b4711949a94881a2f2694b21ac5d421c013762ab52d74d453798368e9da4b9956b9a9437bed0b2f8dc1155ce41994bc0cb9620e88923e500d52d8517094e52d71d744cd510d14b5e6f97665050011c2e5830799ada2722a32063e5c8e0eb8338293917e5e6ea409751150304624fe6f5704a0aca639911286a3ec8cd02f4474ecc331e62cf1ba43c9a51430e98386ea2b84bf03669164e9d0c36917de0f79a0e62ac28004e65178606d127c036f021822c45b7c22391080e30bc674ed3bc75b8484d294b5e699c09c8ee3df269d0ab99b8df0a76158514ea713b0e983875b6186c8ef6ba0815d535e4623ce166484e9449c535d54ac5e30432e871598d4aaa4c8b0698387291a50f13a0d1c98444ca2adcb6bb186dda61e1ab094128c3aa5352d3b9a0385064d2936a280815aa4062568c362026562166857247b71781ec4bc82606443ccef7b03c69a05cdc18ea04eabe18cd27c0c0398d4a0661604160d081ab16c01643908300e0349a5e08cc94bce6abb42c6a79cc60b5c8308e2cb (by decide +kernel)))) (s 130 (k 7 9 19 0xe528e4f95211ed05007672b1c9f2913138830ace237013283908c566a87139170689c6a6d6a4d46a89a2480ce297a3f0b1d2d0aea21a2cd2864414296e44952e5c22190b77083547200998ec81b772c42c118368935b7b108f27dc8613149ded72a243710aa4ce6996d16210c6b2a7339993d068a5c3129a3f563ad09080d05822126631c0105771498135491e1522dbdc410c0bbf32982a893d0940653f5811e2fc94ebfc80cd55e6a5a8ed20de88f5d0220c211c0bf78654ce13ecb5c816946db6e9821c1d3a489002d1f8a4a208db6ce2eb78c2809cba2c6b95a6177001567de1314821f914ce34df50174a0a42c5e58d549988ce4d341bccb23d7aa84bf0108f45019d085025eec2ab9447b5bc52f862b70809e710140c65a0c124d068c4c006f14bca6cb81a4a6a3469629b0123d3d7a1ca94a605308899cd7a30c2cee34aedcbc354b051a514bd1a57b9e220c4fc52f334f833409871cdaf3d166b8441879de9a371b01c190820c009940c068864c2038850a0174593341b1411a00816ecd66f0a5562cb1ac1a8a35a82c6004e89092952ec9f0ecb (by decide +kernel)) (k 7 9 25 0x599a011f960009201572f5e51a88544c7e3d3f96398e246201010690d56cb816e5e38c3a2524155968b2087af87e480acd2e405ad2130c90e28e9b0396009f824a27a28deaf219c2c409009ab1cf521ca92502909ad493a51c8e449c5265072385abcb3e0849e48a02523e6144394696b6ca91c42db625707e5052dca529384d0159ea54319b0d0054506dee01e822a80548c960ae880b967c5506aa58200e364984e5a56147cd38290e6114a81f16b7ac9487e5db8141381064421481f052059861d55969c0a5a2679982610d55131831472828e14b81c4a5d1c8d481ab56c20390d655d93e3b7ecc07190016582419f8c382925740e9e8c5652608740c9c484a2d3025a20a026e7858d850cad069f18509a485a7095dadee20ca1576659b0030a15ad9fe2f3a3e28a4d18b0000914965c6da0448a256a4c5bd7337c0d1b00864d4214a66d11f7420b3e251ab7a92173e25200a2ca5042910052965723927a5bab51f02a2f70b4f522840daa1a4d3006315d35609c441c6a9489ae2f218f08298a2b9a24d9e2d372185437a73488313d684d47281fe1031192d108c20a06af22b09010627af78e5b8d03909a085054caacd0fce286588be042d86af486b3a62b44100cea4161fc59284ed5a7257149559d78bf53346174da923cd7ad45041b5c8261834a07b36a49559f35a1805a061ab0a4ae12da218b49e9492b29a97d4a5312b009c320a036a07a6925457e0076a0da158852504249baa87a05009639801795e73 (by decide +kernel)))) (s 134 (s 86 (k 7 9 27 0x6a5370ef59c9ac2410d1110dd2b447529c8937a0a34c1393dea48465159579c1a435e0ea0296161504d0982d1da5401f98af0952f58932866c50d097611176a9e1d0910b06558cd36e334d9053504ea40c2227546439ebf0a08cb0402a11742e6205e2a4d9812cb25789c6750d0a914adbcb5ddb1c83cabe2d1b382e66a49e62d92be2d75616d73388c8a844f0013868ce1468190a4a01ccf8e0420d3421a41a48cb0216490a25cbcca2a6d360806505845f992443ce63b4d864e66ed6706997bd5ad028024ccb540050d20f1cc3221c1396537486bc12d0c8010867075aa4b3d97eb00b4bc1130a426b925dd479126650cfca8e58140287635cca6099580db5da22b02c4a02182e942fa30bc1a2dac71682aca8890e22e73434c2866a134b2f366802190d204e59c7ac48518c6917219515284408b9578332b5d1948255357b1a64466cba001f3348d0a8820cd2649e217aa6a34990c907a0280892745415c5d33c5429ac2c4957f2ce5f8093479ca163d153d18992e5214c202c899d78d021043d6e02f0143a6e68b2f556a6b884864f07c306af513c5e2910f778a68568dcc99b78e459cc19ede668ff215e1cb4add9e0dd22e056a6aa0780ae18d46705112e52592d0b843720087c5a7484e7a08435e195102212679f04fa6a598b406410e84c2823640730484582857158cd1a3aae61701a0cdc4d9a58d6ae0f09a992d704943e8022b6c857959aa81a10cabdba354e0f20514380aef68d1448d2aa718119b925623 (by decide +kernel)) (s 90 (s 70 (k 7 9 24 0x76546f702291a97ca0852455b441a6eb2099356b7907a2ca89b21329ef9c8b8eda211df3e401e14b334d10e939a96afe512ca0604f90a02a250cd224f79f8d26fff71601216c5aa4860c5bcc1e1d28f2a60120130a59f26b8e307d3cffc2a16eea2fd1554025ad9641c0882812742d3acf79da4e804e12b89aa0fd5840442df3072054be0136b2ded960cee7ba4c5047cfa650902986d0a2f34ea62c205ad42e5c63aa620d186ae416230e9ca518c4744210e3696dc2b9d81214e90414c5d44374b91a94c3220e36853e989259f8f26cb18fe2759a733e89404742e21389a8288785158cd3a65496556b6a9c40dc58d4c4047cd0f33810874f12c41585d5549a0125864f121455e264b42cb6d11e6a9d5348221789aa30f088012f6d1550890492f6bb1da95711524ac117c2b9a5b8a9355442e2067899ac2326b9f054c34b854c30ac60cc54af93545ade674cf2046a2272747f9326901106858565ed3b3 (by decide +kernel)) (k 7 9 22 0x548b2494903450060129ed76ba81b81137669ca68498a743b19cdd03c8a755a189adaca2a0ceb0d4e5be32343151e097925baad6737995dbc017ab14d9864912eb09c8a7bc19ad5e35a01b2b1e62c0321263427106e4431502de216d47268815249d992508811202fc8e2628abd4b501249799ac92f00a86c59a500b0830da0a1e639e35ab690a060443c60406679428e4d012cd02ce10f69d9acd8a525f01b952e76804f28763c1913466bf90cce154500b2404306906225acd470084874b524a5ae60bc520a1f67a9476b428d29c5a23da140fa6c90520eac4eb0972d208aea1249793018e739b524430676980436883394535808e6d976886cdfe77c402499ac3688453ab552005251cc19823b4878e5bc921208a8663375887c5110ab658e14e4125b4db50f9014c209d0ec64bd8a425e6d090868dc63989b4cf1971698cdad620d3a0160c1b82e0f44bf2c0366002fc724083776637364938daee3b22682db00e685067cc0a68ccc6cd14f3232dd62d63720c0442200dd4829ae486d63cc76af1aa284701036809cb9c8370ae9ca6125c293dad520e24203ac15c06ee53ce640c88d99cd16b822ea464e668f06ed29e02e37127219ac1c857528e281ba3c4d524e5a99a356280c89813176dd365939729698422c858576a40eac299d5e3d66d164db832585cd645763a1a57099a96eb52404ecb3e1213 (by decide +kernel))) (s 88 (k 7 9 24 0x18d8a80490af40859b145fa0809c0521fc4c2282c5385288ea05202858e9d6f15c9477962011b441d8ae2626004149195cf3b274cd9638183c4c102b944f4442c1963e6a08bd6a1da50e32252ed68103269147c52016155094008a688b2c0560c2995c08562ea5800222966f8c57066b1cb0e30a51079913a9b6b9428cc783148eb8f62a49112d014d451476dd0a1f0977843e28479496f59ad41427c7cda824964975a7ccae27242fc0172cb1ce4e925c4a0af2a40ce6b1c60a231a7cae06995a217286827d26270bce2934e200cb5c8a59b044047f0a8a6110f167291017f56d70b50111a9cab92595349608da1a6cba483f9a9fe4175a573890b6a3a490062ec60b940415c5f92e57008440cd60b1c8748a4571b40a4889ca29a351a56cae22fda75a220ce87455a970551422019ccb68cd0242e6bf116db5b5dc908220d3b52231704b1924e844ea52f0e0a9145199729e2a2da01a340260df4494d0f6a806e65d4dde00ca9f323597c3a3cf16b92acafe006ad73d454a40208e984d1cc5b86729c2aa84496e749229dfc0135b164992960063c2b4b655a48c0c7badadce81cd600ae3994026814d1395040ad4c50e8858b711b97b538aa754cdeaaa3547392960d349a538a908877f23814db477e43bf815ccd66a13566b2c3a6c5e658380a21b251442e59942236d1a457c5ca4c8b689ff1bf176b78ba86934164970489a8429d8259ca42bdaec7c3 (by decide +kernel)) (s 92 (k 7 9 20 0xea8c0671c6aa97b74b596a74ed6888b0332099dbd78418b4994e9c170ec62904682c1e6c463468c82c1a233ecd14b726c39aa9d434b3911921404c5af35334e6b86435185c052035e375e034462579cd4b19a5b886f166e5036746651baf42c46b82a054563b5d8c9c2097221d3058e1d74a1e68a05942440e5af3d512f852dc82d1d17905d434fe31e634e80554ecf86a315221f089431124eb984a1ee7c22025e7342da37972441253159cf9b481cb28ca539ea025efa44f8822d721a3a10848d411d3ab7658d1982a59cfb2142163b89c87482044934e21c9062faa0969b845ce485e1b34948102e0b66b8ec1d119c570dd214b2ccb0c910d69389cb8c20d1b32b39a27f6ad38754e14273c1bac5221a35ccde430870323afacca4ab199016e978e3904a1a322db44340ca50660d09c624d19a64ebbe449990312b388329cb14bb0a920c832242ee4b15833240d4d28f68908211cd4a51a37a23a04b24451c737ca0dc63cef6eb7220a39256ed05418c4ac7985623 (by decide +kernel)) (s 80 (k 7 9 22 0x45da2baf8d5a832885b885c88126f981d4e04834daf876731ac5444e28de59754a50978746a8a3e380ac9b0288581403de6172f97eaa21a4d196d7c30c8511007291069e700846525c311daf801bc11c70a86127dbc9201e140216484e385a81496593964b8d4caec89062c42571cc79dad30e8c78b3329c0a6108f682a942887531e44844b85984a3d1ca4478061d26b6966a16d1771658f082909ca497471875006292106a218a892424cabc584886a1326032041909d68b35e06578e461d52dcbb90850b8193a8bf30aa71916d6b91123655098d305bbc5e154d248174637d21d45a268bc11caed7c322127a91e1ed42e42f369c0832c545821c390280a4a68a49e681e2568ce192d1d34869028c40543d8f9a0419615093ee9c4ac59b5673 (by decide +kernel)) (k 7 9 19 0x16a19ecd1248ab284bb28334446764031a214d69599765175716d603aaab1dc97024ea10943cf1244ebe53248554ca1a110471c59b9564f0b4354c0a273a20668a236a2849941484e1468c189d94412e051c166571157632481054941238c342b9bc14b2ab036d0a685d9ec98bb69972c87114e383dcd8756a8470554417c72c765030cba8579e4b2879a304735c3045bb8f1a6088688729c7585c45fa4b2986d684659cce90f022c445544eb778e4645f966b10d008888f4377c8332fde342e055a1f25f8a9084624d131425fa81b9542d12e4ba4b1576510972208e1314800b449f0e12a603c740872847bd72296089c3adc8b4317914e1c122c30a719634b347ba54165067a978946505f400e5e88db04e5d401d54465a119be628559d3166a3 (by decide +kernel))))))) (s 124 (k 7 9 27 0x35275671a0970a83912d48a21619004a810090ac9ada84d1f546c96e34b443468a92581086025e3885b45cc8110b213546c4e1d11097564816211d0f935b420cb0a52c9486d190f6b56505299b4a5cc6055581d3a43289f2a5e106b8a0af5320b2969902883b0ce7452729da53f8a8b0597c31e619f501a1a8c6ef3a9b55da895564c208d03ccd86350b4b2ba18a669446cf1a00699f4407a1b0298434b59d3b17699c59a53f521bade19444549a23dd37400e8ef916784422b748f36a89d6c6ac0115470af59da95229c96a8015acc68c9d441f0cf928a8e35052979cdd39567d0fcc1bcc2a35753960bbf3b12340106e1dfa46cb9b226b4765da6d8557d91894da721a4aaf814d188dd2cd909c1d5cadd6badf18defc4fc6e750d9a02b8ad67c3527ad269169e03d1e618f494564f2cb2f3b9a0cf946b72b86b43af1a58d055e5186a6585c2afa27a5a52519850c7057933de65a1168c69d2b4aad2e66857c580d1014d024b2dccd0aac3b2db09009e800d6a514754932c2b9dc9f60b2e319c495c5af4b0a91ee449a3c3d264894834423661fe9b42ccaf0fbf43a36554822bdfc172af194020b2c9b24fea0044d5851f33c9f30ac3900a58a2b348aad782d30b00b911e574b579d352c5aea22e1522fd4e571982c68088701e8c9122993d79e43a8acac27a82604a5a66282804b4b1546a0af39c93 (by decide +kernel)) (s 129 (s 140 (k 7 9 22 0x286c54d21ca011c86504e01079c2af172a5d4d226e51dc87472b2e1b35c1980dd8c970741a7221bd7f9ca1e617bca96f1f9445618b6406015b6606f1e8e309b85e0b05421ee45acb4a0a2808acaabda0c2a7e54b24d5216969c7a72593f26409992679547dc08146e632d8b426e6b7195982d882686c9e051cbc546d016c8a0af5999106bd3a94c4259b7411b500c9b9f2a1bac0213e006e50265318708080a58563cf878e31c053d3979539eb3b2291f373646e291ef8e088708340c2e592d76f388980373b658edc1a0adb294cac79c128cd6ed1f7358a507628f73ace0a967b855053a5114e0f181821ae72bc0d49ebc4cd387e543b33497229c8c8033db41c958e186b91bdc09710e6e31d38614b204cf461b741082061102e23993741a44e38d3911013048ac8b906185e1308f3852debf58a104cca0d14beb08856cd229a3a19ad0a8a2049d13c226a4f7d514f5e9488b4d28761479cc336ff8041b815ecd0446cd6152aa82929e0b4b92f5a434340556291cb026bb628b9a1c55290d201f321bb7c07ac6af1cdc3440b194a4722610d4b39c93 (by decide +kernel)) (s 147 (k 7 8 22 0x3b24394f2ce65ce13cd1680093020bbd7a338406f2a5a5ca182f16f86b006c9262d3249b8e437cf312e734c5ce1a4a68cf17a804357ace0d674ec90629b139c70a19113650b2680115986109b0140255ebcb28ab20d42dc6fa312629f13cb2ba687ac9285342619249a129e2d1cd835347a021d3d6779266de24821100780a7b2d729772b4d9c09a53d668f569a168fa3e09e651f9346000994cdf33cc0c344d1e8028c0693282800aaf5f8b5f114f4f4193d67b9f115a0cbe719439d51cba688a10997a0d04e04d47237448d8270099de7413056a960320358f3 (by decide +kernel)) (k 7 9 22 0xc7c097b283a16715579a3c091728494617350a298928fcd78a37aed69f10454702b2966a87666209960b142b6193355cbd008302452e6cecc061ace866b658c2c6711bf2c145146f5c34b874d2cab2063d0933004c32f50129c4c9ea17ef084a7b20250c2f1424cf924f729cd3ce85b6084277d4c565ee5e7305b6c33e91d3c612768012277c3d0588daad19a2af3483be122bc0f335a4048d962e6a0689169a2d4dcb9630c10d3901ebf5ad4aa3667181d119f64791403d1c0dd3d0ce1f3c1bb4bc4a02daa46f9cb1a2d524529c09e83daac52764868f07481a2970e95514a70270a105f97f1450924b425286790629e800f59d95e4829d7bf6daa582acd687258bdcd2f1044764c965f9e8c6733e5925249e0c89e0d762324ec1271c84488aac523a0d2370701f089047079a8c09acd401972510c45018835b9f24b4261430db54ac46fa14894851ad4f65a43351bd0026a41952ce67c92634c56e7316af0ace29ea4c3324e72b36c735243e1b311bd507b910829d804d1baadb676744160329289cf07cecc1e618787601781ba2eb1f0d9e0f4be5ecc082193c52d0ab1f2cb752ed729739ad4026631e779e2020d0bf0714092078616901eb41ab8041da699158f3721b2490348e0368d9432a869b2069b201d28200a5f2cf61cd388b401b11881a9d57b93a45007a35a1c934699ca8ad2fd6d987b0997c0b4d244a453658a486cf42a80103df44056251386ca6615eb3c4c532e6b0267140a27bd4a49a332597c3 (by decide +kernel)))) (s 139 (s 140 (k 7 9 24 0x1b9ae00cbc169d6b482cdb646222c89c010257772804066aa2753df84cdb3b7c70425329e27244002ca02269d8c26b6656cf758813316290edc25a785a5217e765514809853b5c280b4164a54b9c81019ed6ebcc714c0023e1ee5eb29498b89463cd59b981e2ce4c4e1cd878a29698a866c752020589c4a675dada2756516965807ae338631f02d4501269a676f560b0d91499c2565305882cb0f009e997ad0c373c01324810590a2cbadc40cd8a87c3154e18b64343548f3d880c39318dc4e03351eb345a8b76bf0148a36291c84fc46193e183b188efe0606a2828a42670b78450377afd46fb2c005f9c05047c4c48a00899411638aa192498e2f24362e251d2a852f398244c1ac1a721e3b010e053e1a0be0283cc468a7338e443f367729a070410ce1370a7145a181660010e113160d80a5e0b09c82861b1c816c12d0396705a45c79030a6f582dca5da14aa037766f0428202cd298244c261016949ce3941c59d563c72f02eb4f1d4c0474b3b488b41658e1244118d4052f6b467393260d1e7c229386b1b49b91ef5ac1e48d518d576c284168c598d1a65499c24e851a52840725da7df5839bac1c11ac3668ab3a844110b091bb71d2dcb2203e111cb4a7aa1673cae08d55943b1a9493 (by decide +kernel)) (k 7 9 25 0x252ecdbe408622197a81ef15e346e649d485aa1f99c800dca310f68efb5c2cbd69e139e0d0645352abd1eb01698c367ace0ab7b54634088a358ee6029b4752aa5f82f0a88967d2d322ce2b3b50c751f81c4661b42983543908e49e5729113475c4a2aa39670a37318e051c809da5d2b4026a4318f322958bda9d43105e48a90e5062d164e1c084aa4b7750156e5a35248acb6592070f410c936c9225324d7093a152824894ecf754d391b7cfb462d70f7a9bc129f52b9a186b34380f15f6766107058a372191298b96a2f606ce102f405880c251322249cad6eb618daf2bd6789862460500a465fe18684a407a25add1dd6929b40c95818b10181e635e0fd54f32012a8236d963f6297802b76b18644a5175351490a84d42fc048aea06620026544d216720297a21da81a2dba10522a09901ac7bf734a939c1e695520a4904ae3caa55033d0937c411008cd915accf8e3 (by decide +kernel))) (s 79 (k 7 9 24 0x18e640191038dc83b52f059a22290031556accee9cd3e8818e43505a21adb295e773a715a5048137384049a474020826bd157072522a81977d61052119a6586d00ce695916894a2710a890e0b63811e8e001a052aea6877232bb0890ee009c64abc0de632b52af06582264c219e6490442763926b6b8694e00673d09405c20211e002409a955c124733a74515b0d67d9aa2a2a49c8454e48137e14404c1874b2f528dd386b5859e6ce90a91c09e73126e52f2a9a5223324eb3b215bc3c82c0a0778a6a410091348cc4a8598c42d2eca49e0f2b01a64a1579ed22aaa171948dcc5d87a22e351071902f4c4a6d1308eec326a00a28ad8724284088fc41ccabe2b4290eb3874ea50c5a4ce003a2719adba48f660d021d2d88465b0c1a0419a0451b8c46c832123000744cf50314e4cc24a6e5094f2209a9190d086d62e061a01202119371f8c5680ca1d25274127500519015ae35d881464009e0c6b75762147001026e34221ed02213a9d716488e603868926e0a45f260139a0145d964be2a8d5298b91833680131728ebba942fc65c868ce0ad7a3f0a804a1d451f8dc695f4dea4a50602c418790d4a24201958f3 (by decide +kernel)) (s 74 (s 149 (k 7 9 20 0x3735575adb417d12a81d664ea8603a60a378d0ca2b21b65edbd702824b9d21ce8dd2fb3c7cc26a04a0a1b28270c68f511e5613249816866a96894ef82cf4e46bce1d18eb81c02d32f542f81ca667129386735b8545b92a1aee69012c874837115eb39559ab57c8ad68e15693156c7126fd3188c8e173de6dcaad380288ab638c4c3b4d9e52a7ecd75a38d06b9663a4cd2f9d416485e671540839dc85da0074c598309bcc602c023247098f400b98ad022302805848663354beca5019835cb53811174c9c8ecd125118a7b6d9c723a6074dc635ca56884c78d2f052a0c9d003c06d12953d9ea041a4006633a9becc66d3d593a11b407f471c27813166993ce50da5ac6fabc82132bb4d0a84fb6868f434432965ebba1cde25168a3255a0d11268a36919a96958f3 (by decide +kernel)) (k 7 9 21 0xc9573286a10b74af60d208ecda1a7075d6863399256bd583b009f3129dc522a1a955a0d2561c71996a1f7701c92674d2e95a9d525f380b74dc8ad4a4939ce0c9cc16fdad2b3e61c72cc93010e70e4bb12514b6a3995a3355b85d52400141aa219d8a395c89a8dd2b3a070d50f9ce06d760229145110f8c1a3a725d315a64da12502a7009a4ca024c401b2f9c3a2473a5a21d01130abca8af5988db63723814f621faa996d9800f532011c7bb4ea68296c6e576220d1c503207395411df68c9d80288e0291590d6e13e4042ebadfec9e5a5000ce5be5a76455ab4f638f92b7b1e1ce9920163d18e1d9944a7b49592c72d82b5290bda01294a13238a4022bf5320015a431814327b2b7473718d6ab6db2910509487c895c2760d2533a0e366696f0e091492b6b01958f3 (by decide +kernel))) (k 7 8 19 0xdc9959e352a95ba5f80420b901d43783412b1a111465b458a7ded3226602cf514026a901f01b8005885c9220b16b4af863ccf204a422f20654634ba0b099c110a1312b467635124cdc855a319b746044a702e542c5cdd316e9651500e1cd50ca6d9e0e2337bb0a9a80a84333c06a406c57cc01c324e564cf59a25dd84d329854496001ee142a2623400457adcf9f46c810d48941d45695e73 (by decide +kernel))))))))) (s 95 (s 134 (s 136 (s 86 (k 7 9 23 0xd5cbd6835a20a16ebd86279c49aa25e20d0e94023857a426b455a845a413a0e3c59a46f88d78282a906acac66986ab3bb145d15634ff25dc85918da2bff304da5a7006a12570d5a043d7c9b3c8c10460ab35a62090435cf385b2da304208e868b88312e15a00d120e360907811aad41e5c87fe2084f5ca1810bd5da4197b81216e9012512103d70208688cc5ab6b0904e665e24e1b943b18cd110522a9e34510cd72ee379f991e0a853ac705e4e000d2b1eebd4504ace518a973459ab514e462e68b86450338229632af26634a76525010b7b6bab81f89f0d32f702565d582606e4e17f855a16894252320991a5a6515017f928fc831451451fd60cd75ea2f2c79ab523af340ecca8c91241a08fe1f9c4e81a505a7788b995e100d623f9a832a800fcb (by decide +kernel)) (s 74 (k 7 9 21 0x3f38bba8d5c28d56502782966593520b3612d5a350c6c9a662e5af6f8c93c30d50068d6c73f18df4030d96f658390354720604ba50b35687409a85f8d578fe215473c62607db4a84fa02176a5423d03ab11c2b4ebf8ae8a9b58cd32210cf59322843d08b9bbcf5cc2a1d1d32e683f6d9e40d5e286990a373d68d18f03cd02d349a471bcd504e4b2e229d0239c13719ad93d91c0ae935aa0a382319b1cf1b26e919947cdac1506c913c700979034afd6ef18a09eb7c6d4823907752104e28e20ca6a59b218bc743920c908054467f36bb21a61902a3811880482a4cd11d97aaad8608d8a6b5e7ac95150a218df034d8a18559ed42f1fc69a0392a034b5465141710f65e0110fabfcead5e1541119d5ed2260a904426c482190332c150c1c1e6c88405a1fb2f2fd0525a85e6d357927b1452cbe9b03f8637a92a03872634dafeb35a5dc0f3a491559e64d736a2dad4e4de6ead7380e33ce5244718282dbec81994d191b6f54869b03329e62359a20c152d00f2dad457fd192088af5c7168e30a682ebae4918388f36ff47241d682cb79b83a08b473a520dac4b (by decide +kernel)) (k 7 9 24 0x2d6e86a92dac50211cdf058bb463af2a80048a9caaf65700b7bed150326b45be78ebdabe853ab881c9012a0988a979fd799ebca83444b02a01030d95c6a5e680c804c66a1786233f292c06f449420320df014675b2804179e802fad130427022dc41d834fa2ad999a990f6921a32d8af8409afc623a685e78a9cf0141e5160cfaf1589c517dfcc8e5ab700654960cdf28236d1272e045fbf99a9571ae2e45908e6b047b151d82734817d6342acc6fd7a5780c1e116a2f791c45bbcb2f432d02aa126a7035fa6c8af9a62061500703e266a25451c621a78f4af068026b4488622ae86034080a74824d0f2ff188240ec89ad4408ca24900c22551191a8f69f289a942cb70501c4f342d810dcaa3cde0ac32a31bbc42fc481dab571aed43cf20094c216783471fd473f188d02b4d20a8ec5a60363a9e5d9b822c85e380c7ab7ebd274d80d6ab7c21510c572015650c8825803554af46936b8d4f61e6eb038da8d6c116e92f23aa21ad66b02a154cda2e090b3cbb2e90b89d2b428d2cca8940329b1c02623518291e22c240461c4053a0202f05ee7572ca8826d9097439325a3d8d431a06a50432a365a9d4426b880304ed052c9f46200846b65c4c94c2176a4104253404a1791cb220c0ce060a83c4021ec43c03521342001530a887897640b6baff172e7350109471001311c26239b4691ed09a3ecbc847b5d58227fd3c0081be7ca29ab65d061fd70916b20a4c05368443d56436511c7e5c084b760264388aeb40a170bf08c26d5900a4beb2adeb (by decide +kernel)))) (s 96 (s 118 (k 7 8 20 0x758af35db479bccd8fc920678a20229ca9f3b4553435d4b7582da9240c66cd15037921b3400ed2e194a9c55461380ce080e34ea61001669e14b92796f9e2ea06ec46c03b05281b40432c06b07e58dbcf8bca17b502a8554cea8d88445738326d0c14c326b42826e344d80ce5be3f6714249b05268d834fc71c10a5069c52f2cd5f841a184d8a83c02f0c06938a46588c06d5493896e046421a6d96d181386c2ef4485a0a5a65f4c0999ac09c2e6f9320a7ea6cd896bc56a403c7a32c09c800c7e1b0c6335efda39ae0d8b515831e1660a28b9eac54d1c053027c3 (by decide +kernel)) (s 142 (k 7 7 18 0x1735498432154a8b4a35a346a1970d96513500ca9468b78724a59bcc372980389c192529cf33585ea8285c31acf049169b8dc3dcdc3a8c8b866faa402c9516a790451ff084d09f343851061a90cdf90a218b874aec2adeb11a39b0027cb00e651a6dc124c6b (by decide +kernel)) (s 124 (k 6 8 21 0xe1be4921a6e09224476a21a865bc1cd04ca627600920a64a20f905e4e2d132425b5d9c9409829081af0396212e10045836a153d6090ae05157581b9e25b9978dc0dcf085ce5b95d8e9390c11ed1170df3004a08c36bc11601a0124e97c8f8a324990842b5fd9e49415fc524e1a21b30c92a278f2d4a48031e41136a910625c5c061523e20715392e410aa4b20e9528e2925226d0c11ccd30d5ff6e0c77bc441a09241fd0c26c39945aed0bb581e006f59e6a6d8e18a3b82368b920d6e3 (by decide +kernel)) (k 7 9 27 0x24b117ee3995959d4224a721354f189d944b3a87ac9aec428226cd4b3ad70c8ac90779625bfa8084b055a32ad0b991555ab56b2a929c2d26db3eb2680683bceb20989a8a6b7206ef2bb6d58d674b0caa155304bc79007ad0764e866b679a110e4c30122fcf5de528f904126a28e140a58349e3062b3913d10d061128dd855a24a730a641289c4d4b8d79ac92278141efd9ca8090a59c18c4f5ba4aa7851a2934a39a1150c134c0a2d0d2499a732c5692e25311f340dccf239a8787235368c49241b3b506350bf3dec5b404d9628ca48a7617bcc87e66d189045f0f0679a10c9bc48cb89c0d0006080cc12298a4b98254790d4194963062927651109a8abf52a088af55a8a42fe51734e1d2dd7c19c2dfe710842e3813d506790d7638c9ab171051a9808a860409aece195096cde64100bd09a2a9211a93d69ce17c939b5d7c50110833e4250108463424f511e10ec02f4c81250a029d149c0183305e3e6a8884c4340ccd30a4550ecfc3629d4062451d6a40ed3349cf2012190a8524c5c43424d49a5501988ec949ebb560e79ae2ccb9d84d08d38d34098928d14215762d7929a6d7db648c94b800354a12d5e595c908c568208a4b7429a09485a62cd3245ca63f3aa2be18f3 (by decide +kernel))))) (s 86 (k 7 9 25 0x46de2f42f9a595d28960590d60c970801c7d10d2e482271832be0819702454592a121acb9c4d4b56f90090d543419a4ab8be53d6ad2ac1a9256672bca8a86e9c6690949717bafa0250c0a948dbdacd5128f2a1973223e66af4d49582f35400b9c8b26552a6117792ab3e79aa6c92baf52ad4b2e0d7a39cb90195514c6a490110fad02504845ce4566c6853f123a8c655c1203a4a375592e7c082a52deb6c80cd2014ad25babb28fa486177aea79ec31e56452b74a79b3a99580886b4269b52afb59343502ed60d2ae58e308b5c02dc92a95834866b820ff9601c98cf4211a8b9da7744ab8c1881acdb82b9317cb81c74a9570ab77baa156d17e4282926a2005b048a59c017ee188d05cc6aabf5eaf1e4045ff2a9210c336d321a2e498150d644a5a33 (by decide +kernel)) (s 141 (k 7 9 21 0xf4c33865490834fd2e741173c39d6808c3d6cc325085cd2a3c18658e7e5e9a17464345abefa8f0e31e7e9b3c91461513bd6a0d8caa3860a348a50c8a38b58359b43d340470de3d74445a375aec29c34fab3dc38daa01d26c7005d6c4641371bbd70fa0678f2468e4f0d4eab056dbd5c2786cb61047352d9787d7950d169fbd414fa76d86852e3f089ee20f2ecb49b556403c613d880d31c2e2071d1367a818d4c463cc1469ea8296ad9e70c104e47a96621059097ab49b08d01dd5f0c8ebd52022f4950430ca5d5974b54416460cbc86844a598d1143d1cd7895000e789e4bcc7c62c72d4ac71e84bc9c59689c6fe47235351c0799ab502be1141b16b072b44e46a2570f19108d11bc4747ac031701a197d32b800c0a8095a2a713d6a465c2cb75a25a6a383a72419817bd958cc947106b22427db47882c8486b839d66d15aeb202e94e8d4c8847ab46f2a14d62e167850e8f5a91168e07c9506c2dd54baa21895b3e28d9f5c24d94452d270dc221a739a283d17aa5d08e199029b73ab4c14ea1d268549e032ce44fc51634e9679615199e0f76bd5a6ba6af7dbef52661916d60c5f799457763306983b9e9d75ab271e8cd34c2cc5685a367d6e198839591b65a012cab (by decide +kernel)) (k 7 9 26 0x729b4eb8e5c31b4426c0ce6acfbca24295d2365c7e796425f13311b6c7facae1d04a55c85cb9d935c8bcd66d471d8d31e9784269499b9c01a8ea55ef8e086ae5a03fa718e688187df19e3308ad4c79dad7bcaa6b284db8825e1a804f97bcc99934346202de7f40df86d5641896d14d1e5eb52d3998d06f4c20c4da69ef39b4ce2654cc3a53f5cec49425eb3066a620b871016893518e0f5eb3068f55c4135279a0a806d8628600c0f474f8551374ab59a332db2c662d6104715110f202e09a617066d821d1513c9eb1a5e6c9679828df58e56b76896a5c265ce5463dd73450cc27d088e351918822206fe46c509ccb3f48b84ca2e01082242a2067e1d6880c71eb1a717d432c664a10992d865d02d3088c015f7f252e8b470921457b78a8f13b12d6828df5b2fd19551b147e514a5bb5ebf42392d51a633c5df7c392b965bab28e35a02d1a968cf15a36eab6b8b453fda5155912294651f484f1d18ad91d65954d42434e200e08a1bf330146e2765b0d22cea8cc86c37a2310032519d31c88b25a703dd15c6d60467b34059213d5372e0841e2b4a04b55bf474c19ca8138f216df28236312334e26d3a58fd8ac8e142d592131219ae7f21232fdbe5f4c1aa6902f3d1a970334a26109a3156b31ab42053ec8d345c4c69b0d708c28d8c57d1889e42c4dc08cf41d3c5ca8a40c2cbaafad86f1766689e59553a8852c969d33a9cb310665fad3a708008d2818696d2d62595635d0 (by decide +kernel)))))) (s 122 (s 124 (k 7 9 25 0x299e284b003796ad98c5ab2d2a53c3ab2d1c2eb32ddb604719125a1562063d66302b085128f2f93e595e6ba339294f8b059f45156d82cae77bd2883964d0f582a9ea345ce44241931a18aa8f78d082f11944a159e599602ac6b14d83a7a22b229b4579b09cd7874430107d8db2310425f2d361138a08e9798c0af14ba1aac970c15654b5fe8b4a3351a15f06292a684a6e335aed63d1e00be6f199d2952129431ebd20ae3445823294f4312d72a0b6c70d6a381aa8d3065179b50148ce74242a15e28d44a595032520052566e68b3a71e11169832b2d1de4e9785ba2bbcc16eb2463146829e5028b46024a8c5c4e343d6f973e0d06006b5dd5ab08194c9ae716c9967109e0511868718eda212308b68a8834e300d5a8cc9b4de224d0adcf4ee1906958856a55c4ecf098a4c8ac42719822a501d8da65535e7595c7a2564d08bb835aa258d0c52e9231e94a85110cf2f931971a9eb4918e361dcd463800645634d9a2b288855214694504dd8c324bd7d0434a82b086916038b5acd6806a63b4733d17743e2f61006886b0c3b9203563b78fba7a52806384bbe043c8f45ea50068b2c0c7893adc76aac92a220258051c93 (by decide +kernel)) (k 7 9 24 0x513c8a0f1429f58af288bc8abb2004b541d0a3013a0eadc23c043c0e152d049e84577aad2261833c8bf4de9479006c52252c68b41304de38c09c4447495614664c1225539935044a32710131203807b5088bf3248abc919b2dba9a601dc69a845e54934556a9e44f410a3440da914a3481d328894f801dcb3178d662c8ab4409a24438a196404052022d590af9430ea2a00a78f700288a31e7050a1c52c404dfe50038a5098ac88468ccd3a33064eb33501c8abc74a22d34a2185cc38348dc16c8080403ca97061ccd22101b98f91168cd26a001a311c93aade6c728845f07be0516459d1a38aa5a3389af44468f4c1d655543d2ea0b1025b8551027e0d4cf3b8f4844b0a5960418462d59fb5396437845d6e0c0732ae73447a0de5505a454de1128c52a0e669d1679e81dd470cb6a9411eb4077218a50a0848aac81ba721bec9c465334c95350f956152f2a85442d1b8f1407038c8d61f4bd6c109229d54c4b2d701cf874106c936112a8578021037904c3e8c16ef722531551b3c2ee00a868a32928c089928dc203035b80d854d48697591233927fb60976c968ea6a158a1a08afb55249c9c6715876724c961c130b91ec1a3244a3978a64e8d2b64c0ca849b39354724a24a5d1523248adaa229302a51154f10a48d9048cd560ab755108d35ba090847a371da94f64ac2920e8a490973b90a75108f295149233628055a00664dab (by decide +kernel))) (s 128 (s 94 (k 7 9 19 0x19718ea7cfac171253a280ca23b06907d4620bc00c1249ba936e57e2084609706780961f1d7d8e5f4869604b8a462014cf012c820e0931084480e2621123eadcb04f8a60120062b16fcaea0c98fe70ea7521c43eb101cdcb16b7217564d783e6c9621db27cd7d7e05488c9f2dc98cd1c105504660c808048c6855b257934ac7a6922d066c37f805e445a3b6a1200a53088ac6212c6b91b237c7f3620e6b79e7e8c83bcd5118801d364e0127513fc0f00ac67cc130489a0583060f149e1cb951214b9148e335b27f166b91e6a825fcc667c27d9e49f0d06a57f9b930201a45d285579aa6e412119ad572a0e350498b9e60970f4d2224d0d3978724162906723818a78494660f1a25319545e70e2cd409c6502ed12f272f0e482e47195e410f98aa0aa862f159c136c8cf995c93 (by decide +kernel)) (k 7 9 20 0x4e41894c66e548e4919863ce7c8853c81aa9918010278e5d4d1bd3275e5959672b80cc9badaa62fbf880937c71e6a12bb69e06858f965f03021187064f870a55209507d0c81c4acae237cf0e204a01a419b9831184db3d1cee6f32ba97fac7982c454026573a8272d72642aa4f140f268549c648f0c571dee48f194db986d8ade15241b33bfe9098ed3c873839900921d2241c0637782f26f0d884dab87ab3b7c61d8e940b2c2bf88e9ad200e77dd2a4a6bd5409f9f5bcdc609071f9c4b5cad8e823221340359f1930fd30d46f88aea49e1f372ee6bcd8e7d6e358b87de54426ea23871723d1bd699f021331cf16db789ac4813a038e116b53653e49ccb8806946221f7cd3ab51092823b1a9faf2291b960123c5a8eee43262e10b60befb003918704680212c42629e62f0e54ef1e31096f5a136a81e67292883e87bb29d31922c7309a1222da31ac2698d022506b29eac6b36041301a59f5305a1eb4268014690721240a67b2089261aab17f5cd5666aef208a817922d1cde38c0356e5b33a52a2af06e25312afc96bc6135012d82b5d0069799555d26484ff6013931fc65450e4017e41813062325607caad382f7ab18650d39694fc912c3d6a728c341e7957f5d2529a7cac576e0201120c086a441a40960de4159f5a0a8d7e834baf49cb6aeb27c91a2d758d5bad3f2bf4e9fa0c90c3a01aab969f04e0091e78071c8eff4f0d2cc88ae4d5a3118b237ac33aae791aacb7c25fd0130c028d7a7e00d2f0ac2afab1c40096b6a02cd1585595231ad09c93 (by decide +kernel))) (s 140 (s 86 (k 7 7 18 0x1daf7bf32bd905f98007c323c5727f5fa9f0c2071a3c743491448963525511dd4942a503aae808335cb02cb25c03f6aea09e524545004c2772ce7cd19ded903587ee552ad523322c32941abafb648b70abf5c4ac151a2b258ec43c6b856e105668cf98a2575d072dab (by decide +kernel)) (k 7 9 21 0x197c8459d95c28c7b966b825c4b4bc227ae95e821c14e8e550f73a3334cfd7cd6a714c7afd2a31eeccd1a488f7224a69b5455e04f0e7c1d462c232b92ebca38202995967e9680bd2d08cc6b8c8128d8c837e0228ba63df09f259c8aab829694058bef963810d4ccc96d109c8b92d5a8c79eaa802e0f444dc5a7a0f7b3d0474c060f9a325ae08961451290f7ae59e36411d0b3b403efa2d07cc8919c0ef690da6e05026808ad06c7ae0999e42a4d9effcf5f00047344508666a236c030e100045714780b0dc85b20d7a1eb49a9b4182301fc3101824d3102e9858d19a2c14871540053a39010456812667b9b0a3727f59cd72f5dfebd040a3c802c000a385700b8065e6b25128fc0fc503ccd9cb6cbe7dd69436979230875bd6134d487d66032e18681181a330560414082a1d126f5f00458cc20667a3c66aa72053589eb5da84a7ba3e0a742138de807133309a7c8546eabc2a3d62bf4444579a3666c36adcb14c562b7009cb5a35424e50024e4476b5df62925221d484f44d07c71c956512cf312902813ca6acc70e1223cbcb7c2e47a4a164988067c2fdc581db5c945271e2409b5ea35a14a801eb34015598560a679c008220383e3d65006afd56b7506372021192d6d385a0d2875a003f1d8c79993 (by decide +kernel))) (s 137 (s 124 (k 7 9 21 0x5db074a6558d66ef455a33737594d40200844a8504c1b37d5b45756c4a68cd6ad2333662a14aad2527b97a57666fa156bb68a2de6d5d584666a8cb3bd3050526e59911a220f43dcd9a0a932f34d6b73b0f5f4e34839a3352e17aac77f082738bc80b47de0154cbc94b320f247a745a6ba5cbb3e8825305fa203cd47aa40494e03eb6836fde844304168deb5db941cc615f236d8e40177838f4e424e140f196db1c0f089bd0f241088bc84a8b81f131acd7ebaa030f2411eb0e94a205bd4c30f3ca2456839a2f4e1cb467c4352a5e7de44ba31b81bee48ecbbf400c8a504acc12d23395f52e685d4e4f581052468c12145bda8e08b17b8558183891e970aa7eaba05b6dcb805a255e193c56bad9972df38c32d4e161854d5c0985678ad738e4635c93 (by decide +kernel)) (k 7 9 21 0x92c13374992ace98292aa8f21a393960de0810cbef4e4b3caf75763a0e68cd5684d56332e981939391f7d011af5279001c4dcb325af537272f4422cd57a0d8359931325e08144a50d1f7c2f53d15509268e26e58177902517def9eae26840c12c96291834a4e281642922db1d39659d0f4701ce9bc3a929fc3581b05a95f184d52ecc0a60e848d18aa82e9cbb88a1ac14d598c1c39319bfc0102478dcbfae9728f4ea066568a2251964372492809d3d00f0dc4a756e586dfe0079a24e06b81f1344d00064c799e666d1781ac4a0250327504d452391c86a400926459ed5281750460ab8ca63d736495beb054dc718dff4f4b70d847706492f140c1491ff9b582e9788187346e14450bf9496da940a70385450b4a49292b1ce2b000664e80f385fa8551b06e5d68d14a233e828bcd047720776e5d0a4286c3cb0bafa370521cecf49a27139e6e372dab (by decide +kernel))) (s 86 (k 7 8 20 0x86a1d33747dc69a588d2af252a292e27d0df1788dc230d5aa2e635c421f45901e3cbd2d19e3f42a920120f8048650f1a9f0295ae6cbdde3175ae8a82e05832a9023e5b2445c69a541abd522f44e42a561f389dcdf0ac023f17204726400a41f0d56bd83e482245278a3d2facd646278992957530118d3cb72d93878bda83b7035208f8e591566ce450400eb355db75881a30faf1a5ba78f820e78720d247591a63289af3af1d5a4d4229035a13 (by decide +kernel)) (s 146 (k 7 9 24 0x3b7cbcfc5eb8422f659ab3a73c8a1013c5e7502d62d1827e5f4e7a0c660def59b5c8240c58421be37a79b056580013a8b4c1b500b56cb5822d812bbd1000211c06010122beb73d9992e3028831f2b3f8d98a366f5e49efbabcda02a6492d78e5f10331cbfacc9f35cbe6df2c6073aae32a4b25f1820c6191ab1e7c913af2c2d36aeab8cc73d280460a4aa04342065675550e7e91032be0100372c70145473eb32527f92c2bcc8c00bcbf186d6e052eab9a563801e62b65ae01763d82d921c8af2eabc13b6b80460eac38b071c22e6b1c7a293f388830027d634323568cfd580052fbd286446fb91e2b08947396003cf0da64deb426a351200a758e5a1707ba06a6ca05d51b20a2926b712803558b88533f3012611830c6cb040170675681cb3510ac5123488b911069b5456510888517964a84224eeac0619655f13 (by decide +kernel)) (k 7 9 24 0xf4a37e23f38281a6d5d35f1c4045793ef396084d01118df1c5d29392aee9821069a58136dd27a50ea33008cb83ad701621d49377729d47b3f0b4813662f2dbbe019d452c26b32db603e073c557358f391baa5289e882b184323874846ad5c174ac019cd0a551d2b369d34cb3de33aed35c9d522e3e028053d6fd20bed48f1ad355927a1099b657650055c4e1022fa434f661ff99d17239c381b81424fd63456306ad9789ab69076374d9143de04596afe193512b9168e007a6dad40055813379e1d58df82a85ee9a80919a2528dc65ab4f240748996d4c87a48f6947720f475e46232fa2d10354b007c4cd9fa698d4f7db61a79551922d01146cb6ca3b5a6c29ca178b5d04535013331ca3344d1007d01371948e01b9045e4b04757c4c09b96996e2111b92f959e18d48452faa04c79993 (by decide +kernel))))))))) (s 122 (s 83 (s 121 (k 7 8 21 0x55a1c16fd216228c8be0b34ff388791c4e309222b8a1e2a2f90c1ee9c7bcc8aa498338692a3263b4c92cea31949ad2be50e08d9e3b184d7a40a4d0135094a8290eb079c7984dc3c1ef515a708847934a9dc0a3728b471197361073e91932628c68e1ea4c111cd6a714a189eb3dba1c1b0d69979ad0a0c9f885c4c4f4b7f0bcda42c36457e5a13a7ef0add8760f4734c9a099820fc6310f12b15aa12f42231a98346313944527ad216bb455272983cd04538dab (by decide +kernel)) (s 106 (k 7 8 23 0x18bd4e46cb1055b31883c188ad804d10c4a159959d2d41bb170c8501bf3248796239b30968f058c5ab17214cc9be8829548ef6047244270cd6cd099858c3a231c5a5729844c406e74aa66217e7920a9b198ec0bcc4564b679e8a5b9c05e821f85a14132c190e9c56b15ad18b155074a0d923cccc4695fcd62562ed10d441b0d42d03fde05b9008d596c3a4170a95a0c665c299018aee605ae0818999285da644e70b1e8aca841c208475911c4650109b8db6a72cfa1942985029fbe0c23149019339b34ae5553009e8626ac8cc0549d15557cd71d1288beb324ac72305a7831993e084d16a096624ca092acfa08832c079c919311c93cb (by decide +kernel)) (k 7 9 22 0xf3398610646110e881ef96713609e884b6206a7bcc819eabdec5e85660159a5921008ac66154938506477848139259682ca7342ad4572765b079ee968b5a2c987248a4ae132434c553344d3507bbd654e3a9b54273162484cd16a133261a4c508b0c790116e9f885d8ec57c828a6a2022131eb5649009e58d7413257a1e48c203d02dc15462d90119d92ac02a55317aa294e6c73cd5bbeb7a85a92011d90f3a0d9b6208154b5a395b640312a15d87ad520afe39e595af14df62a8231e66c4cd0e1344a9bc563503de0a8a491484f15ad1829884a0fa9142f6ca00c8ae058750a11440658ca28a03cf0644f2856cbc0625a7140db1956c70833147c2b2aa0a22a0ca06e15d4aca56ca297d82b0657a060a96328cf4513c1e7a2151156cd1744cd2b153035948734ab079e87a2e68393affe5509f1d25132d7582dc80478943d598c81b347a1d116b2a2d054f96d0bae288b547010999699a2625b0c467a86c820a405124aa62f6c308cd56d735328c5ab92b7e54f0e78e4520aa30c4c79c2e0923172aaab618d188dc55a84d3301978d8bb8d06e09e151190c2a7a1d353a975f34a8c91924e3d144a2aa2bacca9568ba0a663427e5993 (by decide +kernel)))) (s 77 (s 134 (k 7 8 20 0x2ad22f3a5410920e4f541556e080173cc9401e6d7a01dbfc59f18216e11e880094ac66527106062e879de281257ca5818cac85508d35a55977419140a5f259e4b08c308054a40402467e524e730b140f14752aa30f37c177c240719cd0649b103cad6fd0c65684c09d446f9cc2001bfca628a1c4b4c498a021724eb2423870997a96d6d9a24f14531c7143cd94a986175493c80afbaa0b98219e574548169c568d95c21188aa19258c5bf6933e22bca5c955a6da76e0c2ef95e0c6cb5c082ee0482f184418f116c0d19993 (by decide +kernel)) (k 7 9 21 0x2b78596baeaabc220f7e29ac19cf280be0df0e4add93499d4b2e932e9b01e70515a595434614d9a3268ad354502a705a5d3ce270f6ae4994028838755d173a20f339b0079b7a33a4a92c721dc9d43c824e6566b544d75064d854b23a458a683ccc981082324ce6faab0e809d1c6d2b3aa863ccaa968940c79ce134466250c9438411b2e992479cc02ea119f8ec62469553a272ebc929199c5a60d56aaf56846794924b6a40d0e330eb891b95131dbc9456ab1405e73d4089cd0c2ea06f979caacb9d104d3a6d33183b774f90f7d22a71b114de0e0eb45131331385535d4c3c80b2db15f8f06951d34a06c9684d4600455bc0a93983538d961954d78f00162376a4a2bcac473946350ab2b3915742ca251a35a0e8d93918d00a7330898695e28524445ceb49e964a575c93518acb6885894ca9419f2a888f8e084bca28f375d654627ca2ac9a2cb08489feb42a14e6135d64a902c78926b5b2d4af44461545796e419aadc22a06511407185d783648237199364e9251a94562288820c68baf24badca242c6232b4cf8d021b83cbac0a0c99eda3f010ba719562d13a1a13 (by decide +kernel))) (s 86 (s 124 (k 7 8 26 0x54b170e71630b3e038098ec232733cc67007c7c58585457295ad15156ac8c5f8b1904c3825c01b2debb5760519d299651844a554a0c8550bd3eda0e30a99a340a80b5a1783d5a56e62772985cfa070bfee722c62ad1a62e95761a5505198b5953b329a8c6210e96e86205663bae72534cbd00e10665de5c29dab0a91944c9b2686aba6219118fcde62d28fe51996209e94a82dca705746412cd285c37ae86e9f8376f53d9a535759eb85310a685410e4a212e862f5300d18cb2d931d308b0531c02b4a6c3e5aec62f6fb196d982d0b2d8f4220e79ee9ab92145aaad292a5dc59a5ca8b2ea0ba4a51c82cce310c60e72c304a22d570f0b06e969e86b6cda7c30da8b429319cc93590e6e460a31622b13c1e0dea2538180af2b (by decide +kernel)) (k 7 9 24 0x124bbcf20929078b2613021e41446e934d880bbf8b261008292b476933f8c2050160ca998592a0a12d524399b7a8cef59e66f24a89498133ddb643574eaba602455aa4815f944447929ebd9a4129d2864131e1159d425b5a8078b85d30ba1b84120e30c56f24681c0a18f0883d708e34c9896538da802b088df430122a6a2eb55ac4ee293d609505194999956670868ccb512eef7278924a6ecdab81401237ab0a9747b6282b5524e1352e9ec3077a52177454f2ce7c11ea020e11e6889e42fd75c02f92a1937489642c451a0a5909457b7e15d30767915743580ed2a317b66f159592a530c7744ad94099cde5d02b030e1edfe48cdf68509791b705ac2081429b176ad48568cee864b27aeb23405ba4c30bcf367992878d29d2df05dc830d43180510764ad86dcc0e66a7ac088df94587555d5845593159e5894656d8a3665355998dbf39a50c9c9e0c2ef92c56862ab1a6256d4439a4a6950f2bb19ed52c3e69985454f2fe1242bca05bfc738229c177e045fc0a313262ad0a6601325a04548cba35387967342d282a04b2165155723c642a8e4cd5e6e14459cd4230a90be00b488c8e0291be87ad485598558a8c8181aaa8290bbafc896a110e80e287925382c9693148a919c156bd7cacce24a6db438ec2dd4168799a862519940b9815d6ab438e77621524480baaf2d86a36a9a9320439a1a0ef334c1297525d4abc5f926507d183561cdb2d4f4aa0e2aa57be3d381d313394299cd6ad507307a415e5623 (by decide +kernel))) (s 92 (s 121 (k 7 7 19 0x1aa42d981abb855a95ad52dd29daa7d765a6a16257e4ecfce2447b1a62535e2c24c730bbabd198844b6c652a9932c8874c6a38c1d13c896a826708bd29c2d0159944f27a69caad6a0badbe44bad983ce9b4491905d108e2116d9307969095071b24496b619a700b33864aa12a1b463 (by decide +kernel)) (k 7 9 22 0x106df6122db6595ea998c55b4b851958a31e799f222b2123a1465183d550c43de0848b36394532881593341abc5044565955330e83c2deb8c1e508fd74b882f820a52d52f605209c357697a63b408768314b4251c4234669b70f61646b54a6bda5e5a8d0b7f26261630ca909283a814f43abe3d63444242351b0c700b80399466261ecae10f8608d463de684970626b32a4c114e0c0f35584b171303acac2be5ca6ae0bcb54b804604b267aab4148a45b2672e30a302c50c4d19993a1c176d52ad52014d10b23d50c022362b8216340e2d0b3708b6941841c3005c732f80535e439b8296ac1650f194d9a6665e8a34c794b4c88cdbd16888199e34ae73c321a1c8216615fedea3bcc82cf633079b7f08a12ec69921c10ff2b3e162943c0a126658baf2886a2d40d4e061c61769417c43ca9e5c059c270886a5aacd11db6daec200d12ea7104f32c38db75a895daf9e3b1d0d89aa9904928194a810b2b0f820a9a52d5942d413156cb3cacc985c70c01518ac2e352c6b35191507971d9dd6aae33244258b78705ce58940799597086d5f8db0ac5e5130bc892c40a56794e48ed54199e342e9714a72506acb29dd7883ca2929c8c4e924c4a2015e56d94a401425eab90482958c362d32a487ea99a5c62ea404430608041485b8f5a1c4bdc8ac16456643844838c8738470668702baa6b459a6422532811555285685b882e3384c405c4854bb5c4e02b1e30c688b71234aae1dfa892d4b18f1882bc321b0ccf0c6292b1a83ba0d5a1b9108781590d2eff402f2b11e73 (by decide +kernel))) (s 106 (k 7 8 20 0xb50a120e287da241503166500dc262e1cba213c9d990d6256d6ac24a1cd041e65206c1405654d58c3214e5e6624c0d6b573524c582a505650d046ca0b14d209621fa03915c0618a50b79640604189d66d240196b989930392c12d72d422356ca4dd4311a92c520f20200ac0b934a4ce490995c73b596333e4b1ed5614102631da8822886c5eb92a6134ccba1a1774a6260c525e346ac4b66c11ab425f6386881a815a16cb2534c2cf02e9a0c76ac2b25ce0ab28168cc4acc65743 (by decide +kernel)) (k 7 9 22 0x6db949b48f1026724a0968edbe0909c79c959025693964a492266cab5a3f2a4e8f3cc10426f5ab06809d0844a6c9f265289b913ad0976871ad6e6ceb425ed6496635eb405548479ab484f2516892021a639aa71be649e8ccd060084b55b7555e5ca57894e14b14b04cb24a6225b161971c1af425d7089e4c0a8a8e785593094f2c399578ca6d5efe02c8e4178ec62469463dfc012a4736ba1a1abdc909a2a463d68aa70734a9e80c5516253d035856ea54305c63a1324c117502819a31efe0eb2c2143dcf8e0142ce9689ca8ceeb5084e062dd7bc1bc1384713ba2b8e1e109b0d9a16c0ddefda5e708e0f3d004c4e1486ed7b9b3a0d7a550c0d3c89bcd345025a81a391ab4676a0a02466c355b07b5e14b5993194d956034ea1bcc565e54470142535a13800575d118d8e309280d7d811ab50b44519a885c732bc86f3092760d18a6909a8fd52b0aa829d46250226b2b824282cca1175e584c109e2d4194c08a893404ecaa8a156190a70b4800a00f2aa16485863466c4cc9b2d30cf8906bcd690660d3c674cb4c7a7b318ec318334ef299490df2c25e10d0bc63b146b37c9d967f62fa7889a944678f2d512b230840e6431a7b0f367d0230913a804cc2b6073484bc8c324c213a63d6caa298f795684a50dc6c3c52854a47261704e790d0c97c3db00c232abb3895aa70abc682283925ce4585b1107bd2809531785268a1f0426eca58e6d6b5dd3 (by decide +kernel))))))) (s 125 (s 86 (s 124 (k 7 9 25 0x1b4c35308b40036c167c0afa250a25167d287a72eeb0a8717955a3322fcc825e260b6f8f59d7eac068d4505def214d48d6c50cc929322d6446961ec33c02d1777abe1d765d3a1a2d51d9923cdaa942ea29299a91902b95bfee15ae2044d5cd9854f0c6c4c12a10d52f74bc616029840afadae692c50f521b6d3308c02b6f10b40243d7d10506cc8846e110dbe59f47a5af3b6d36e63f592e40d08989fe6c5f30993b7e3004832f94699d6a59cd13f42c83d89191678ed35ce2618445645ae1fcb05a32fe8588b6259ad391a61ab85751b8c967b0c2d35a91cae333875aaf9d96c761ebdd8f8a7357bac248c86c860a4fb5850ed875d5027cb5d5cc64ed3ad6b2e615a59ab0b272f55452068945ae2202c502351439ad4832fe68d11be190e9e839d6db60716b49b81a78f5241c3db9c50f49431a2de691b532e635aafa789684186844d41af4b532305b143445a534c0cb5d2c15f0a8c4952a7d29863906dc527cb6071ab48e8a97565bd7f99641612c5949ef4fc5e3106ae8f32c5e5d6f0d244ec0a9173abe7e4ff3e08355d71551b3a5ab4b3d9dcf8c2aae8a88bdaef22cea6913900c535431633be95930ba5662bb96055df8a10bdca890c06863d49e6e88697505668a9ed6a089ea5e882d6ac00ccd564f25aa24f5a0e3032c968708f5d6d441d607c5a78b0fb4d8e5b5110702843104b7a9abc0cdf05ba484196c3800e8783 (by decide +kernel)) (s 134 (k 7 9 26 0x3a4c971a78b46e1773db638e34792dcedfe98901e1248cb10e992825571cbb882183f5a0c0ba914879feb2c3074410a99857c5c289529422061a88bed001db759486cda021170dd2206b0a475713026660f9227500404e27d0d36ab6f90110f19ee35d3722e4b808210d5924be91354988d21e414630211ba524d4b4403423366a4a976e21828e3f69a86a9b852b864e36d969040684255568cc26d809a830a22a6e608bfafd3e86859254044ef9f3397c807d05349692228c64af7ad1d7d2c190178c9333366394649150c152979ccd6697c52f3d14af2bcd1174893520956b8b51836610de1a554944792110b5349492877330092325bc24e0341a24c93caadac4b281697c3ad4193caaac67ce8779024d0d195680c957029782c42bbfd90d9756341b24d5a00a25729ebd4983ccd9f6bacf5112d6cd43325aece48cbf205ef52550b2cb3006efef7d50b3abdafad96c1524be9547589220e7eb824b22bb2d8aa2195397cb3abbdf1335ac3cbebd23402f0fd5be560073356b851a9784315ba8a0e4865432c46fd6f0a83432fa015f3d2342a18e44979cef234410c9a32bc9779033f1a6036350294984d1a3a0abe7e54b7cbeaab54d8eae2130e5b6bbcb02c46536ea8973356ba7881aa408ed2058d33aa3e0d75a601cad12b21a666ace557cfa355115187ebe14102a3032c06c920900301b3c9003009fcb6650dcb (by decide +kernel)) (s 94 (k 7 9 22 0xd52e3778ac1638f2cd80269b4586741e02a4659927208ea9005f243904327a725e88a038b5af9459e5f523aad3265d4b635279c7f8302c09be101d173e57aeac91e97a94c8770202639aa7248ecb09ae41167c8c38d1d1163368a09542e4503847fa6130bcf000d5e318c85465fd5240b4aa9f854f3dabe88ebc22626888fa40585fa40a81d08ec0cde2f611c0b084196e37af9a133c6913ea12c3a2a08018134daac022edb185d02a04d118b0062400b00a9815f48cceb4a46e59ed4611554919e2a64564f02b8f2585d042da209b483967cf9325ca652068c1b3c4bf259135071291aa58acc2847945003640ac54d56496d44331a045380840c582a6e594db5923a29dd42386050b4a81df8417511c418f2c73237954a2ea56fc0cb0045e73 (by decide +kernel)) (s 84 (k 7 8 18 0x396412f3307c71a66625982182e64663a929e9e6a1441bbd4d60f440098355c4d5602c9107771497e44f969a57202c94b72524700d4aaca7d7af040131ac96bd6e64adb33791e97b4e5a6d30a90a6040102027636943979cf72a5aa1504b0a370f51bc5f52928616129ed0d6f52950424009cab24b2cab0cb880b09ac33815a56134010f2e20a162872c06b0eae94bcd2a5be5d5c7b01aec25722100155a33 (by decide +kernel)) (k 7 9 22 0x1a943c5752518481487293a4659cd8396535839f3435a4dc4669b48110369b081112919d0d2b2aad3297b711b946c0eaf2bb0de030a44d250989960bc026e5d2a524aa9b854b2ca6a1fbcaa01197906914e7b02a4120050d96ddebc462021ae7f041e45e013164861a5e0ed58152694a88886349854f3d056e60026aaf3279c7a021646aa89895e0d6e253055b1fe0f1a1cd07292545140d739c8f2dcb6dac38017164865b55e58d69615ee497820cc7908db3e7971869295940ea4367c96968ec4a1f36c953cf4015e970ad1b7dcf90d63b498ac4a49256893e5d1b7551aea4866075477441b9aa49b7522dec39701f3daeab4679cdc90a19cd4bd01305e90958bc1bd196fd0260348ea1960b30980d129281c919f2808d7608eac222482a2800c339f8c9688eaba69a61001390098e529d0aae93424371d6dce10f541b294ceb068056a5339b91a006782ae59047f364b712822c8858b076d328695856e5d8c76ddea31254515901636a206e61370f49b854c4a5228bac98c0060e839fb350acb085249373724c2a326d292ea4adfb4c53ed30ba40a4b2c5421c98adb4c54945a5b30f6f8398d1cb89b6ce2263312987b1eb706be0a66640ac6b49be2b8e7e30b8344495a5f014aa6d935ec28a1b3586df6cae7571281a59e92e937f9a95bac11fc2f764b0468d021b97ea1df490504a22f399ad72285574e79b3183434829dbb9a66147a292eb14601a4dcc199336c9292b1b8c38777d2a193e84cda604005568cdab (by decide +kernel)))))) (s 92 (s 106 (k 7 9 23 0xdb153b4a9ccda203de2918d92dd852c825872f4836f1592c4123106911d8483201831198f2450e2d188c86f209b6386cc203dcbd219a4386d690f3faff29c91d467c54b113cc903485d59411805da54f1451447961887c00fd2200bb0e5d24a3030cfa2b0c4adca885d440e69d0d030865399c487c801cb2f6fd7b3a86884b0463ce12a512b218d5fc45697c4d16c385c4625266690f1a9cb78cc16950e26a7863c21fd3570f0fa0164c060b2606b6c9d3338987b0aa42cb2f2c08f12029f5b964b416bd3ebd2c788b787d3f08eca3dc0763cb0ad3691cc8a5c4faf488db2400bcb88ebf5d2fd18daca77aaeabdf6987d709221a713ebc8872cf480d1688df9b64a9a4d4ccda21799a6a2e113c983e5b442a691d2d5302801160e1b6408a859b05ca23910f4bcbd52ddb46c01f5f8cc698e2330687c41e3caeab2d4c679309047b222df0943eea89c5f4229940065455221274b70fe9a2275216435211a5442748d1c89c602345acc2a1d100a78c0b32d89d244e8b6c30a0cc32faf23a6e2d08bc68b56967989b511c938380304417d00cc22b31e93420c5e5d445a609367bb9d4b4d836e113a48f2d8cc6e5933a0ad2b (by decide +kernel)) (s 96 (k 7 8 20 0x1abe560e889881fc71a51b5994e17ee3cd351879281a03ec6b529ea96792500dc3ccb331cd80d5b77c2d7d56385ae40671c68a883a8a00fb67b047b555d248f797159c99eb65d581c11c3adc34a12f5a0af96ab8ed58f34ca26cf34d4c5c3002ae58aa88e2247371301a5ad2fc34a20336291c344fd00f23cc3a9000f6280a118f362639da14a2a4343ce885263627149db7cba5e315763607029c103941356ea15a33 (by decide +kernel)) (k 7 9 21 0xa831f944cb7078b0ac9671365fbcc3136661edb7ea94689c2611ee85d7f3469743dd001e7cea7263099c432dd4283dd58cc62504dbe301baab3ca384c03a7280884383dc552f6e1b119fa7a814623aaaf92216b89898164b6a9b82ac58371b4c3a31168d95453beb0ae9264a1293bab2c9e954ccf4ab37807bada328e3ad1352823873655085d45658c28e2d69356ba90dd5893439e1017eb5b92fc074158ac6568ac2e6314b692b7e1908c79fa558850465aa64b42e0f35e3119264f431c71d3e4262f03996d0e251b20aeac76ad5c4a02f7a2d0b904642351bf41c522e2a5681ce2118168cc6b61b6542f159a51ce2227490e41a6a9a0c4ac84d06258bae32a1c692e17cc59a559c4c8603060f177a0014b26278560d3cb59aac7aacb1268dc560f02bbc80f6beb1566690e5c81de4713621962b147aaabbf0859534abe97118a8bc3d0b02f5a2108f528c1e78a23d08662674989341e791823dfd77975b2ea2133321b55e7627448ce222f4b4821810acfad156844fa10c4d4c44afc887d366b8bb13e947911ccb71afb7c6f283330744fb6833189b2234acd2cc31f5b2cd7099af3d0e22a0832c07d5a31caa153cb0fb84460d289f8f48fd709865f06955f4fcb9cf5e51c6265950d590ee6f92b1cbc17d00d33f4e5f4899438847597e372f2fdca76d332c52478ccf1e0d94283dd19340e184683334adf6d866784c9d31e7d615bed32fd2a15814fb7e9e84605b0dcb (by decide +kernel)))) (s 83 (s 106 (k 7 9 21 0xad66528310821eb05b54f3cc99932b9e622b4b06cda24d07b790b721f5492e21065832ce602fcf00338674e264b4786514308b64780a20acc9214c579466dc7e7f59ed1ec45648a50f53410183da54156c1143cbe0cc25ab9ead2c523cd73e41e18423d7f5a964be78d22833cf6282ea32674e21954d6e0d7d7c10beadb49d3725880878d66a0e0158f341b69abb5d6664d083f02875c22f3623375a04379f464643a112c72ec7a913ad0a62b3db5c06692310f8e1578c80f75e9697440aa78cca044ab4a88bc7837cbb722e63f249ef2ab0414b862a4b81815d358a4f11e078f5a2d304464c856d4e10f3e08a512c50fcba5b614a827066a93628bfb8b449a3c401542a9e047f5b674aa9f48c3e273a8890706612d62922dc85f13a4bbc8b5de492d5bc3a9c9d53e84640cb626f3502975a33232b4418c88ac1d4c5d0ed7c943de64c4b1331050cc05769b21978e22407b4e798ccce915b7104b0c70b18acf118e3583337a705089d09739032a8151de818f28adb9f5b26b8e480b8747bdd5f8a2889925f8323aa8fa0a4b1cb8f3b1192662580deea19a82431745d8a188d2b (by decide +kernel)) (s 96 (k 7 8 21 0x32d9a42e7c75b6286fc62e0b5b80c95aeddc6e203618ed8149576755b029c555a33adb3de435272803186b578c28ab7565b9749ad5e14353c559dcda0ac3e63ce329c425ad521040d789424235dad93886e596acba502b35d47cc79b2e1550b7311f247170a711504131588446769c27120aa363718844df8906531b8d4b23913ff09407820eb89a8fc85101cd1ed8f1b822c6c4ccb0a454a280c7e4309908d6c36a83554a0c03119aa6584c600c5a59d86d8260d7643ce72f4f991c454e788dd40a4ead234156b9c999590f3315473581b2c74189f962a4547aa62ef49cbf166e17131290889cde0328117642b35a58c89967334c18a44e2d1a899ba9f02b89463cd2b (by decide +kernel)) (k 7 9 24 0x4b50328518bd50856232c909832225aa041d3ebb52dc238b9964cf29522e266790f2c8c2121c3bcd1e08f2c18951cd866b47bc5714dfd4548a9c9bca9c4c5823789544e7860f5c3432da535f9941e286662c2db251dd00862aa1805b17f73a955a420abe26f4fb501150f062af5c459b6588560b18b86eb6c37087595e618844cb136e513d1f8a56078438c6adf04f9e965ab26b349861bed402287f592d5608262a47becc928afe3845e8b469e8ccf165a8d41b1089accb39b81cb97e2671414b016a1019e218fca226701e594d62b540f26fb28e62c2a5da4c2aa1f96f34e92c0a310d3e198e5d8b88f84c7acc43434ae46337015030e88b516a8c1b3315b6742060af562c76256490a6a09c184cd2b27615797c9621569590f015054ccfeb8ef0d51d59c7bb30a989e54364d07e18663ad06e2316e09a5165398cc312454b26a8488e8793eac67a6caa330a9d7bad22dfc22366534a794327c878af1315972c65364865ac4364f30694804644d9418697e31360a3cb6ca1354b2b5313aff262b2d95abab0792a8cac3c211fd6f5c2ece61821d54e2a3e680cb285f9b7006977a216506243fd22cb3cc5f4d239b23134d6a5c68e915eadb10596fb5f8dc11b639ea46eb37f5352d9a5152388b9fd1d04644cf325c487b1595841404197c4dcb (by decide +kernel)))) (k 7 9 25 0x2e569f691494b1a94414734daa1e9098825bb4f4b1dd4f44c511c0ad96f83dc98608bc80b35aacfa367c9d84c11a506975543225b6445241426052e7c847f94e072a942b381304054731a728d09894cc9f681e7c8e0550d87231612d042fd46e5f0f8849c3bcc133cf3a353df5465ea648cf85e51bd00220f40a3e1933321a048c1a32663132ad1409429098942c222cd42eab3886a9aba426650acf345f96a56bb25752ab30ac423520d4be6a4057c3cce1009287c32d76cd28c798a50bf29b069ab20eab20aef26793011fe6d86c3184a25065f2db0d9e405a331cf528f27a4db8484ccbd45b514dec42c9a0572f8aa1afc914594c7ad198aed4d210d2d46db65547c9a90edfcba13e8c42d9b9f0c5bb34c0284689963cd8999335a2721d09b6285e4172387019211a56ab52bb8b4f035228856f9168043524140e08fcba4ae588c04684cc1ad4a2dd244183330f9a0a35b5441858e11b00b2023fad86814912f8f24320f9e3cb0abab0c4dab529c3a4631198f7d8ba51caf4cc620f088a087c2492b2487159d359961dba82dd858a428c4d26645fbb5db812b392c872ae6416ee0ecea823fae398d09260691ba1114a87214c575d1189a558326644b798342221f145e11e8bc8b9600a56042332a1e73 (by decide +kernel))))) (s 92 (s 134 (s 106 (s 77 (k 7 7 19 0x5af53015ea32214d3c7b494420994184194584368c96bc554b4a4ccda3210a263cc6b9a55a212f14d183b32a32df0693844124252f202db20c2ee5b87f4d10d8b1124c9bd43b4594406217c43b41823a03dc0789cdf1433005208b1cb9233 (by decide +kernel)) (k 7 9 27 0x81b408969556b98a387de96ed17129076b74a4825b6469447dc69184443fcd50d3e841a80d02e605a2d124e35105648a2ab7350c95dac75aec5853f0add669d47bb510de6b50eb8605a911cc880ad2e4952af59155632cc041caf244bcbad906d8b0b0708c8a4e583cb99ab40e0d2167930708b09cf6eb40a4611256d4159a76e2350410e8865cc0b92c43ddd5ab9a4ad5605a53445c3952e314708b03979685f8dc52b9492f8f554242de28899935c51cccad1e9af22f2baf3343e8d4aa22ae390508dc06d9515c39a2b87d58ea9e93275c72b6832b9e5915edb2351caf8878917286cc21c17cbc7a0a4347024d99a617d490e8fb915509727c1f7f638d06b302b4ae36b9cf9f42defd1c017d17297e887e31e62b418a688c55b84045c42c2bb670b6b45bf5fa701150f19ad42e6f554249ad71992e3c8ce0f1f96c33dae5f46caa02048f1dbad5d699227ab48f1789cbe09553b7b175f0d36cb156cb3e91575a96e212d5877185aa50be8b43dfc9866381b35477e18aeead318a5ab5db9667e88524723a719352f82b1e853714c723aaaea9bd2a70391d3f199ead9250cf9c240f915698a7bd4fc257e113ba20e384a07214e763f387dc84f0ee5550604316b8fcb9cb5139bde28879df9f5fe70949e47e27288809693ee22085aa5008fe92b1e603 (by decide +kernel))) (s 86 (k 7 7 19 0x45001445205345d454c68fea2a10c16f0e288af8154a5411d403e277900a3e880d128b147508da704069ab4b898c81ab19b382c4f9c7ea1064d19ba60918f982352012023246256394bd188269ebacd5196100f2dcb7c8801a5461990044c8e084543 (by decide +kernel)) (s 96 (k 7 8 16 0x26d24f901ed5042414551231bd6034b8651cba100798e1a278e341544b3a8c1ba5041594d3de39baf69cb54b04ab28e090ed86667a8198908d4b26b0559645216b3444d7165362f2b1b4d9a327025c42147db4b30c2fc7522a9d9dded35021e54aa906059a8c5ac5aa96ec3d7662f388ccb863ce940a89b8c2e9498b130e4147add58037164702b9872a7eb82e4a5d7c3832c2998e18d02a77de28c79a33 (by decide +kernel)) (k 7 9 20 0x425c061d631cfdc0291a04b5a244b4e6ed0acc0f735524e5f3186404b43dcc23305fa608a95aa1829a4baaae365c6e7978d36f05231597400e3deb849ee7d198e239410704252a0437b170a562b3e29a8b4ee14deac063dc4888cb35324aa398fa59791ae1ec54a65d02e473ebcbce89e1451c750181596b34082bc08c79c4d8e1d735067d0571e71340b308cd872335ae1f95434ab52be2628e0df4284ea059f4c4991aa0ccfa2381db8f36cb13312b3a21f8e537577814e8863dcc6535f88b2ef0462ce222ecad45c20a3eb1e6750fd48720f7b4a9298dca27d3334ae800c682a341ee7c50bc824610dfa10ecfa12d9a150062474e52535464332d13f4bc7e288e7177ac262f2cc6b5e0c021243c734421a312f6c9000a453fd230d6b175ff48a30b9c3e3c2b19d304b804a0c68d18baf3e612eb47688196880fd6cf440287ca65f405742344443e3011cc798abf28998a1780a862822f2ef68b6f9c47417b53811e2d8e60424f5b2827c013d665e5b0d038d223121ebc53bb2ebe87b8941365d9f5e73a789518093d6040e130860105019f564f4bcbaf2fd343c8065bd8220f22234d01af1887b8f61204c84074f68cb9adcb (by decide +kernel))))) (s 128 (k 7 9 19 0x1081cc110d5138baf20e954e9cb85a64123a41a5b8a9c7d3c48eb065bd5e58e0e1708b7d417901181272debaee810ad1a73084160eaac5774b96192030e6ae58d662a9ab4da0437d57d724de6995d79a54aadd2c7d6a48b589a523d7e3ccc520accd00c49ab72ea999d299752fe4d10f23da1c62c2aa0b3061979e1973c98664896263c2d6616e4262320175c68891a0064c36930b7f842e19310e78216c3f188d66d2f56a4da7a9a04c64b4065bda3d8ac70710698c48568d291ca1944205cf2f1e0e0c332167d69b7017393c73275ba2bd8494a1266e75e4e301906b95f28a71f5200a39fe653235a3ae3c3276666401d563cc06a6d4dae5f5e349afad36b90d3af8a025a1678a1388212bae0423149152494a76254a0c26557a4b97218b3044749accbe4c51c0507b8d32c88a31f2c31d56cca381ef74c160a44b1cb01d2588045483ad46a66e9e1aa09c010de8b4590f80a70754139093d0c0260ac7e5d280e49f13 (by decide +kernel)) (k 7 9 25 0x36ad724597421f7b7289d36c6143382c0ac0b44ad3d492294b1889ce7c24190b80b9f834b76e71c61f8cfe01ee40e2324a63d06bb960c9c983d26e7d774d198290d7adaa01c6190bc903270fc8cbd5c8c919da5eb892ed03dd1911289848c58bc35a44c3df9fcb8c2aa4dce27e3d23326704a9a514440768b394a3830a00ee9ca76acf30b01c1a4a3211a65c9ea4a01b93ce68d1234461a90822dc91e40372feb3dbb424b5418eacce4d7052ddaccc13d5f8806d76f21667314a832659ba522d058144a72ec78b50393cd51c048830feb0ac79d2585ae12822f3a8853148a445da70fe1c1707be966d1ee148cec6c25498d28003dc52458140046664c5214448de49d0350e7d4248f7403e879f29adc3cb90901a17f442e92bcc96e9a26032a94444d9a440582756c320299e3b2e89f0cef4e0926037adcbccc111552a489dbb539c856e29215e1185bbe89971b0f39b565370f050383561c5d74e45e24e9ea5211e2ae89cce0d4822e331992771a2f909c3a466992e091d356072cd6a17551009586795056d571a4cf822d04e590c8ff2d1265152488edd6b08482940b3a529dc4b4a2688aeb8d28464696158445a389a2e67355b34a40a2d2417038539cb32f934579d2e370293c51d5ca68be848b834e143905285d321da97286775042539c0a06553c50a22087fd4872c92e24028d6a2e980c79f13 (by decide +kernel)))) (s 86 (s 94 (k 7 8 19 0x2cbba705bcdd7314538885f908ab8260ec265095df9ab024e09895c16aa0848ebcb8a1aebbaacc23661f46915f04320e46b7a02d2aa20214bd34897bfcc22f2abe0c86e3559879a86126a21282e1c51162abc8201573463366c114e5e19785e5f1719d49d78522def971a2914978b64a0b33c0929a8d76750871fc3a33d3305981272f2e462b5584133edf0b0723509154585a5e82be140a48cf828542dd285e2f8d44a5734886459f345a60843b50e82804847221a04638fd52cc2b5fb9157a2b6815ad802d164f2caa2aab00d78c1551d573cf20608b6270f50d393d066fd65258d44390fb413e723ab8603 (by decide +kernel)) (k 7 9 24 0x64cd38816c720b36af69d596b2790b24096378001b00c82c2a00728ae080f9b92a1610f2e0f5f8f152b8ed83def22322625008d601002baf0744cc3ca53f84c81e36522aa9004e4c9961161cb77d04be5a5b88bc014130f22e98a8a891160ea80bcb6188c938482c1084869d79aa4098f2083b87910468c81570b35447c418c8f87c5a4f79e408b7106639801e5be46f17e2dc5792c9667c07abce1679f2d233c46419335c307c40543698a452f640e272d4c8cc72a31a443329a73e095d2c40e2aa3ce5046124a8a5528633938602719231af4a16894d14eb1021945e5be4870be405b0d29fd66b79e2561908b121c1e02ebf149a4b8c1e9ea9995972ee04883de6472c98c36acd69063e8fa0591b5257da35b345a7a5d6042c848484ae37e9517c007e78ac70fa2ac9223d922d6eae9545a82f16e0c01de535496ac576ea601670fa2ad2dd24305d1a8b27dcd975ab9740e35393ea0b022531f80009882eecf1a41c2a5d0b2400fa5af47e358eecc3f4858b78e74631c8d491dd001adeb427537f2ec2ee14023a7bc8996d9e6840ea5384d47cea70143a7ac0110115783a266430a6a9197662f3d254cc32751f136953815351494c2e600c63236a7af46493a8104ca08b1c36b4af8cc14f891a4b79d51406600b498daa605aeeb7d76b071cc405854b7889025f27c1656b2a123192b33c82c2055a37ad09a2b800a47bef37901833ae1bae2c27bc8796e5b13 (by decide +kernel))) (k 7 9 21 0xda0e5785e1c512c5781670fac79950950980b0a89986d29addf2688627f3298f3610c318b44118baa26a26664c4691203e792d7d5d73045a16594795088458c31300a62901f24150e8c65372e17e32b86a297d32bbd106f2bb7d6ea2728ef5645d68b779e8b29ead3081e4e0c42ae46b8a5a066c4c79fe4e907891882b13a21f0c7a4c71150c994ee879e8e168fd0c4b045d065d1c8439eb6fb16a46497a1b245f1cbc7a9906cf0632571e18b47e5a13d55a30e4fc9aa2266b93084758209e8ca84c06911b2b8aafcd180d4264c91b520d2268421611133ced58b3484ee9f0deb1585b45f49a10c5c77649d09891484c98d50a03acae84ba9a265872e96c0ab0daa11e213e909cba5266ec8e664ccfd2d4c47bc81d1d1e6831e8e196a9c934c40cb18f384bdf6bc9418f32a838d64c75a4c822e58b9b87cdf4474db6294464876281f5210c70c76f1f8818c514758a032c794a52e4d6fc1e635c910e3c18a2b18b8484a2e1d5e38a064c7ae468b4fbc87a1d4ed8a411c2a71b5396995a204c900b143ae0e4fc2e7831d4cb2322104c7ad9499547df92c7932696b91aa41a713ddea463cda89696c85adab15ea8821e82b45447a5aee0bd5822e60b4cc1e3261d3ba6a99ae2ea421ef01f3a0c7502d3e68a222674847acc9f13 (by decide +kernel)))))))))))

end OMA.W315R1H2R1H3R1H3R1H1R1H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.W315R1H2R1H3R1H3R1H1R1H2.closed_to_case OMA.W315R1H2R1H3R1H3R1H1R1H2.closed_root
