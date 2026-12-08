import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R1H2R1H3R1H1R1H2R1H1

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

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

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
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
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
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
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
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
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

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

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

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

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))




private def rootR : Nat :=
  Nat.lor (Nat.shiftLeft 1 97)
    (Nat.lor (Nat.shiftLeft 1 108)
      (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 127)))

private def rootB : Nat :=
  Nat.lor (Nat.shiftLeft 1 109) (Nat.shiftLeft 1 217)

private lemma bit_shl_one {p x : Nat} (hx : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp hx
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {r b : Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor r (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState 218 (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState 218 (r, b) :=
  branch p h1 h2

private lemma closed_to_case (hclosed : ClosedState 218 (rootR, rootB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro r h108 h110 hgap noRed noBlue h97 h127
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
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1, hc_lt 97 (by decide)]; exact h97
    · rcases bit_or.mp hrest with h2 | hrest
      · rw [bit_shl_one h2]; simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
      · rcases bit_or.mp hrest with h3 | h4
        · rw [bit_shl_one h3, hc_lt 110 (by decide)]; exact h110
        · rw [bit_shl_one h4, hc_lt 127 (by decide)]; exact h127
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h1 | h2
    · rw [bit_shl_one h1]
      simp only [c, dif_pos (by decide : 109 < 217)]
      exact hgap ⟨109, by decide⟩ (by decide) (by decide)
    · rw [bit_shl_one h2]; simp [c]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : ClosedState 218 (rootR, rootB) :=
  (br 94 (br 111 (br 107 (chk 9 4 2 3 5 26 0x010b26a2da060c681ba616a1885a26c14c51120d354f52f8ca2a8ea7e970911c4c19a906209374cc4111241a625ca122ad0c94a3b351729a92641a62a296a96983190fe8e9229a8828bc0d391fc831254945d314f5294b5454d632b39f26ba5a0e45c794544d48f5550d2356b35ab68ac0d2941c83458c11cd49264f9154b92452f4a5334e53d444b54c53526a4d50745cd69fa565659d434bc7c91e5cc2448e9697cb52923495a1296a6697c4447a52c14551d85a7c2d4974cdd297ae69b8ea87a5a544b94d4e94a494a044dd169590282a5246c534f49156c834e50f4b66a30c44fe52d294448dcd445c7616a505ba595585a2a468de1fd2a338c1244994a52d4751b12c9314d0f41d432968ea669aa1f0b4651e5ca561023cc45294751923d054553f24d2eb108b748d648a0a419374c51d4a48f20b4338a2a12a82c444f52b99a3a58912a1a0a94a724b916e951515468b17c92b48d1d8491b4ad1121222e5643512e923696ac433cbd15858b54bd3d16a39a24b925c97a449ca5a8d8e638ac48b41632ab08ca5a6b4bd1d414754553ec5 (by decide +kernel)) (br 113 (chk 9 2 3 2 5 23 0x10b3ad2b1c4449163e88b1dd27454a5a0a3b8a6aa8ce95a8e75a0c8aa0a83a2649e223cb1522235321dc8b41d1556c994d4934b467235474784e656978ae838aaa5a3948c7593c34628f2358b2479229191a499063ec6493c549925683be49b93715d4720e569787723c8341e4f114aabc9ea0e8ba864a9271065b51ceb2649341d0b43c8545c8f12287a9e9b90a83a2e8b888951f4629163e9dd171648523d0782a94b99f8f25a91ea4a7a45a6a4690aa29f275a663ad0b8a85290a8c9e49a98a87cbd3345435a66ada72bda328a92d9acde224454323d193162e50cc58394786871235174453343c45c7f53d0775a328323d4b2a68e90a46cdcc5828f90ef5142d0f1d63c91e399f28ba169110c8323499ab2a3a5a214911bdd647a0e4b47f45c834550735a17114aa7c455223888a329274ad1142a5a26aaaaa2889ac6526e894b45f2952b978b0a23174dc6f18e0a4dd1605510d2d1d64e4f95e3722d2a23582ab0ee55838c65352351687a164984653d414ce20522a5aac771cc938f249a9e898e6a1a530b43c55932348de3ea5a85a1e4aa2d1e23572b1 (by decide +kernel)) (br 131 (chk 8 3 3 2 6 23 0x04cc45ca39cc15472c4f10ea4f89f2bd06609465cca47889fa2b2a5c9272d11e7c90a589464996b1d17286a1248906305292049717c912c4b9214a323d15122918d651a56f1a1a35110e995a364ac95444e946d068290529a8ea5aa1a929ebac6309535a66418f9889e32b27a82c8d3e588a4ba4b1244f950d3d1ad67478435114acad4316d2323d472723a4e42268a8292a84a2e465aa2a96a8e56c3aa4e96ac48548d298dc644ac8f7889995acaa391247a3693a468e926a5234713051921a60a3a44a22a3a868ca7dd2445494645f46c8b4a92d7ca2a0ee8ecb48b44c4acac910ea479233349c6b232948be8ec8d46474b9254f94b52b51d334444751e4aa5d630b11d49c5d4cce94455e428f148d461bce74b48911c6721a84a3a752049995894a7a8ca46968d648a6651aa6f150d054253ec5 (by decide +kernel)) (br 137 (chk 8 3 3 4 5 22 0x0020c9345cc71fc31503545334fc8d28d0f4b98e6793f2ce8c95f1753d0f31d061e68e8b22bd1a60923353c5314647f3b88f2327731ce748c8d1fd2a948be47a8c47314890ee23c89bfa7a4cabc8335d2c799e2748963aa5286a1e3ea9e5acad9951525d1e45c8d1c4c725d4f4191d12c913cc830feadcd5151728d3b9264747156c6b4fd0d455124d5153cd114a4799125c98e5792e4788f4b5ac57d6c39e6b0f20e328b26a98a5e948c68c9e65785295f394551d4cd194bd297398f1b1123e91a0c74f53788a3a948927f594ed2c50d4587720d374cc751068d265313c489579114f5232ce6392eb95184aabd4f31cb52caa89179891a409229f8fa974a4852e4a295eb5a7e4ba5e88a3a94a8e3208e4babca362cac418f1435358ea569788348c48d674c5e31d1472b3b98f0b (by decide +kernel)) (chk 9 3 3 3 5 26 0x01194c55119e0660a528895e36a3a93ab6998a645d59554273851d62a2448d8b8f98ea5b3320698a6a44a669692a3b8f24f94627ce64cbccd687aa652c8ca1e4c9122bc0d29475162328ac5d0554451d05558ae3995e8ac9c2263a94a2a23b3d52d1598ccd0943c8baca8ea1ea784ab9c58a0a9eac73533c852d54b43c934fe331b2970d05ea32ae2469641ace44c2e868f1321cd2a2a8b225935314f14650d424f92c4994891a1cc8958e1a8ca3a8498a428969e8ce3993d1e5534d52948d554250d9bd456f1d4938fe444eb2d4c1464671cd6b1828c8fa3ca2284cdd6fa8ba43c51d444d72f044cf47918248a54d6389d20666b39d9d0b4f98e739110b92c6a29a92d6f0ec5887697c643a52f1e66e8bb14f942d2e075388922e8ae359112452345d624ca54b942c748ce2a9727890a20a95162545f4bd454e50d1fceb2de3fa6f6748cc73e44470699a8a76a727ca6286c9c315314bd234a4d62655f3f92f0906f104911e4f1444b14a451314d7190fe1c47f124994aa2c1a8d70b519453148b27c894e5313e4a191aa8a152d1949948ce72ce3299e4887e57a9e12c4715d173b8be62902299191d485315171dcf943d4317d2e63893a14af2d45f46cb9424911f2889da42a94c59e9e50b43418c853148d15c991fc9f8687cabcc71e4971fc8b2149927e12859312149f1cc5f15c8125c7f1e4538c8aaa5a184af1ac5f75cd4812ac0dc72c28fe84c9c96c650b314c788a5419a721dd0b4fd232248150d174e4e7459191850b544991fd6a3891a6381162f33a346f4b54518d6751cb529452a8a9687e7f1c50b5591756c9712d7898e46a529c862389d54518e4292e2ba2d3e4450d465092156b2551d0e2752664e57ba5072b (by decide +kernel)))))) (br 81 (br 77 (br 58 (br 156 (chk 8 2 3 2 5 21 0x04798e749449a91a3e5135b5473a51d434ed456621f45515cc7435152953580a5261072a345b144550f445338be42898d1c6b2e43d2152752dce3f99e18463124551147f2b90d3b87d4a87d394f9639c51d4b50d50d130c54b46d1e8aa4e918ca2d8fa40d23124b946d430ed2973889dc41f434d355c7149d234ccee39d553e533434d322d1583a564752eb1045a064a97e6b10d1b49c530ec632b8fa0ec5318d234ccce3b889a67573b51b4fcf94550d06221a66c5a370727e2ba06868aa1d99ca994c634788ea267722ce748c4b19c53255030e51b3e501454636383515c95434f91f52e91 (by decide +kernel)) (chk 9 3 2 2 5 23 0x005e5491e685c552b29269d2d3f4cd03394f946c40c244ae3a86d445743d34d0346d0298886a13074d51b9585316ca4a6a8dc543140d0d42519488a3c6559185154fde67c9ca0c3010813e8aa7dc5529295033e4409630d0e540c2473c64b924d8491a36a5cad65788aaaca7e7c9e6819ca1dc8f1fce731d275e5493e50341e3a06291ab294bc4e55c551574f9988491f6813e4e557535246022632725d033961214b69a1695cb44ade31b39d091e6a4a4695c9d034fe32424554a5034c5518696b4d1554097248c771fc5f4bcf12d63a3c4914fce53ecf348d1b5662a23c40ae32f40c5f1fd5186886a0e9bd1cf13cd2b25c7f17d3f8c8bf31d1b4dce515cf398a14789e63ec7d23d594c5755c4612d4e757602728317ca7e17c7739d4f51c8f4fc95a7f2954e0e8186751d330f54b1dc2b18497b9c9bc9d0740e3a4accf39c91c9d0341d3f8c93349c8ea8e9fc1d3154503869c49fa329597e639ca20a3a0ed3f48d2b17c7714cc718e6797e2fa7e8e8fe84d2cc246d3f204ed43498c25194287f3393f4b55146440c252e2931b44d234ad4b25ac725d33788f14a51d23691c647f4ad0d2c2a8ab30993895c65272fd75565233951b42606e9 (by decide +kernel))) (chk 9 3 2 3 6 23 0x022d159687669a36a5aae7712c7f124c78097ea1a52610ce125094e52a789e6254353f97e993948f01f693a5649bf9556216a12989e23583299cbf404e9254c130a34808caa2a628ca529ca3a798fe5391b0140d2939cf914d3f12cb52fc97116aa8aaa698a218623196a5299c7f30867454e73cc6122c775885b3cc6b2fc359e28a92d0314c3298a9386581a8a58982869398aa0a671fd321034ad3f1dcfb538a685a46679ce3fa64974c5ca7d2e421b4540c6b144ce79a02728fe7d87a0c70f662358922fa0e998ab014a53f40cbf4a8f919cbf1fc6f124f33c4553e84f2c51e14573a227d9e2673cc954044049e95a6e888e74dd2b17d1381b951a7107d6391e7394e2b92e3f8571728f29c8d25d1579823a9b8fa9597f39318fe71265ca85031d1a2d8c6670cc8f2a2973e92a1e8ae1152a86a4c8574fa7d98d0a95a0a6294486a465b254973b840dca1a8c6670f47715d2d2545523ce23c451025dfc569587e3e8a6979f66089e3b9548d46c3d25c255ce4b99e6291a1e984a39052560e958ce1e8ee7289e2b9e27137a448aa8e4baa29b9ce3f8e2538d6609274f493a122b9823589e45aa24bc35191331d444f1455222b299a6a9525a4885e3ee4e99a364d62286abb510ca8b4560223b0729d190e23b91e27a7e88a2a2d9f74f1ade62a235a6e60a225729ce729e770ef231fc6f11d18a9e9ba4703116379ce538c71525dca81 (by decide +kernel))) (br 83 (chk 9 3 3 3 5 21 0x023c5524c6118ce508f3e9f6b14043b8fe1fc7d0fe6f48c3d16cb294926164f31ac7f0b2259bc5f24cc224d05315192228aa3296a8a62842acbcc5b3ca541946146e0281a123cd2e2889a35896a19ca8e8fa46d2352cfb3951105e951343ad2b989e44b3cc35a562e8ca31a7e33a06a28f27d6283e8d631a4e4ba7e81862338f2c51371acee9fa069ec55050ee8da56e5254fe9906b4fd32378aa11b1b8f299799113ecb91fdca314b2852120ca0e8d85e5f825c25454b5113ccfe3e83320279a368e9fc61328ce11e7f4cc849d23c97e7690d47a2283a8a94a3b270ff032a911424194b2798ee359fd0a2ce3ca4633a5e84a7e86acb2b3a40ee5680c6e321acb2a567f1f4654ccfb46dca8aa0432901394551f479454f114d3f9b98e076818de49d354c67262c45454656541c81c749ca0e8095f2341509436563c5054249c97eb9a571d4548eac5319c8763ca1278927889024368a8a99c40d314d6228aa8a84a3ae511f32a3af312b3966e3ea128ac0495c1dd629e79394651f44b25d271250118cb61d31d51509585550df1147cf3404e54553528a72a128ea0e80d3429a86a2a4e31a7e83a6a5b4c63621280cbd1f254e9455073cd11395f68d (by decide +kernel)) (br 95 (br 133 (chk 8 2 2 3 4 21 0x03a51b17ceb52d1326613ef14cc8588aba4aa1230a2a75a8648cdc46e5ea5d151559d2d46d0147d4b4bd1322c63a3a469b9dca3a469b9474dd3353e22236a2a6ea1bc63259e5284a1a2d63a46d63435498a99c22c775bd5d515d32b0e98ca3eaaa1a4c92a479224449592247d3d0957cce7ca2b0323a45495194619ba028f91196a263aa663acf120491a1943244818491d81a564dd1347d2b7ca5c40a3a8aa8a488f13acd34dd8358d5f47d2f48d294751912a99c0692515f23892d4a636405112546325d4995c1c5554b476ce74abeb1a3eb5a46849da8a9f248e0ea28a8c450747565425455365727 (by decide +kernel)) (br 141 (chk 8 3 2 2 6 22 0x001c4c550c5b0e29314c9918a4092645a7280a46afaa284a528ea6a74a8a3bb39394cd315ad4b54c8b3e63e29ef1455454c63234d57466260ec3357c43959dc3b9d240a320ea40a3ab1abe32a9e3b3954548c73b388fa187145838d1e566727239a668a916a2a3295a350311f1cd67468b63ba7a74ae22b8914c63262e3a4c827a18ce7ca06e70b629a02429d2788de6554557cd3315154cd43a9947515397c945204954e48522c8d1be570719e0e32b23d0359cce10d47164ab3b94d378b727 (by decide +kernel)) (chk 9 3 3 2 6 24 0x002228188c5318c729da4a932869f31339c73d0c4f8ea8eaa72759c429028f89926e912045b3b8e94bc9927ced48c9150c273e5679391a49d4348d6747dce6b2860e288a3aa793eb39ca8d0754750d999e281464ce4a881a92b1a8686ace91a4473a6e4fa8685222812364e1ca8d244f139d092546f2168e8f9038980aa3bbda72a7a3e4f83b388be8eccc8cc4ceeab09e47d37234e747455da69a9ae66464699354c519404d73953e4633c934451f818c62323e8d347c652ac993b92a2fce42f40e2648ce52050958d1d4651526ef1a1a2c4cda64ce4638a26466a7071023191a4f8e229e839cf531cd0952d4325d039791554d6722d391c5512344a53558e2a6b9b83babe6993e339ae4648ce51d48d39c6f1ac9f132b3a62388e73534c9a9028091ae922c9a89169933015449ba6a6351d1d39c513babe0ee614b8aeb5a533921b070aeacee569c444b92a444731ad3e578c245d0c25e623e902b88d638c0e3e3a53d4c435d9c97454671d34341c3acdd1f40cb7c364eeb1394452a4592d444951d5014a50544d1f2233340d3938874a8e3b95e458fb4b19cb2c0c9524632245475bcaf2542bc9184ade38a9a789f23aa5a99885246227712267629114e4e5475234d5454bd19574eb51d6f468458961191ab799c9347d0d46485426860fa429114dcf272a025c92215d035123a2c8c6408ae2f8f24a9da8c9d4f94b80eb55604ed5152958ce28e9f28492e78d0c75a6678a227cb160e23e749db2d464c4aa25aa0ea1a92acc749bafeb0cd56515996a6aaaa2339272b2cc50523ea8a733d1024aa3e80a6248a0ab2a8f095364f2b (by decide +kernel)))) (br 71 (br 125 (chk 8 3 2 2 5 23 0x07ca7a3c96a3e8e6a1cb48d215092d73f9bc4545414e51e3131e2ab8b895cf11958553e22a4872a13371957f57d6394c2c53e86404915554788ab2afa7a79c548090184a2a34eae889f31f26228e3b86e961dde2468ce39a3e1de2b1b26a79a8eb9a8a8f90b4bd73415575345952fa4a63090c1abac282a36b5a6238c04ee26a8a8e2f358d011ad5d4253f51e7a4be1a7cc9c4253e79922a2aae27c59204b13cd454f5572462aaf8f98f95947d2f4254d55d3d1c505434f9939274a63707 (by decide +kernel)) (chk 9 4 3 2 5 24 0x000272b9ce092811d4553151d424931cc3cd1f4cc571e8e61ba4479214ef370f3699c49f0474ef8351d1927de67ca1a84a2a18b192054b5652f456061f30d0714f44e4ba7f110e94e4ef1d40c3bc545f246662989752cb985e48cccf927c5f40c538f8a38e286d9c9f1fc974fd1f09713cb10fc5f32cce862bce52151f4a51d4b52f53d154649114c4d5514fe6e278e2789dc81a7e29a5c5f89aac2acee73806e7995da642af66b0ec6740c3bb1655983339b83accd15174b1244791bc433c424485194811e5a65740c81a6e8aa3ea7af699a7a42b9e2634c9ea3267a1a2c699e63e62673c1c459da889ca80956468de14e96abaa60ee2a7ca06938f1314b52945514d56698764687a3ca9e729018a926671cd4b13949d494146715c85536327ca3ae7a18278362b9e27712cbe9223eaaa96a7a8ea5e81b9c93898a99228eac6a4a9b394250149cc50f2d30e234e923ca9e4698a5aa7af108d738df1583c6c8ca122ea0231919305a68d8afd5c99a7e0ce0639cdcce27e30311223155155d425017286b789f238917371ca80a3a78c4c7289e8fb4d1b3b8631f49fd0d3304f9f8c6a3a5f131e47347c0c62e87a1b21459299dcf940d2e1d277938d325d1346c4b5f29ba4496a3701202b1c9d1d4a43ba7e0f0b (by decide +kernel))) (br 59 (br 98 (chk 8 3 2 2 5 19 0x00715bd2312349c7611dad4b14c5134c474914dd354ba1a919e6eb1094b4a70b0fa42a52788f22da9f1851f4155539493a3ea6a9f013c65e415e68a832cb51525e96cfc8528e9fc351f3e622fb1845d53d692454b4be3e9192f3ad278e9671d4855656140430a469392ae94a6127892f3a4972ad094fe3282a1a3c4488a2af194e55bc5792a96a1239932b792e93d453f888af0d655d2d275553f7ccac78a3e798a2829328a93f4ccf327e96cacd354e228e92b8484fc24f33c55334d1d3ac751e5054552225a973c55d49d1580a33070ea948ae3c922918ff1b (by decide +kernel)) (chk 9 4 2 3 5 26 0x008527c911223e94a72a12429a6eb42c1dc6c48a2278a0a8a897545ca699191fc34d0aab24e7234d3524c7f8d9e7132a68da5e88a3a7493e99919444f14a4e947d1b4752748d1385c1c35a5e849ca88a9685875a94910ed094153e4095642c9b88a3c8853f8fa85d452e8dcac3890a8b24e74a9e45abe91aae99aba96a369c8fb22d2b3ace948d396090941cd30e4410f476c65613a41fe530d161305193a52f2b40891b02baab286904d341cc13a4e225c8fa56b3aba9b8e796aae7d86198cd48d89aba52f5251b7dac24c559595094350595a7b2725675c1c7dad6a9a46899f28d90283a66d32122e9a66393238c2d19808f24547f0c19c8c2b9a4eb5aa688c7d071e47315639cac82a2a69a22fb0fe99a268c956971ade60ae790a54643b42d27585332b8faac9269eaa28c904f284c44e94e4d34045d1d43a8f23acfb1746f4e50d2a83ac7da6c11fc4ac7f0ecd341507758a699a162d90b41c850ae838ab277d956714f8794cc5716cfb21b2746c7d2968d8e64ba731921431a721687e0fdf23ea2a869548b0ae4585a1e8aa0ae21becb6398f27118e4f9024b8b64349f1851b7d916d31d67da5627d458391f49d134cd2b586228dc2d2295 (by decide +kernel))) (chk 9 4 3 2 6 22 0x016b06ea69d72758c8d42d4b2acd31d2608ba408ae85b1d231fc8c922e72964fa6e3f9ce79a4655ae49fa0618279a722d8769734c7131c9924cab4a91614bb0a7a958de45a32c72028c93340e6e91a2a27a8aa3301739a63fa54c53ccd71346c6712b14e6e3ad3f42d4334c2e54f51e2279a3e60a8669cdc4ad8a4c8e66748d3e8d8899a68fcb51542c8546c8d86f42a3e4fae58e28e46a028494ce519d1546d3d0bdce27e949f4851e4814ac468e6628f242a7e5c8ce72878924814dc934fcfb513e5150209e48d14c5d194c51828a9d5011f52a498854d4d3314e55c9624c97d2e057ba65697a9a952453d314671823ea7cf34a5153e64efb04931d1b699268ca169593e0e295bc52941479c451d47d0d2c4be9389707537b4c3ac6431e5a919a6aba0275a370b0ea42a2a8ca16444de3ca46b0c9ceb50d0b13c5b4648b489ce1f48154c5b42cc72351539d19809e61f695a66918922dc9c9b9f248c2d194f9ac758f31c51a429a689a46998711334fc4549454cf85a3245834cfa974f5091bc8b454c7466025f4a875405094749109148e5675a1a6b45424446c453d47df6a9a0299a5614cf954c5f7890942a7c5ca3a78a0275aa63c92295a5c49c6d8b07 (by decide +kernel))))))) (br 116 (br 69 (br 77 (chk 8 2 3 2 6 24 0x046a2240a12968f141c6b4fb1cb12948f3cd0b2ca6092a8ca5225638c75112d5194a53578a0a86a123c461204b13046f13c6b19d1939e46226a1a0e958c28ca9691bc55785cfc2fcce79856899394ac75434ce96a22ad89e9cafd5953c8f3cd0144d572532354d3f83878a02691b47d304431848d2c4811d486a22894b88f1f4514e50152c2063a88a9549185ae20d230cc572042f25d8f330309dcbfa7a26a1a569c9012fd1911c8f42d3f20e0e0c6338b685081a58b633a7280a2237a952d185ae56c612fd6f4251d7387f63c6c54d3557e36aca9a86888ab2a2ade4565d094344317c9f25d0b95a6639d2b91a2703 (by decide +kernel)) (chk 9 4 3 3 7 27 0x00f306342d2e63a242f234f12c5031132555e589ce8ca062a91a5c90a859e66b46c8ca5a809d6638fe4cceb42c638e313ab8ab22461394b12e4932d4a52151942e367884d5314452d4a8feaf25cb9294f121422695abd2a4b9e29bc646b799dc55a1667060c0d124698e9f11a1587e4487f9aa2e7993d57c7727ac739c638e24c9cf1b8f8af4fc6f17c3715c9c94ae731c6327e56428f35ace758d2356c854248131c95a7278902588e31b8c8af4fc5f27c470734f932428af8d902998b62bb1e8685899132ad92a5c90263214614b97f33d435bc9715c2f42d6731cb533a0c759e29e89525cb92bc4198e4f90a91a3671a194a4251b8c878a7c952d45511ca555d1d47d014652346e1707095a2e35aae9ba0e9f184ab24c552e65a5ad074de128594a44d2b30461255111acb9112328fab5a0e2a8c24ac2d4b4c8da3e8aab28ea72a8aaa8c242a7289a2e86926379728ea0e712a2109ca808e29c8924aa36664c447e564ad4b1fd5f1c6324ba669fbcd1711788a6267436061853911aa1a16951049940c7d1fc4648141a524c92a3e91280a0a888de81a9636d710a4cd454352d2244746c854250324d323e8aa08e3b0c241a3449464811a4aa954751f56208e3f23b1b39d071dd1920d5e085184834d6668da06849ceab99c430ea30a6a71558858e34b2168ea5a31aceb799d074fafc83a3e4e4f14fc972150789a122223a8ae78a731707535a26b5ab6338e215d3e55c649e8ae8b92e84a623ccab25c9f8cc7e064f4bf47c2f1dd1741c798ceab9ae429e28e93d8b9ca839c5018d8d747ce74046b44caaa3689a221ba1a3b8e64aa9e5c9e2719984d5ae8fa0f1b4dc6b8b144e6eae9e283a9e4ba633323e8cc0c8ca7c8392e2a94a4aa129acfe168f (by decide +kernel))) (br 87 (chk 9 3 3 2 6 25 0x1434ad1b0fa34aba72a9284a8a9688392f2b4aa269e91f394a544c399e680c6c52abea1aaa97a8aa6c9d1252d3d4051f515094b49593e968f21e9e69522280a128d8969262e45c6f27e3e25d094de568929bed191fc45d39203354a50d4453375a3240636a9a4e4751b49e0e5ad092653758d4b3acb18e6b7a3675a964495678a9a49093a6a9f0ce80a95122ace55f4a46f4dc5d4650949c794a9e24dd274ccf32952e588974ca1b51959192646125c82a3446d5941d5780a52953c62649c5b29438cb60231622b8982a2a529fa12952c423e735152993a653119ccf3c480886972123e8aa58982989e28d7d9dc4f94a44509295f6368f2899268c9324ac65164790f2533ac3c9dd090a527d2788a1a8f884a54a58c8a589a2433a4cb10fe4a89e808da2d8ca89a66a278a3a6b07f18c3b8fa2cc052a4991925cf28e9ca3683e9ca20d450d41c973ec5b4c886a028ebac338de3ba0f1b3ed1a23a57d513f88e9fa0ea1bac52a031b1e672bed12a70631bc4cce6258b2318a63c8fa538d28ca4e29e3667468b6236674acab44873388d631446cae9ba66839c44f14d2608d0f4ee3c8d649d451716c7d4cafc44d0947ea278a3293aa68eac60564b8d71317e44a3e898d28bccd563e8f2838675251d4051741c158968f88e3f8c6af9563b8bc791e63f8e68fa02714fe3646c3ba6e72a7e8d5151f4b422492a88ee35a3e3c8fa52a629ba9b27425074a5f68f2028ea7a98a1296a7255d3913ea894c8f25cc78f97e838448c278a62839624fbee4e8c8b398aa2d2d5b4752941c2f898931fd2720e938fe8fa0255d4b49d2d1fe2f634663644d1f49c5518e6683 (by decide +kernel)) (br 75 (br 133 (chk 8 2 2 3 5 27 0x014b13589a52c7cccbdac6a18f2a2a52a5a62a4c74c147c4f9068fad6a6aae609362ab0d839f69b852932a48ea40907358089aa9363305458ec9c98a0e609124a8f2418eea486bd0ea25c9514453593a5e29cad190eaa48a67da6e94a9e444539588323cc10ce18982369029b225075263a20d6341e333f16a4a8fa4f9721e49b23cd78889f2bed74ae330312b58d574bcc55c63230a4e99aa288a022957549cc54463b092a32b1852f5556d2348f53d0335c9b1b622428ca60ae23a8d2a2aca3ea5289972589295254f4ac6091e8faeab6af2b993e44a6ab4a127544e3ae5 (by decide +kernel)) (chk 9 4 3 3 5 24 0x09ba874b35d1f222a18652554310c731848913d1a208a744551225434f58b3321279a3262a22728ce19c7353c0c395032c501184b91dcfe1da6629c4c88a3a9fa4e41a0e298ce631fcc518512444c1164614690349d074652a5297217c75304613e935444631fd09163194b45f9ca589094a8ca528fb5141c1daa220a023e98a5295675b1881a7ef35ac8d1e4c50773f8ce29aac930ed072be80a2e1d8fabdb2e498f2968568997e83ccc27cb12fc96678562b88f279bcac5c9e298a5e4a8bf9b8f24451d4bd2b1d531264b129a53d0cfe42a120798ba528ea12a1a9c9f18c6526e772551a4cc638388d29c7f4ac5291a3fa0e53afa86cde4e2028ea9c59124b91d4832952941c8ea04f12252b6285594eaa93e6292a3e94b01256a697e5a8f24ac44968f2f114e3f906b1a8bac9fa264fceb47e6e4251f4682974724d634f94e41aae52c451f414e508347d2f88a03095151362929544c14dd4d41c98c248fcf48fac496a6294a0e8393bec3b9ae408ea3494a8e8ce539325c9d6419034bc3b89aad663a2e5c9332da59e3133f8673eceb13ee510a308d2a19128ea9c8e8ea8baa3091f51a264815fa0e14e9fc745313e449565fc5d0740c55c4d8a42418d7e368ea3b8fe9ea2e4abacf321278a5253aaa8296298aa29ea0efb17e8390a831f499938a7029ad71396a125fa5e53d2d0749e325b12a4688d2550134a3aa8919475034aca53e878a0269474893a902072298fa50cce6b9063aa932d27e8e902a98ea98a8ee5435091023489e379e6448c1575533cd614e5074a513248fa1f48944ea24191d44ceaa4cccad8f319c754292a418fe3e903270853a8ae3f9ae79c0cb69b (by decide +kernel))) (br 99 (chk 9 3 2 2 6 21 0x007523509359322590a93cac8196cf12470719ce509520c7538982849113c51a339010f5124151142bec9988d50c0a64f9fc8d4647791a22319ca5ba5a0e26a891f44914c774650725501264264693f8aa49951468395265b19c4114c7f42d8d318d902418731e48327c6741c55212419ca8d7da9d13042a05394c509394610ca99a36349e21150a408e2835451aa2a5a608c11ca329fc531d48544d12151389cca716c754248d4aaac4491a12772a253e8d97229d022065241a56394c140c5510d1b1dce2898ea4aa7c5f2ac51194551d4b91ca814c5191279fc244ca32f10fa349322ac83394e284cac3a97229933131561c5194253d514d71b502a89063e92a4cc6c89c0cfe1d489394fb1821a9f63ea9cf1154ab39c6520cb9338d71af514744f95681a522da26c112947666a4a8e88906819ce40d3195a327d99c8891d3055551c6941511558fa448ae53c6c91a265ca9214e4f932b4a8e5b125278e87149e2295b950a9b (by decide +kernel)) (br 63 (chk 9 4 4 2 6 23 0x095c447547d0d42531255ae629e29f2c45f44cab39c6708147d4a4a8f246a5e35d554fe16233371c4894bd3d47c9ba3e3ab14f119d568f05b8ba8a9ca1a4c53991a3e27cf18ca9c4d67e848d755c8152e4679923978f34445f59d0995a269b13748c29c9f81a2e80a8641d6d1d358ea3956140494a8a98c7d3f4bd55859034fc4fc814a4831d4615ae47431947115ce71dc8f42d3650c4b19cb3a9aa5a0621a6d0b95c9c529262ac834d51940c819ca4192680c4c67479494d64e8ba864b53f4d513465174f5ae55c85a02a488e8f20c5b56d430ee474714c509445199f93f2966a4089511c7d4046da49065bcde214ead70e28ea8e8c90a89a86e749c4c5ae40ade49a4e97abe898ea84c0c96a8a8e82bb5c15aaa78a3a7514d3d26b512ac5452919a0ce32b4d93d40458a6c631ae95174892642993949d4b31a4642a3e1635147e063ba33634c55f20d3f53c6ca3a9697ace214a197239a124c90a831ae56214b9a528dac6a5a3e86a468ea125349c47e6e2da3a8da4686a4eada6491a5a45e3a84a1a42a24951322f892559021992a46ace8dc043ba0682abe8ea4e6b50cada4e79a3e39a7e15689a18d69f112298ee3e8aa83538caeb (by decide +kernel)) (chk 9 4 3 2 6 21 0x11f3ed0925423efb52de685a0d5b3046b106359824f9e69e86b1d4b1194a5224997da328f2fc888aa9ca3a6097e2391231a9c8ca4e9a8c294a22988ee788b6c2c711f51e8b9563c9064988c9f68f2944141d4318489264930eb1947523394e2aaa0aa49121ae5fcc4c24651d788fb8892b524a249a6c50d514c51926ece9fa9d0a1ae1ae8d45ca542982379f6ab24ccf49c9929e33a7a85a026b8e24c9265fa3c93a323153142906a739c6c49d2b0a679b5c9545c6b19d3e55a2673919224653948514a33c6d133149917e6b8732c55f296324ca7f0b05912c519b98244a365aa268faad1e23288a6a4091e99b5d1349c6b9ce5fa1a99a5e938be8996d2b10d46509468fa2352f49cb9232a3a1693aaaaccc4c13c4988bf11184d74299d3649d1746d1f4253126b1907293f115955d62a4682a8a8fa1a9c84f91f5b9389f0ce939a46ba04c18c9124e55b35d1b1250d304812ace53cd4749cbf39d368553c0c308e24c84ca0c3e92a83a1624a063b9e50924c670f219cab50c5b3ed0940c7944b042b91a16c4485eac982399c48d10e4e49a123c503435274fce530616854f96250c8359c4940c6f1dc8ea3640ac699a5278b143b9324a9072727cc111c895454eeb (by decide +kernel))))))) (br 96 (br 83 (chk 9 3 2 2 5 21 0x08aa1ab39ae889c6890f2810d4f3475311542bc9795a548f13197a0a2dc6c6b25e7da963791e838ae358ca25a1e7196240868902beac286a367d8e47d48d014a48f43d094a86b10f42513054c51b23a2c8d6989e45510f7da069aabab0a364156584a2a35a554d0d67d31c9c455094355635a1e16d1d1a4ac8d288d7c6345ce54bd114251516cba891ac59d351a91263a660a3ac75b9481544651553125cf21ca8ea0a991547d5886b4151747d0956d2708126656b5bac9f35c1ad3788a1e4ba5ea2a928fa2af34a91e1d695514ed394b14551d1e5351da84a028e9ca55d345b21f31416367f0d638d4b18c8f19cab49c971acf327e5e1544792e794e45b1f5235882dc3d1549d4523c6b256f341c8aa4e37896a58b71b4249f40d2a25681a5497224ab16c5124c8f48d0946e0b19099338b69998e2229cac284aa291a1a25df6854646f0fe1b49720a0e8ca7e3290a869f699a251b829c6408930fe32a36369f43d40c9ba0432a5d62102838ee445194552b2147d798a6971fc6b12ec740d2a9b (by decide +kernel)) (br 77 (chk 8 4 3 2 5 23 0x00d63fa624886b4c50a7da3238a1ac734d034dc31d3740c8972a567dc146f4bcf30d29ca063b882999121dc7f1bd034650d3ed2b82a5c8a932448da469f649c5b54cd34754b1dcc735d2f0d69f86b15d1581a1e498851ad4b3f8ef3721e999168ea7e948863b90a6b98f2b117070414289a44ac30d0d649bec8aa7244c660a9f38c7d0694ba36999e6b512d1bc6b1dd274f92e1bc991c5190d63fa5683a7d137990271a548da0a72a96415f652cfb87a921de2a81a1a8c84f0f4338fe8da26ed52c98b8d1941c3ea2a8b3ed1e1bc7f2446923a8c8ca94a1a7d92234a052eb1 (by decide +kernel)) (br 71 (chk 8 2 3 2 5 23 0x00ca8119c731f46f1dd071d5314cd1d0fe36911474f2849f6839a64b8ce9922455464710e74de661c495195154250d22519a584566e3ba33131cd3345d07424711b5173144c8b1cd1d41d153b50145cb547c8924c771e6364b91a29a878ce3ca8a8d4b415d2a358f2717dabc2343714d274046f47c710f469449da8b8ee4bc7920a49a1697a1296b4d4745d0f7d8d3264574aa3283a7c38a5e36a068d9a61123babd0b40cfb2071327cd335846a3eb38feaf2027da9f1b11242a2c8fc0c9734c81c660aab11a578e28ca96378fe19ca189e389d50d1a49125c6f40c7f55a1e21e89c650325d164650722c769ca7145d498d90f38d0751d2d43497245f64349fa068ea268f8ea8d94ce322c94a3b0746616b1 (by decide +kernel)) (chk 9 3 3 3 6 26 0x004a8ee698f2d71192250b41cfb4cc990e4638987f15d1f49d1941cfb42d2a9719ce31c49312b2444743c5f82a323a882488a62c95f22c77465e6939a686c35291d48d50d3f15c5b4ad0f445f61ce169724c553ad2a72a3a339c6b131c3f92e399167da0a0ea7f1c45546493a9684a0e829f691a324b9dd221c5111a4e54542c8d27f08e9325e898673596a993ec9709747cfb3ca1a3885e3e8d2328ea8d4496244c46e6a4063eb68faa2a52405174bd2d2aa9fa0b2b4cc1992e3a8ba898a6388deb99d71f79a12869dc14de6359d70743c4692d4bc914cd1f236229fa92948911f4e71fd0f8ca8a1222bd1e1a8387d50d0d554f341c8d8a92b3cc6f56d1541e4ee312d536622350f1dd074a49786a0a5253116d298a9438889316c5384bed2aaf1051ace34683ed05238a6af31c72a0a20869a929ca4f1f16c3d394634ccee8690b7da5c47d2e328e2318b695a3439a061dc7114d03469a6799ad1258aac8a92e42a4e4bc533cdf61250583a321e7154ac0ae3e95c4551223194d44d5153b98e87a0669a4e41c7740d372bc7f444d67288f92ee534dae6250b8686b2bc71234d31b479545117da332f14c49d031a5098f87735e5633a1a758eb25c8b8391549d458c9f7054482ba86239acaf1fc5b41c9734c1e71f4144718d293ba06a3a2e2d9a685a1286a8650d3983bad0f10d968f24b8ea34c6b1de12798d31ae2a8892f879172b92b1cd4f13cd125296c56165654d4164e1d6428ea48a132783bed2a9f (by decide +kernel))))) (br 121 (br 83 (chk 9 4 2 3 5 22 0x088c154d3c51d41cfb5251506b8ea564f92a759e24be2ac513ea7a5e2fab668a2e8aa1e415d6a4a368d1021051ca7abea5e71c9d1556d712aa2e4ad2f11b1b2245f204e345cce87c6435a728aa628da6c1635195a2e4c5054745f5ad634bd1f345152568fc64d63e89ba5e8eade6b25536525538cd44e55ed17254e326d0364c4311e42a0aa1c7c589c72b2969e9e64e256a6a6a9ba2a8d0833c9a29aa648913f0121488a2a9526e95c15d65345d2154323a96cdc2fa6c8f18d6338e1e2c52b2a69aa9a42d449b4153143e367f1fc8f45c4d43d3d728ae419f6248d218c831f44947c8f2c5334bd171fcf24291f4e56d4cc852e87f4ad2a256024451f4ac8ea3e3e8d230a023ca8693a350718cfb43e0a3954b405494b53354d0f18d314bd038a882ac681a2e2492aab1f50f1e6320cd0f4cc952c5369703c88a8aa4f11405122a9f6628479e4fb12d4b4e51a46d014d4fb4c8772963fa625d1548f11a93a62fb1bd2a22eeb46d190fe8bcad62af (by decide +kernel)) (br 75 (chk 8 3 2 3 6 21 0x00d32148ea5ab9a8eaea8a8aad693bad5322c5892a809e28291622e332b1494752d544b126535405d6079a89163a9165687a0c5b11d47e928ba4e44a7a47ceea9b4c5b4ac4aa0a8d7591747d01474771f48d2251145a33071319aa2a8ca2ea18ae15c834dd1622e5655a3f1323e3c901475114148fa0a8b40da6898c63f9353b5051d52f5bd4b44e56404b124475514814451f40c8519e32d7222788f25ca0a8a93e33c954690a58a3e26315405054bda62628fa6a9ec55010928ac152f5364efb20269a5e45d4b35c674dd5b40e32448da1d63a8a90382a2649d2f414e53c47944cb1455f61a4992251345d1d454f113c811e4b110d168f1157da726ba062391e3ea1e4dc8f89a5a4154715c4d2d46511c8f3ed134545320c7f205624aa9a9b (by decide +kernel)) (br 87 (chk 9 4 3 2 5 24 0x012b54d9333c2f1cc5b12b22c7144cba4693e3a8b6a5c5c8299c239327593e0c2a4a6248a54b145d453951d9cae63c8998a8835353d52458ad6ab5749993984734cd5f47c8d2c4491d47d264c5116954bc38a7b0124e339511d48b38c6427ea5a8a9c9c6cf05958b6112559c4992368d454f1899dc8f8ce19c52e5689a3f4759d0f8892d808899dd0f19d2b8ca3a1148d244678a84a9c54d474674f5012648912a2e9324496c5892aaa8feab93b8c4b4f14c483295454fd2f47c62c55131ca3e93e5892a8fd9ceea1a1e29280a5678a627720d1f19e2e47d493c52f20ce3405174c4b10ba9509580a8a968fa8a922588f278a62995364efb12b298b69ca669388298aeb4bd2b49cb13c5133b83349d2b1d4b11a632a551338d0627c8d45a3307272899e28a962b1a5e99a1e8b8961626752c834fc53224691b47f4050545427a7e8ad0c3bc7c9ac6c8fa028ca4ea5c5cf144d5645d131944f1e471224751b47346ca3a2ea1c7d3318d1629aa2a369ed6d1f4b482aa2b5a969fa86bd9e28ba9b274bdf63c48b4ce0e8f (by decide +kernel)) (br 79 (chk 8 4 3 3 4 25 0x07f49c5b3eceb4ad0341c95a0e719ae7da6e8c88d2ae4e733ac4711e4f0ac1f26c6f10c5b35cfb455071ca339374ad1f4454b20cd7a88d27f17ce311a38a8a349e24c9ca35d078a94b8ca2e7a6b075a073103fa0e5645a2e879a6f18e9122d9ae7da0e7688b3ece343c719fc3fc9d031d68b9ae44a0e7d9c687a069687735cff3d47e2252cfb43c494bc6b19c7da0e468fe9796ce32e48f8a89bb5d1f454774b52719d2b41ce38c9e411c6b47c9b23d22454388623f8b64d91e69c9d5b40c4dc3ce38ca0e4c90f50d3738cd741c8d4649fa5aa5c9c9b13693a570326eada066b8eb9ea9671a567f888911a4e323c93a5aa5a668aa2e2fb4e029513745507999a67da3e95a3207fa9a6a55a8b371172b4bd1525655c7e0641dd61dc850dc434fc674654b54d7b2a2fb3ad2b41e4e4de1f05 (by decide +kernel)) (chk 9 4 2 3 6 27 0x083a6e35cad6720f1d2344cc5495c7d0123f1946d0f0c64a8de2792b15d07145b8c75014651b1f50f45a2a475314552743d1b2550a8988d9a2b7aba78ac4854651544d0f49cfe2451549d2b46c8e9b40c33a961dd371c53f69a2623a69c44671a54523a2644e51d69a6a768678c9026b9e88e4d52a4ae0a89a024ae36a5234388999c4d38888676a3a8ca0a33aac6991a2f8cf154589690a4aace24563114bced46422c7f4fe730527e42c5446d3388a6ebe8eaafa2a2c633034db5c1e63a788ce9791d4bd1f41c751dd19204f140449cd33c44940d172166e408c6219c74b1bd130e62a89e3290a3492a4660a40a261fe3e78a028b20a88a1e78a26fb1274052a7890a888ce3fa271b528b54147d3ed152353119445c473fa1e7d922418831d4491a516955895b51d6724e59d3f1c5ae9ba3e3bb4ce345c8b9acb11d55f51d55544774d511389caa4a9ab5a0a9ba3e4f54769a367f22e58a6693a3e4aa368ac0d1310a3f9a682ace23a3247e36369e22373f89a6e81a2d564cd2d3c54349ce32332f154fb41c9b96b1fe4e879c67d9ae83a37051031250556c7746cd73f9f683ac43f8928d9f683ad4bdc4c13e3aaeace8caf6a388e89a1e37a068da9a8b455368f (by decide +kernel)))))) (br 131 (br 56 (chk 8 3 2 4 4 26 0x069a22898f24a9d6b524c4ca221d51d0cc831b42d124451dc5f1846f235367688e4ace5625ca02132bf4fd192e5e249a2c2d511459a69fa3a829c6979f67ca1a3592aa2a143a9e242a2293a1a699f69131c42a7e41a028fa8a86a3a2151f475454b539a1a2e95896c44ed1b5574cd4d4f51f3ed0d4064e19cfb444f92145b1e2b191291a322692633a56791b5056382398e8b9c74348d193c475c2d1662a7c3aa8e458eb809291d51d1f52d44d2f48c4a8f2468ba8997e8da0aba96aa2d0c4ab1444516419a6628ea7ca8a94d74c220d054f4bf2668ba6e86a3a96a7af90e738c8f82a4696a025a8ea8988b5889ba2d2323d2a49d0d2f9c94346e3231495a54e31f2fb55441c151993823cea468f2759f645a229e98a91194992d5e2af (by decide +kernel)) (chk 9 5 2 3 4 24 0x10b24ca52728da3e84a3a899365a8ee82a028a89ed31e497a0a5a962272a6cccd3414fb4244f10d363c8f944d3f0674b6c288a8a2e8a646a5241ac4239e4a49f2d3476168ba5ce329c198924492696a3a8a8963aa2e8081d522bf4f4a724c89a6a7e3b8f244d1d39cb12244466737359c654c8fa1a88a2a91425174a5f6af27c244b15794a4b5c688902898f24ba6e1155250d4f5014166f3338d1b4d87ca32a52d51d1e48158d0147d156989b1e294ac50125ab3a949f476168b0a7249f25fa36478d6578fa2bdc64a87d9e28aabcd7474e3184eb21a588ee7d9ae21a562da5c911ac831a2809ae368c24a95e4b9e232a2d1a5a8f94a4d74044798f2f524b1474eb46d0d2fc8da7ea29e294916b527c8d0614593e63a544b92245a3663c561612263c6d132045f38c6b2546b88e8a9024f9132fc9e6386511cc753529295e28b4d8af4248b0d6898971ad0620cf2a521295106911b43595e448fa3b9f66b9230545432a0aaea2b0117e831dd134cc951e529515f28fa9a3490284a2a7da5e9e9aeb569888a5a309023c92275a5c958f2a72247ca7c9b62a64209a6a6a7a9c8de2f8ee44a324786b92647c6c6b4252f574e325c94a128b9f68fa366ba328ea0a75b4c9c8fa47a3635c9d2b0c778aba76b02ba9ae75a4e8da3b0b5291a628752e5152d5234a47d1dcc523c5252b4a5e240afcd70ea8ea1245a7a959ae6b1c7051ce8998e829c64ba453626c8b34d2a28693bac8ba0c5d47d2f48c81314794251d2bf2b4651b3e4e32554e27a828ce5f911244d175a464a50d245057d92b8491f2738c3acd13c6929494d59cc72251588a3a479c67cc2c489e2c522aa2c649fa6c789d685a2d3e85 (by decide +kernel))) (br 141 (br 71 (chk 9 3 3 3 5 29 0x00489324094e6ba5467404f113233a02bf45c80bed1d4442a8fe769e23b45543cd71bc8d445512d5458c875514ce8ea2eb112a7897e4051f40e0a59c73c7d11474e535d4343d6259d3d444751dd534051f578d7254bf45a2e49df62f2027892d405f6429261da063c4e510262a66468ee45912ab45d1f40c7d15cb5264930459d4551f51f489265a93246abc735fa123e8762c8863794a49e869ea9e2b8e68ba448512499204a735c629a70112280becb54452b4d44c790ee218da488c62891a3a96a7ca021134149e8ea027c9fc278ee8b40d3f1dad720a218fe6745d31234828ce5fa2e97a14b5206953ed5639ce53ed4525532498e6444f22aa5a92a62a5e94a8a9aa86988ae3992699afd050ee808ae49c4c4a8eb1f22296a629ea52978e6448ba87a7e49bed5e1f220a5a9ca328ef713b53d9c8754764e39ce557d054d5198192a7f0f947c96419265aabc879ca2496a988ce1ba3a3b9063ca868b1ae4ca2293a3a72a3e419cc939cb173ed62711da25296be5195153550cd74a9e24d84899c9b2d4a3be5335154347d0335d7e394f244478c65334fd294c50f35d1d395630b (by decide +kernel)) (chk 9 5 3 3 6 21 0x11918c891f4cf19c933ec7f226388953b92f255174750519d8e8591952446cbd314747145d4d3150b0de956b8651c438a06a399c530ea389dc891bc81c643bc5d0b0e6f15faac0b91c4919c9f64f1f58e738938292a5a8ea12b6f3147d245053b9051d51547491205ae3ec894e52b3389184ea1903559125a99c5742c8124d7e9b0fe46936628f22d89543d553c51a3992a769a24d98f4d16c7f396521e48d20c938671e51a449363fd345b88887a574d39ced47cd717539444d118a9512b458c88d12c6f124611048926c7f8ea2a0feb89234d8dea8a330f40cd1988d1829f2a708ab9ce54d4f14050b3b8674c4952350b6b8418ce5a92272a3a7f53509454fb1624a9f6cf18c8291d4144f5892285b5d3626d26040a2269b95371317531136d749d0b47c79254fb2458e24c914547113633a2cd711751d275151350da675a5645d1620cce738838fa066bad4c55f852e3e89a3a98c04914d5153c4674bd3d415232b68f812c8d49d2a82a5f013b92648a2afb11287a3a11d2747ce2a291a33a0a3e9228a9cebf5785b10afb53cd14c4e735c62888d84411ccd1525453148a394b611485316628a9e49b0fe4698a18ceb88a0693ac268a723b88d4f49b18e028aa544c4fe93936f90418fa8a9fcfb16ec6b12128ba06a4a2a8f95ebf4154e99 (by decide +kernel))) (br 136 (br 71 (br 125 (chk 7 2 2 3 4 16 0x004550926c891dc991247947c8d12237aa236a0a448ce3ca5e46cfd1705519d579a8e2428b59799d172345535c5729c973c90b234551c52a21697244551c5624dc3c19e1e418ee2449538c718af0f47d0538abc849f28691232a026b96aa99134bd6327c91155479693d8fa0a4147951e2a1e61ed3 (by decide +kernel)) (chk 9 4 2 3 6 27 0x00956452f1e575575154d573414f12148d4f4534955553d455199ba1b0344c499374f54a469028ab4c6f07f34c572346d2166e4189e388264ee1f8962b9268acdc2b9c4794649520d5e40d4e4fd2c4c4f113c7197a0a1e2589ac97415354bcbf4366625e589f29ecdd4d13d1d43519071314ce8b8ca238c64491a8ca96a7afe060e24885697a8e78b4c78856978da31a8e9babc8b9a7031f29789a3e50d2d4aaad0f26e4b67e429ae9a8f11ca3966a8295e1b9c4b1344779984c457294b172cd6063c52e3953350ee2ab8e642a0698afd3f4f4f11fc6b2950d0e31325cab4144bc7da644d334a8b50ca3ca873d43d178ca2c6ba068c91a40aba38a6a8aa861725ab4d2713ebd90a818c6a7a2a3961e46a8e671e24c8e28ca62a987e258ca2190223a8ea5a2c975f881cdd194348d2d47d555621a6a5c9cd759d3f25d298294313d3325e5e3c469cdd4724c9faf63696a55ccd2f40c189a68187a488da9789a6c4f9624a86ec390637a96319434b44b5ec17a9ab1ccc8d20d155790a4d88c92a528c64da7a8b454791fd4b2be1e122418c6368d652a86448fe4aa2eab26d0f1ce4e53b8c7c8e5454551ad032d49a9e281aa32f26c96a6a94a3a99a2a42afc3951d19d333ba0645ac53f3466eae8b12fc8b34d2f4d63e0d358caa5aaaf35235294b55d1f4854fd5127ea58c92d868588f2a191d4d666a3a7ee53e62649cc544c9140ca5988488f24fd2d0f25b2740d2a26267296558f233a62a6a8f27455c70b (by decide +kernel))) (br 76 (br 151 (chk 8 3 3 1 6 23 0x00135a59dd13262a191afb49cd30ee6b24485c3c5f1cc912553371a7e1add6314477d89e214b6699e281a4e9f1c6299e23b8d6498938d67757afc8591f4ac98a16774147f2c4937594a899ca868e662862a0a9f1846d204b5234af2c47934c917da5c5792ac70ce82a6a3089e388e65a8ee26e4296a84a9f0b729624aa725f8d6d70d6ad9e2718ce135b4d4543214731e26b35d3131d3f52e561798a08642a122da5c2f1dc6b2bd4b7da9c4f8824688a1e92a9689e7d962408e28496a698b55f9ae3b98e9b (by decide +kernel)) (br 51 (chk 8 2 2 3 5 21 0x09b1f55513681a1e489164ba72228fb2b435313455129c7f5b4af3c48d1c49f3592e58a6a8a96b3d1595ad439ba524d6570509f26cb18786b5791693b8c1fd4e4b8e25452755e0aa69a6eb13645a06aba2a9b9a271a8e3ec2c2d4c57c9c657885aae99cc49390b0d2bd0f758c518a42dc53917c87912578e29b98a3d26e565395b1848d43d164cd371953524505454c5819aebf15e389366394e6badeab9a6a8862cad5b45d3545453c3e7a5aa16fb (by decide +kernel)) (br 161 (chk 8 3 3 4 5 21 0x1f671a0c5b3c8da489ca8293695c3cd31ac828f241a2ceb49c451f5629e91220906388ca498be4a8f239841c5c9b19516cf2169ba2e938d6ad8be3191609e15a7dd695afc4dd27395c627a7aad91a69a268b9e27598145cf14c53d38d152352b09c4f7d92214c7d18d7eaf085105367d8ca3c8e25789b4ab1c0c6a51fc4d418fb3951f22e0a5a8295314e4a620916ad9a683224af346261fd62545052d4812150945cd307e8b2172b3157e971065f936369ca5889682ab62fcf949cb14b8d60f263578971add61d69588e95414854742db949709595ac44f9e5373fa9c9993e43cc54e53f394c79584ab1c9325cc522463c4d057d8936987f31d3644d0543c4f4ac9b4597ed7 (by decide +kernel)) (chk 9 4 3 3 5 32 0x04927ce53e4474a59aa6248abd170af959f66789e5fc3c86a5639a2e98c0cd731c25c9f7d8d687b4c9b8fa4893e95ab69b1a62d8ee71a1a94a2663ab6b1a5639a3f0b12a829a65fa5a98a2e85bac3f8d62d916368ca3c96a39a3e24e8326c7d1ac914ad7e57a0611618882448be3ea0c3b8f242a1e2d8be818fabf4b8952bd8e628973ad711c62d9fd150fec50fe9540d4e2a269a66971c53f255391ac3fa569b2fdae5465a8ea62833454d565093ad1f4550343d054f4c54e489234818f26ba62a738c7120663a7c1d72d4a68e89a069ea3e9cafc6b9ac53a7a5f8d67dabc6bcdc2be5a8ea525aa2a39a7275a1e5f8d6818f14fb4c2d8fe588da3594e9b29dac57a06418fe4f84959c9f1fc9bb8d0317d13a590a1dcc747d3317e72b4cb89068ba065f8bf6b8ad1622d0149c4f31c7f44c34d039bbc4e34c5360acd72352e0975892b374044cdca7cae29fa8f1338e16106771cc5f9069740c8b24d0b0d34ba069f4fdd60d3418fa989a244a5c8d1c49b31c45e1e8aa269fa3e3e8d648abdf757 (by decide +kernel))))) (chk 9 5 2 3 5 28 0x053cfb106849f6899168fa7a989ae8c85f8c23398d3669ad5051e4e3394a59264b8ba104914a51d1842f1cd391f489345a612241a5c67204891acfe1e52f9386ba62e53c5274bc513ed0f205368c9c6a51c62695a9e41ac6a6882398ba85847626e544a2a8ca1a136448ba2ca2e95a07134b8258ca46907131c519175156b889458714263e938834ce0a0ee974a827a9a38912978de418d73f7d9d67184de4ee554485c0d1711a8b26d2b35d7eab0891c55522cc743e86339c63ba3221615d0ce34dcfb1de9681a4e08ba1b8c8325cc71dd5140cd33ecd71f6958e31f23e75c9d198298a3ac972247f24ce326cc707f43d2926e12718aa638e25340d274a947147729c73735c26f475356d52dca71ab6a8a1a75a17330d1abc7c34eaf171d69ba62a5c9d531d72b156719d687a4f430ab26d0322d1933a968b8a74f5f8eb49c5b4dc75a16aea4e8ca56a1a661dc9724c53a7afcc735c9b434fb10f4e47f2ac9b4ccce7da1ae397a7c6ba3e358c71ae8684a1a20aab52c5b4a51d4c46b3c4fe4a8bf2547f257054be4e27ac2a95054fd038c8bf1ac7349c954349f6293f3e4952250d38d0511240a62e54242fa7d3625c5b27cc74a5312350d1cc797d85b1b427c5f1e51a4a8953fd0dd6a7 (by decide +kernel)))) (chk 9 4 3 2 6 27 0x0123435034d4811e48d1f49331c97244e54dc9fa8e1fc8d1f47953926e31ca47e6669a7e34e266ba1a8a92739ca73c48524c8f4dc5f2fc8fc0c93b4cd7a59ac89a3e8698a25c9f2fc93214793c52913ec587945395054360684859de31d44d1f435090675393f0335cd72b16a2da63351c43b144654a509234398c62da7c7d13c853c4ee499ce4b9a69388534c952251f2bce70894f8ce3e9222da1e975f92b24d8aeb296ab94e9a9354fd132bc9f19c4fa44d12c5314b90941467759e25244b9ae5794e49c04f119c794252921484a26488f29490ac587848d45793444b60268a7ea2c354d3c54723c4f92a46a0a4792262c2531202e315e4a93e27d4f0f93835a4eb392a4f9af0944cf169bec47a3e448ca4aa1e2d5ae63a565f88f4b491789a248d1f3ec96a5d134ac2947d72b1c5f92a63a623fc9e0243c9327dc612e48cb4e31fcc740e1a4d473425034fc6b44ce531495137879ca48ac2e32250d31e2b0b0589c62089ebda06959f66720461424e72624aa56849f6a78792d4c481a2a7891e8289293ab68599c812450127ce30a78793e952070913cfe6b8e33b98e3ed1343cc735da69b (by decide +kernel)))))))))) (br 114 (br 91 (br 95 (br 78 (chk 9 4 3 2 6 27 0x00c70f08211f4c51b292053d389d691c24f51d442a8b0d4d44a4e25892e8b9263a8c627a1a87a7a9aa4eacc147aa1275a0243c973ae56ada46505012c49782cbc27a5ea1c24f938d531d5174ac531d695c9c4156d2398a6a5c92e82a024244da564ba34410f4851d484c1527388f9504a292e75a7a86c045ee963893675a1e4ba4e71a7a80a470940d34b4a1a23e93a663a91ea9a833128ab6a89928289b24c732e271a3c3591e8fa668b58bf48fa1a989624164e9792e719a6a5aa64ad011f49994669ae28090a3ec36f67c8bca834b38d014ad278bce424da609e8ba4e2fab73359d5529c530c64fa2e9ba4e49c9e9aa1e18ca3989ae964a5360b14053741467ac8e3334d51613f29405052050d59d530872722dd624ce347ca719c6349c97a6aa08faa6a72278d2939aceb12e9b22c4d9d75b95c440791f8fa7ca0a2393d3d4047517d368b92b2e5054046d1c4b11e49b49a3e538eb0ad331c49b47d1e2e41c6529a88264a721a5f3314f5051263a8d2b111a82c044ad4f50cd2ada67114593553445c7d795c4933d52726c754045f4f5031b (by decide +kernel)) (chk 8 3 3 2 6 20 0x0023a5853151a2e478d13e8a230a6a7507527d1f45a5e2e9a648d1f1f4651d43a47a948630dd3755d2342c75614d47aa131b19c2166e86a468da3f155191d21e86a6e8fca45b1852738c5d45d2e8104fb5d162d89e3887a1894e938ce6892e3090b050e64f8e20a6a293c9f0b51f1e546408eb4ba2e0aa3aa2a869028b25c29a8a1f8eaa315bb0a7c35c5c7729d92829a28d0571943b40a5e2f8b645a6e75a728f813c8399a3e9c92621a2d2f38c1d53d40502eb4f8c23d4e9435112b8c2ad8ea97926b0a1e9baaa84961869ea808a6cae22814ba36253111d51d2667923c9325d36b5087a668d1a4b5114551d5163d8ae05b3ca5228936479d2b5455391c48d07313e3674a721b63a88a1a8aa1e8b21b0549a3e75845a3ed30eceb43ce926d2f22e49a5e8fa4ead9d2b18e249e3a2360a88a8b2b4b94eb1 (by decide +kernel))) (br 88 (chk 9 4 2 3 5 24 0x0022c468fe7aa8a348ea991947b2047938c9c8869fd3a75a2a8f8da3a94a0f298a0a3a9ea8e88e40a1e2da946d27516939c64755547d171e47b3ad2eb9057a721d9854b959c647e36939d299a1a3ca9625ad47f216a596d153448d1ace34c84d1fd4a42c7334c6b1e45b1fc514cc3387e238aea286a3fa172b0859a48114479124e6a51b5163cd0f53d3f22c529323a8ae40a2eb78e24587612e7e878733fcac4fd0d3a4654087e3493f22cea8aa4e4cc2d2e8313338d1f56d3a264d11c4e313d5e13ce33d9021d8fe4fd434ce163d48315b0ec9e6890656c831dc3b9e9ce36103374549338dd604f3f9c682932eb3d53f0ed1f10d3f4e9444991e4719fc2cd14b83c88e7503b349022785e3fa1ea525c8f92e11cb51dd15146e30b1377aa7299a7434954eb45a3c409323686502cc5d1d49dd61eb3123d1f8d84b1ac6d14ceb4751120c338a6758a2828ad0d17e568d104731dc87a36418e62d9d6993f879235371cc7726546a71394e90679a0a3a93254c994dc7512b1c50d4f4691ec9e36a6e79a368a99c83878a590d8a8f28119c995191e4cd0f274f359d1156c2a8e2208d24e8ae40d2c46e567c8f39884788a0a7491e610691548d21a7148e6641a37390aa85a462ba1e1d91f372624691e20c541596a2d8e2749fa358f2479d51627e2f9063da0ae35bc8b1d5154350f08322d1160d45b79e69b8f693a0b2b1024187e47a923c94343d16b9a563ac2d2e9b (by decide +kernel)) (br 116 (chk 8 3 3 2 5 19 0x0af28c9711d49c8395a862da3e4ac8f4dc5b3ad2e075958b67751a669915f518ee5792ec1025eca7d888eb1fc9583f8e72b19e4e91a6625c7948d2945a0d3728a11c5384a7a3089e8f4cad4459d64b886a3e7512b27a053f17d0942c7925d4630ae49e82a165a8f2338fe9c809f336ba2d1f5c93341a0223e839383fc9ce657885a7ea5cad2e75911264b542c0ee51264494fd179b9067f2048b25c4f47a943ac794053d4251f4c91a13eeb52906a7052a05314148d4049e369063a8c22d6223044f2945b19c7591827a648d15ca52e4278ea2aa04409e5464ad4328695ae501425112658e4ac8348c5b2664e03f2350d9f91693c2c6310d2e9b (by decide +kernel)) (br 130 (chk 9 4 3 3 7 30 0x010d4e5451941e93627d454d388b0aaaa5a6ea893e719d627936bda13294e54d88ab2a4869c7cea4294e1b85e38886468f28788e2f926419a64b89e63d2c718c741a5e9ba1e538be20ce347c5f3f88e876b0a0d2e27cac8f08395a3e2791e91c6c7e90687a6e8aa3649a862b8fe3a89e369374cd1e8b256868adc350a8aa7a478d69ba865151671a6da26ba64458fe8d90a3ac5324c6546d1e3d9ae9585b19407c824f9268d88ea4e73958f6328b247a1545539464b9154346d24c5353923a711950f9588621e614545517c779ba4e1250158511534931561a8d23c9704755999c3e6e4ba82b08c743c9795a36854db0495926278e2338623c9a2869c64b8c24345d13ce335c7f47c8b25ca342ae46b94e93a464b894b453d22e2897222d17478fa539064f947331fcfd12f50ce64fa6a41a9e5198e3fc449729aa19e441ad7012669aa7aa08fe80876a1c9c1fd5f4cc7b49d35234ee3194e3ca024047f4191f1b8f8771046327c185d67f404af10ad1085478b2468eab08823ca2ca325d2335e6e3ac6b23d1f1ed2320c7927cb91648b91e9fa5dc61dc7315e939d6404f23a8929928c4731c4f2e4808f288a2c3b85e9f83ba648b1569a3c86257a0c9ba5e561f4991d463a368528c1ec7530a5c9f26e8092e279c63ea8a8ea92919e536a521a8ba724593e9fa6e0e23689e298f33d19435a7ee347a56194851b4719d68da571112b3191a4f8f70153893c0427a02889c4c95053623739535729d (by decide +kernel)) (br 81 (chk 9 4 3 2 5 24 0x007f42d314b48b305154d47d4ac2168ea1a7eac2888ce3ca0299a372b4545b4c82147a814c4c122d154d48ea169ca1a9aa672b5c9dc8d042a2e3a8496a4698a80982278e69f93226645ca49490aaf932a08c2ae499a6c7509212629333d584f5a58c11452f48c9323571564f54f5014c4854e45d3162a8885369699a6eb5ca413d6f2048b1ee96c0a6f1d0ee5c8f28f96a3f8d69bc25614e5119591d48d01304c52d49d2648d52c8fbd52b8db5c2668d9cd029c85b1941acfa0ff37628a6648b6770209cd3a328ce814c87d5c8b90a24c8d681429394549946a9c0e2650ad37554fd53d1b4ad821ca023a8e27d4245f4c93a2222198a808f64f155371d51a5287d3c90d086ac2a7aaaa0ab2c1404fa1e51a9e8be994c4f315c7b1d62a5c8528ea79314653248d504994550a4a5413f55f3cc7529c631dd2d031a234b2e462918d685cac0fcdc195323a90a5c91a31c35010634a50d609e68da2280a7a6bc55029b08185a72988f65a9e697 (by decide +kernel)) (br 151 (chk 8 3 2 2 5 21 0x000e68898a46992609a2318e3358b6454e323d726ba7c3f93e718c67595e3981d4f675a6e6138c5942c731a4348693f90a7193e6b2051ea51c68094a3e8c68890250d1f3ad3349ce31030d4e45798e75a5687a4f0111f1135a744ad4b1b43d4dd5e6383fc7d3d3d4e724d373ba1e698be8d89e23a8dac32b4553342d0d4450147c9f49c4743d8a1ccd327dae9c89e8a8c2d3174810ec9f1dd3d49d011fc1cd3e1da7e3f8ee93c2cc58771b22a80a4e9ca3aeb38d1e9914b87a7e3f84c543534fe6b0e67b1753f52e568f8879fc43cd734532b2a1419e56798da6ea710b2e5012e9a297 (by decide +kernel)) (chk 9 5 3 3 5 29 0x001556365296d8579077516134d474949f271525352ae287498ea9a8bb04f308b195351f5324e8a22ca3a4f94e71894a6b0f4b497474774dc448e9a64b9c6b0a2a9a8fa1331da4a8a5ca2e84b443cd4360972ada6a23a53a6ea6b0652aa98a5a8e225ce33ac932e4a7346124765a7c9094a54a4e81f4854c88b25d4a83182328a652916368c63ea6e3896aad92e9b2746093aa788cac12d4ac831dd3253c74fda498a3896a9494a4e9f22564ed351553d1d88c7c4d9ae4ba3e718ae359262e94e3a8750b63e8862f87e3b8c2918da38b0431948a64b9c63aa6cf3314a7468a25c9f20b69b14d35174d338ceb4ad1b184715a89723ca747c9f38c7192e3d92631a9a9591b4ac9738c8d56d37114e8b911693a0c7329c9738c0845f999c64b94e8d8869b52cc41166d184a75348534ceb4b515408af2b68311c5b35c7b4ac2d9069ca2cc726c39a528e87a209068109b47d093ad172d8fe1a44147d0695a154a6488b02d23d16938ce9c9a6578e6610af50d0fb88feada5653a4e4d9ae6d15e7ea7265314a4a2a87ae27eac2849a69c8e61491568a1532424a52e42e5fb314d43d2144fa3e91979a0b22b8a0445d7143d237c9024d88e714e443d32389366ba6e91a73014e829a993e61209b7ca94b90413f8ee39a8a269af092d51b40a5b6147d15474a68f945c719ae511849721e8da46968a6359064f8429b5296a0ba5388239a963a389928acc44090ad115b9392b87ac675a1243d09a6ad6264d78da5a8ac04f33d (by decide +kernel)))))))) (br 81 (br 77 (chk 9 3 3 2 5 24 0x009d18240c7f454f24b855114c513512314f94893a2450a2fca74553925c3d1fc9d13a7913445124dec90891c606428be27a2a155222260a4b99e1e445155151248926248a75054e5292154e3ed230fa359129c8ca828e23cb1c8f1bc0bf6f858761c86281a0a973cd828d2d41ac6740c633cd054ae2214c4518d3716c9d2142fa16678fe3792f11404f2a52e47985719c8b39c914ea2a4b8f252838a5c8b39c8f29c7946ac419c8b16c5f5a83d8f560a7a589229bb5c8d4548917c2b8f695a66c707a924f644a9d0b33cca5285f12c6718cb514ec73c95106b24b04914453711a11b0fb053924a0a489f2a733ce71c4fa0a6791c4573f87f42a644791695a063f838a028aa8258932699f622ce66e22a48ade63264b11fcce214913b83ee6e1dd5340d31899379193fa1ce44fd539891d29731416267ea871b405ce10d5a9c505504912c5094dd01455ae404339311ea16458eeb9324fd63889255034545b1fc851dc910b6b131d2e751d2449ae9ea4695b1cfb4049d4dd1153d0d2fcae4fd1e304651f4752948696d01444ee44d3340543444d33f5094f4bf35c3b98f2b48c8d86563a1246a02a38c767a1a458c6478d75fd2cf3278fd424cf2fce744cf535ca71941ddd2389ce53aa31d3cd3711e749ae8da571118d0d428de46c3a9cf234dd2b23688afcf32568dace9b9d2a797e32a9d0b1fe064451d216631dc5b4053d25b1340cf33ecf9194589d2859fa86a0284a069b8b6754b8fb1ac6340d6d54d474d4f34cc91acaaea6aa3c4d3722444c4479cf50d4062a81 (by decide +kernel)) (br 95 (chk 9 3 2 2 7 22 0x097a04f94e4793a48eae505455312729d20a9ca535d1ed2b48c592e5455351b4e4e94c5295a9f24bc814453a117292d52f4ac63124955449733c9491b4ad6f1ec6722c8d916b56063aae9d42b8cf4d48b25d02aaaba19d3a57a6248c44ca8ea5ca3aa292b05116959ae4fbe6867110a8293a6ba027c9c54123b1f59d0d9ca1298961415292154128280a05350fa674c63629681272894c479274854146b88894916814162a4892ed3088bac5b4cc7348c2f46ce714c4b55d2a45b2481a228992e8d91e38a0a53a864f956324f9505054ac1c5314e5af1308f22cea498de73c6d2329d3a5cbf44a51348c82cbd39253313887e9d645a973548a1a44a02a090226b3150481225393d5018d8ab4aca73ac8b1ce53c0d1b4e4898896148d1b25640d2b4c4c6b3aaebd90d47c6b94a271145497a04911228aa1a7564a347e9128ea363c8b253a2a4b8ba4a8e2318e90a8cbd1b8ea029ad35134551a52c8188192b519595359d814d54b40d2b8da5b4d88827489a6c455d58d0155d3529b1b505237c91b04bd1b388f3094aa26868cac94551d114b523a88a36aea4674a1a8a93e8d9490d4a49323c7d2d48523561225573ace9113a8a0698a5674b02afc7535505013e47e9f20e642cc652a0a031b3a88e9ae46a2a9aa5a898ba8919d56c5 (by decide +kernel)) (br 83 (chk 9 3 3 2 5 22 0x08da56c1204f92029ca225c91eaca0a98a74554743ec9760a062893a8e90a5c860a54b921535378ee851cd3d5152d3245d4d4f34746518c4450d476a3033e481c6d154083ed05435094e8ee510517da6e758f225a3b434d497215327f206a191f50cf54c4c759e969f826b1f4454d2746b216a281102f94e4488fe4bb24445823592a4e87a4290286a65059587b23c770f54b24c81a6a74a82a187a9ea5699214b920636fd2c432505958b6b0a0244a3a7a8fa1023fd445f3247d1ec5b4b85d56726509566223ca0b2b3a5493d443489a8c747d0c61da6e828b63d9ea2f912848fb1f81a362c4911f46b14479204fb584f52262a2050a8d11a8ea5e28a625355f4dd035c4f3194e93f51d3c90a3b9374252f50cfb46c9d0c4f94fd4f4ad150ee86a069ba5e3f92e25e571107b50cfb4b54d4ac9d14d09a59d63f9454b54d8dc049aa2a794c97211f4aca23186a1c8623ca64572544d1545921a3293242a351546d22c5 (by decide +kernel)) (br 107 (chk 9 4 2 3 5 25 0x0454ea29622809f24b9f68914a4ba5632872359f2912563ec738da6e81a049b92e9913948c89829398ea3e48d552454b2d636226227c8414c8828e660ca5314b49f13c8f22ccfa58babc8f298c753929a9aa3a339169909fa3e9639a723dac44c963110f620a3b959ea7da5c853e68671105474b15ccc1445294b54f25ed6a1a7e0754ba724cd44f947485295051623a93a9a9ea848f2a696a9892b0358e5620aaf9333f3d47309e0fa4ac14a53d4f99f9323dce5097d8b54ad2d52414b750e22989e99205f691917438d9fc29512a4abe9b97298a2a48932ab15f405029c8329fc754545b2be33a6632a02889329c9114551d0ac8b194fe7d414a0a0a8da3a99a3c445413eab2a2a9298a3a6b4d5824e8828631ed3946c818e8aac12945111f44e7231a370123a2ac544c92e29a2a89a0a55c450944814e3a7d4148f4d4893892244d333d50d40d1103a8e34327a071b1cd628d0b9828999491a9aa6252a5a29e9ea05318e9ea2d4b9295413d44cc74468ef1f9c88f15c892ce4c8992548d1c49f391318ea12828e22b9128514a918d844a7245a3e98a949788875145398a91f435152047746c7524562d323e888b950d1f4f6664e5314d6062948523d654f5394d49d1c4b92d6814152f1024ea724caae261730d4b5134d4f942511504ab959ea244814cc7927448902888c63f911535414c5334acf52347f609054e90a9514b94a0aa0a567d2c2989c48190a82ae636fd262948f24aa6a809fa1ec4312c734ac531e4634fc674cc80aaca0a9a9a8ce44a3b1b1fd032147d3f53212e95a7e99a36990894b51d44c97194a6a567b19d32ab165311f622445f28a9112548925d152153146922c5 (by decide +kernel)) (br 71 (chk 9 3 2 3 5 27 0x005ed4b1e5031bd15226a19a71b28681c2c8da1a96a2a858c68fbec3ca0252a227ca0a8e8b91e4711bcf5194953150a2247f27c95304429c46f9c96242cfb1bc853acd33162a42d4b22c631fe0737236558f264912b9a2a4561623481a72ab0ed3d224c534eae4550b2ad7321613e752053d2e43b31491558f27591269d5e86399030d38a94a4891181aac79314711cc3d4654bc898a91581c2c8abae6e44c51c7f9f93e31ce5090abb051a5c8ba48a6a69a7b151cdf6673164587637ae675889254811e48545491415a6b9324951e4914545d47c8b4e4b5414a51fd2f304b11c48aa3f031cc52cd3455413ce3e55bac9490299a3a8a8952d45d204a5888e9445290d56238c2e6e1ac8292288b4cc14bc999fa289a618c5114d124292aab324748ea529fa96a5e58a2b0b24e2644d1f4d5093248545474a125a9f2648e638a2b0b46c22672d3305f67705893cca1d912399263ec3ac6cb94751f0b52787a3ba3e39a724e912639a94a42886a223c96245aa6eb55c2ae73130630c628acf39414751e449a191640c6c46e27033f8752045d57d3352d574f54f8a9373ed0151d1115631c4c27c7c9ca9e8f8773313189a2aafa9e75a3b0326a89a7294ace8ea3e98c6d1a4cc204a51ff0aa1c7c8d1d5735ed0d53d037eb9c31a060819bb3d473249134c6713c778998a057374751160c4096a5c8fa38912224ea328be8898a6491a58a8694c7dd6414b52e49109eb134ca5204a3be51f0fe699ddf61c4350e244a22899227594a4451d0fcb921471304659ba8e630a1a9288a9e94d5e7e80a1aa393c25c7c544a63ecb117692af9fa3898a7740e1697 (by decide +kernel)) (br 59 (chk 9 3 2 2 5 22 0x09492a64a3aa0a22329e6eb12a608e23a9322545718ceb1c4c951c755790b2b415570af55916ab90a4bc4c94ad46518c7d42439154733ac49414753252a42becaa87a578e2749326392e2946b31d1b9587f18d0325e3e404a53d45d245f68a88d98e4ba7244c4d232071f3ac3ac548b5ccd49ba527da7e204994ba662824c8e6aea972d5248fc254f4342d5358fa2695c05334565e2aeab52d4f455035c53f5351f256488e28fa068a8729588a370b0335652d1f51340a92585094f50346d1352a72989161bc6325d03414ae9031112e378c72b12f13174a5879154712053395a26ac91382b05394a992fd23e94a3a2793e22493244971eceb22d151fcab4dd7279a6288b4c4b9223aac48a93e39a469996a3f9d27ea065c8970f465145114cd034c90a0e689244651bd290fe1688626a162c90155a623e9fa5c922979588924c84ba47d244f3214f9455f63ca36c5 (by decide +kernel)) (chk 9 4 4 3 5 25 0x002da5ccf2d47d2ac9922c93214304991c48d63a6e5595f264b52547d164411fc3b2ac9315d2e893147b2c4254af1c49122c8519e6e3d4a1a964eae69e8a3292450d3f43f45f051022049e3ca2a3051a429a652a54698e231aa69790a958a59aa3a4091a4062a7ca258e8183d13d672148d2650326e9aaa6a19fd157398a42d352447321423446ce50d1cc791451123a88a24f927e96224955248544616c70dea5b9c7f2228ea0aa0a532b40e3e6b0c1a25159ba9639a3e47c9ca1645539a59a679cdc299ea359129199d3e42882a54891f4f9454851e4b9294b11f2891f42d2ac3927c93175312556a52a8282a2a5c8891f5413d4b9609625f2052e4fcaf55cf944d1512f86a267ca3e8aa966b7393f8d8e92524c8c638b071b4ad2347c733044a91a414e21ec793d4632647d2e5595052d47d056097c2148d22626234e93063e849ac5c902acaae91a028fa827ac2d8efb (by decide +kernel)))))))) (br 116 (br 88 (chk 9 3 2 3 6 23 0x0008324c663a92a911c4c103ba457e3d8e285c0d373aca549c8686b93d1d4c52d1ec832fd22899033ad1d49cbf339f65248335c694b51b4c4a54753d244fd3ecbf3990b3ac7346a3c0ee733ad2a20c77266730e71b48a9c4882da1a913cc932650b1ecb523ca544e06948be9b1355444f3ed1eb5a5e91a16a1a5653d234e4992d4932ac4dabe39a3d1f3ec3ba3e288b240a9e558dea78d8773ed0d1ecaf90675a7a79a3653a2e3d93f45df68f48c7da6d2b9386b1466e408aa2c8ca2b9266ba263da3655a3c9ba7237a923ba5e86a3655a9d2324686a4e9b4ae067f083475133acab52c7b488489dc931bc531ec7da66938928316c2c8ee7da9d1a389321cd114f4799dc4f1c4fd44c8bbed1e0dc8ba4e20d314b4cb613f47123e899dc8ba3efb0f33b906444831dd2f3f513a8cad2aaf0611645d5592a96a4ea18a645d2b759277d87b3ad172651d20c752d8591853145d2724e819d62ea1b371351d12a652ad2a4c91e948ea26a4e8f8b27d922774ac9b91e29afc7b2051a1733a9ec5f2fc47d7e9e92a41bad3f2628e8eb2b3ecb93887b2e53d50d3f20d5749d1717c254831d43b2055356e26a0a7a94a4e5b7e92750c5754d5b4a54b1a483204752e61b481544579f8759583acae4e81a7a713ed3644c8326c9b91e89a3ea1c45452570d2e54914b52555544ee4dcfb9fa562968a75ca49589b53c8f2dea1d2c679f92675c7616971e642e563f9d6a1a461dcaf15d0b0ee798cea1a5d2341972256068d81d8fe2a88e42d339b8fd42d35899dc834787508a98a229ca6e1dcce8fa523da348f1c43a882478f640a3a968d215a8a33a5d7e266bf3cc9915d0b33d0d16d2b0e2478b6368ce2ba5d368b (by decide +kernel)) (br 82 (chk 9 3 3 3 5 23 0x00a7266973327cb93ecd74dc75a86a38be999ae539f73f27a95c0c53c6c4ae06afa96b9a7aa19f641a3a80a2539102418811ec732149f4591e17c8b4ac7d4a45d0e5014e52e4453523d5e1648529d3727c7340c974893520d3148d2ba893944a3440672992047525709214914a4538ee9cc748b45d23445d66ba2698829d1ea190688bac973ec4bc4cd712f2b48e7e35d394045b23e362468fa2e914acb91f54f25513205311563d8d6b98a675a3695844cac8f29ea23ec4539819fc9e8ee1ee064f92e7983ccfb4b40d4d1fd35504979b8f635abc8527ccf19c991d44f25d411fe86808a0c756111f1dc6fa8ace4bc451775844a7a3ba9e369193d2e5054e4449224c92a48d095851b199025e5493ac0424cc48fa12974a5f61247713588a12a0d449ba22972e48195c9c2731745a4e35d414c4eea793545d41204ab81a521723c8fa29a523fb5c48a9c9323e3691845922d72146f5450925d239582da448141626fd04cc853b85680a6e44a568b1fdae4f9d62131f4ae0625239c7cfb40467938abace7751d034d484abaa2aca75a9a1fd4f8e91194cdc833ec614891d54593c051323e8da6641a2694a2d1e25288a548b0ac8519d354744fd13299163aa56832e449e1233c731fc994a48d1f48129a3d2f0b16a4794e22695c4606409014ad11224954d4791024453ea4a022791e3ba1695c9c1571198a2691903033f86ba464f8de2a8ea9c9048f23695c0513205164c50120250d27889a4b90a1cfe169391e3ea0284a06811ed2e9b (by decide +kernel)) (br 90 (chk 7 4 2 2 5 18 0x0045d595454d2ad352266b97e96a6615e951f58a20d2b35d3385a36224af1ec7f4dd2b9389722d095f46717f1b0923fc9d334da6a691d42ea7a4d91636a163a9455854b5455945c9b2aa958f2b08f6419372748e6a49c8f42cd74dceb26d230da478315272e8fe8f28a9a4dd04791d6125861a948d24feb284aaa369ae9740ceb47d3346caf15584a3c42483a8c9c93a5630a669b4d62299 (by decide +kernel)) (chk 9 4 3 2 5 25 0x0021a4099440a1a8e8ee35a6617a368d0d282a6645a0698a368ba145663a2090a2aa36999224751b4793e7da24429121144946c9f2247746a5a25d0b40a6c3b92e38a4e99a3e488e6358da4984995559245130fa4992e378da32ab2808e2989faa1a2645a352d4a83f9263392e998e2b6aa248a4e4fa3f051f446c752d44abcd708ec9d3f57d4145d4d75a669a9fa8d8d64d9564b9f68181dcfe85236a2aa21bd1d3ed4159c7b46e4e3c9fa9a9749b82a9c13153623034782fcce3f8ee8d574fd4f5331d4895449f428424fb4dd2b46902610c53d3f501515514b5291042345d88aa295a5a3aa252e0b2248b642c448e8ee9b9567dab2948989749f40d0a3e93640c4c62280a3a5f4a52e8db38b228a0297a3e98a3642a96409f6478e6a2a6696a4453623514f54e38823c7bb3afa9989513c6d1cc631ec7124d094c47d2e94e2293f1106184a7eaa9124cd574bd554dca8a828bcac97426224d6264ad09524915a49f1c5418e8694d555476528d57b141a50a98a0682885195431645b1ec831ad032fd311447f48a721dc639f681a043a9028ea6238a44bf17e9ea3a9ba168b4f941272a0a0ab0ab285a12869d48e8e2988c296a4427e4e18c948f71d3ed2b53509639165fa06814d89b91e5f8baa697cf33ed0310a94a669a87222937054c54e136938fa38c14a19e6a0a2e75a3e84a5a95a067d89b3cc8f2fd1f1f54d45a4e81245314baa2b911e23a8ba227723a8ba3d4329681c4c5b4ba668d87d25e9e93e40a528e9e68893f49c7316e36319fc474821a8f21c87a3092a4f9027da149ac0c84a22446a2488fa9ea527ea5a93a3a9753a4699 (by decide +kernel))))) (br 96 (br 88 (chk 9 3 3 2 6 29 0x001dcfb3ad0f4543b8beaba2a23a2d2704de86ab9fc934e5f688a3e459fa71a8e79841656fb15ce393a2e21afb4cd130fe6b16cf52562dbf446a2ceeaf42c7b0b6d71aea18bea4a2a9fa1e2ba4e3f90d45d0f4a559286f57d85f1bd2d564f5174f33f4810ed1f1d54995877459591d5391ed273ec91525373d5c608e7ea527551511436169722a86a5a4ca6a98922454ea3c8eb2066e49d374a45585859154692ac5124c6f15c4ba367f2069e2345714469244792647514355d374e54f7da2275a367f22681a5c4a50d4a90275a5a9aa62711038aa269689e8f86986a8b0b3288d9b85e25a1a2996aab24c43254792451f1ec9713c7353c7f2667120a97a3e96a2a26e82a2f574bc714a47393bec99a3aa4c6cee2c275445494c5151e44d458ab2548d1e47151c85a1e672647d9dc3b9cc94a623d8ea38a928e9329c8e697113475393a92a8b0aa89a5a879f645c5dc642c85a6299a071d254fb13750c27916a1d2616b2c54fd2e28e8a24ca6b1f1fb170a313156859fa2aa3a5a9331b7aa3c8aa52489c69a8f247a928e91722e87a3e93bad2f24eb0a1a36a72fb22a88a2e9aa1a988b67712d155354c45f3ac451e48188a8a12367828614145587cac829331b3d51d3f92621a989e6aa8dea1a0a8fa44af1ec7f26494a5aa0a564ba067aab298a55faa71312ac6f48c6b96d3344d3781a862fa4e454479ae37a0a388fd86abe9b90591a7289c0cce1e73f5bd2b0ca228ce4c8f2238aaa191e2b8d28e89e5aab638a172748c3ed31b387d9ea8eb5d2757c8f204ab43e8649c6c40c4cfe459154acfd4e53744d111dc411274c4cab28e25aa7246a82ad91195a6e45a06f3085a86652362a95a1a5aa2289a8b291223c8d246c1446c752e9b (by decide +kernel)) (br 83 (chk 9 4 2 2 5 25 0x002b294a64970fa368d62d98c5523c894c49327c8505b17c7b1dd323d5024493e98a6c88a634d222eb0d63c9221ec811cc79244da33a0647a62434f338c95a6aa6a3a94a2b0f252fb46cfe434fb325312451d22286a828e9b54d93848d24c9594b95b4e356d4550cab435112374121b2956531535fb2f26e4b8653f652298fe3cd1546c3695e4bc9c398c7a595e4bab2bebf498cbcba7a88d9f614c7b46cb6958f2309fd0321a81a2a9b0fa4d902368f281ab2fd22af54c8531b51727c6f1f55912e3d8f28a8faac98c8b92e87ab28f8d679a7e26297d0e2a318a659e367f3d48a87a9c8f6938fe4ba6d92950f69caa20c85aa08b2288d65c91e3f8aa1bcaf3ac9b31cfd47d2b2a30f46c791dc51265225463a49af247a5eaaa3e88a36b69327d8b639936893f4510999ba828ea1a8fa568d9fa64a447b4a4da1334318414c1db246d4bd4137a52479454c8f24b92b1e4f68dc9ca0a52fd2b23fa2a9c8794c92636a6d2a144d14a5611ed551d6878ca378a2a7aa22c91e63a2a3da2e979157d8fb8f85f43d2995a367f252b0a9663a1a7da368aa6d0b05 (by decide +kernel)) (br 87 (chk 9 3 2 2 4 19 0x00505514d51d0637e9c63f8e623a6ea59d62e9f6994c48b0fb1fb133ac7b48c3d52d322a8e64b8e2459f44ba1e8aa2286a4e4b5f63d83f2ac7749cfb264e73586d24471324fb15493139454ee7d8f68d8987f4d51f4aceb4fc8fa264c9ac9322619551a29228fa2afb82a249a8e2949928a9267d864a6a94d2ce355c71468ab144c947d373ed291fa279f6a5a4e990c655a66ab8e2649fa94c4cd61fc75a6a99a44930ca459d64b9264c8e2893f447c9e87a3a318e275a668d82a3d275654147d157d916959263892e31ac2899fa4148b3cc9f24d1345ceb52e224e48f9f689a0b293d4ea1f48f0fb1ac4b49d512387538d512d9d67f25a94a82a6a8aac9ea89bf53243d135053124d151278f9263fa6e4494c258c63a8b68a905454750e5294c50d4fdf675916389dc22249225450e5014a44f3ac753b8e2e30e6a1a72989263f8da389d699a2688a3d1a95 (by decide +kernel)) (chk 9 3 2 4 5 20 0x0810c74b8ea8298a52298ce3b8fe7da0a759d49710d1fd4d5045b5b51b428c2aca7ea6ab3aaa86ca4f35354140a629b1f4075225029cc75114a439899f69391d224f5535413ed291753220529444fb2653e2529923a88a529bc4c571bc711f5271fc974dad48d11b7da5a99a2a7e9c61fcf548c7516d4b4cc734acc73581fd1a7750c9aa621fc912528aa3a35a668125285992ac9911063a8d9ea40a2a854d89b22d5d3d54515515244852a236aae359fd12c72e43ba861d4a19923a974fb4487718c5319d2b1ec413253681a5c0852369697a869c8fe971cf1b19c6d40c6b27a668f898fb4cc8b0b63f8ea75916893f54f164912e44ac45cee32a565ccfc913f8a6970894fc673f8d639a7c35b1c2f242d0d233fa96ad88d104912158e4ba369b116a592e0daaba267f4a49e35a0622d3749c891ac9b99a3e0aab102948f2448be499f671916809ea5055156495c4479405134a53227c77185294d8e295 (by decide +kernel))))) (br 121 (br 83 (chk 9 4 3 3 5 21 0x02e72b3d5414ccb4c6d2d18b1550d274dd0f19262d2c95a3e973ec8aa3e99a1e939f618aad94a9913531164653ac4dace398caa598a43dfa5f62a911543fa1e2287340a2a455294e4d14ca1443dfa379d628a767a6b09b52e6e64a2a9590f46d033ac732e5a23090a2e31d124593d4511ea7ea968d3ad27454c9566625a527575434555b4ad4b3ad33566522864fa9e758e69bd851d59c9d47d02791f695abc4ba4e40e569688e4c9c69bc444d8ac932879fcab25c98a449d2bdfa324852bc918a9d6325372562eb1455264a511c973ac8d2bc9b2627f26e7595f1f88a544cc59e4e99c453543cb3a5f0323aeb9b90349c2db678187d50c81bac5117559244afa5a6620c732947b264ab93c465611c7d34541246368a9f625c888f7274dca892a4f9129ba6a94becb38ff1b8fc1420a8e93351256478f68bc9c88a2a95a3b0311d9b8f67da5e94c3d1b3d4fe2068da1e489567f256af52c451ea98a3e939c687a5dfa43c7720e9e878d6a98f6aaab675a5ea4a869ba56a88a8a1f3147c88a4f374560645d2b9c9fc5ec4738c5d455392c92a7a8eeaf22e47a06a4a1e8aa62258eeaa9f69c9518fa5d1a2646d50d0f0f687a069759c9121f374cd36b1 (by decide +kernel)) (br 87 (chk 8 4 2 2 5 21 0x00458e2b14bc9d296b11c50f8baa26988e33a5e4ba7e9cbd4eb22505296938831c48b4cc7d414c58e9618aa2244b8c3b92a2b68351c699dc75a5d6222a9523c7f265c682a4f1f2c2a088d3f47f22c7311d595883bac3054498a45d2b2b03992a94a97438b9a697aa23ba729aa568f95127c894a5354ae0a11747d2a49d4b4fd5b4a5534e49747ac62a62bec20c8f55af64a5f62ad7b2252950d0f23d3545a562863da5d1728e7da3c488e2589f677a591d52c8f51cfd628a3d0d1d265291f4891dcc54d62b13 (by decide +kernel)) (br 75 (chk 8 4 3 2 5 23 0x04e92b4dc8d4a903114b4fb2624a99282a5a94c4d2f20a4aa27154743e88d50d3144535898e64088297529205114a84d4777dcfc7b22d1f3acd32047311d063ec81c7cab4fd393ac2460b1d12b11205172729fc4d1e215134448f4149516d0319d36a51c48522a6e7aa923e8ae97ab27da2a8f93e4491e4e8e226a4da951f89869226811c4eb3ecbaa09134ac5d47ca52760ab923a2952952d3589a3e81a2e93a824a841936479563d92a45c4d1f88ad4116712deaaa55494b5c68a8fe49c7f23419d5645a96968f731525153b9327592d33c5717c6745c711cd6f1fceb22d15419a643d1d444d34a56b525392a7371dd5b44d2b2563a9a6b790229cfd034d88d26e7f40d1544c7b15d0f0feeb22ca191681a6c75479134b5515b50554d49504d349c3f9a65c93647c552b7d85b454f53f5110eb1b9ea88ad63eb1 (by decide +kernel)) (chk 9 3 2 2 5 21 0x0082a7a3fa969b9dc419a69bac50f2749ba8eb388e488f28aa1e4eade5ed2b93a268d87734c8b5290a9b2d42264f4089154517344fd4c53a2e83f9a64dcce409ac8ba3a9a8fe81a3e8b26e97902eb24f1b2528fa5a9cbec9b444a8a22a4a6aa1a66699163ac470ed1f474d122c9b9b91b7d9c7051323ba6e45a86a5906bda2f1352cdd2745547225172551132488c151b3ec8da2a279f68b9fa912a2948d68ea061dc6d50e6e88a2e2c9fce322c8dc4d565450f505030f31d26e38a4e8f93a3e94a4d913115a91d4a539414573ed114fceb1f689a3a4556b22ceb47c7514e867f08fd454343cfe1da267da2a8d46c458feada368fa06fd27e4fe722aa2a468ea4de069b0c98aa228e89b584675454b9b9fa8187f3ae3e7189b1547322a2e9fa9ba3a4c9fcb2a529cab29fa2e9d2d67b2758a3c22c818d6318e22b8f2879173747871264b52148aa5493c153611799a1f3d254735ed314bd5b52c77719d610a5abac75cbc95454fd4443fc163e45d052e54b455f69f (by decide +kernel))))) (br 126 (br 88 (br 71 (chk 8 3 2 3 5 19 0x00e340c99a5a93a5e81c3d532ac2ae4e81ae6a7a520ea4eca6e23fc34551c681cf4f5a5956308aa488f2688ee33a4e9ca06a7ab7174144c931445274e66697a5249c29516554bd2925e9637c7c15d2f81a1e0f35b3d49d0ad7b43d16969031e4f51ac8343d2da595e47d2d4c4a3a3ead8f27aa628b1fd2f2ad3f26d2f130e729c9d19d7b51d5b4fe5239d472465a93839d3e7a1c49b3d49d53ca72ad3d4a52f1de6299927a0a2f1b2ba3fa068f93a41a863994f0a6a3a5e8f8ef4b40c9b1cd2e55d67585554d64ea0a1f0b (by decide +kernel)) (chk 9 3 2 3 5 28 0x0020c46c4f3ba4e9b1cc236a59dd2a41a4615c7c4199c98972528eaa0a7235a4e1176b50d1b49d0619c5355d4b1fd1b23695d0d361bc7f8fb9ce313616c731368da5ea18e6898b2958ee6748a728f8830e636a4d2f08a1d4794a536898be9c8e22c90f41a5e672553a287171e46d0ad1f1cd034cd654b57b515234d4e3abace738d61593a127578b89320d871d5654b49d4cd4745e36959115955d4d686254f58793671434235134352b50c2c86a2a8ea86ce66639ace878ba36a5a8d89b414cf57cab44e066745afc13a9338927434e343ca5156a28827a94a349223a8f68bcac8b418e315c7f16c531ad2a4c81066771aac7b1323da2f2b22cee06b3b97e19ad6258ae37a8e419169529491253274c63e1ad2b51c750f4952647789abc2d72927e2c92a4da86c1a7b2771a0697a0a7aa2e132afa2e1d4b92661b2d2555b51c4d90633a869f83b51d3f1752d43467254ea38c7b55cc43dcbe264c4f954d6b51d4f174a89c62c9068290517c951c6aa969165fa062ec444f55198a0aaa8bb0f26429c5c45e22a3a624bd914c56194a8b0d9594333cab2945d235471d5274bc55e528899ebca4eaa9c486a8699858d340c4d53d5154f54d475f90615a8637a2d2d45d2949ce313282a5241cac5f2868b90d445513d9c74b1293e511388e69aa4e95a070b8fa5c99a9625d4b2649119d319592b16c732547b545634ccaf252339fe1a9e9ea52d33067949327aa632b8782bd0fb192ea5922649eb2b4fd4f8b93152c93204993d433c35178185b50d3352c2e8c236a663e2648192b339327f52e36a7 (by decide +kernel))) (br 92 (chk 7 3 2 3 4 24 0x00a48aeb9d355b4cd0357cd738c5d18cab25c35a468b23d1f0c7134b422cce819c6899447d5443f922428e347c8f4cc4d93e8b245039e83d51b4ac1e9c649a1e4593f4b35ec3293c8ba2163892249cd62686a04bf0e34ad0a28a8689a46229364fab234a6a528e294a7305 (by decide +kernel)) (br 82 (chk 9 3 4 3 6 22 0x00167a090287c9c57c8d2da192e3998e3390aa78f2878ba53a7a4a62e81a468da72f50d631a92378e6278b24992e3ea5e1052a21e85a12919ac7922c9b10645cf285a5e4ad0c7d409514bc9542d810855355153d9d0322d2208335c9c971dd2f2555e15f41544a2414932ad035249d1e413e0a969263ca963ba4448a5d0b2372f21e4bd4451215396bcac29a5ea58e620a81a72a69ac832547352c3f92a4c8ce22a5f431f54e234812145950d51144691747324c952658e1a4592545157882a5ea8af65326c954b833d9d2f4e4852ac82a9a8194d336b94b45c4414e7191e69abeada9705028a5b3d4d55b50e928490b7142d225150b104992152b4d4754b49788245a669aa0681a8a7212b1dc8f99a4e4ace35be9694acf4d2bac2ce53588c7c47cc729e9a7ca52ad956276822152b1cc9749c7f252b5ab6a685f8da66a727ca6ac2aba8ea7ae253e3696a124fa6c1dc4125d0627c7718d36358e6222cf4a4415381fa52a708e9b48c8b3dd2cf22525592e4a50353495a06ad99d4f214f2214ab4893e57a9c498baad95688a368f48e5e25c45abe9392e319e481a447308b1fcd3179ea8da3d2b311354b423e6a81144c9a88fa42a722e67753d1f2bcd731d5138c4b91e95a376111e4a8ee6bb0a639373927245a9652d8e1055e2647938d4f16d2b22c814bcb62231d395453f54d5751d3333c8522291abe9aa0cd710a4ba44950698c6229a8ba30a3c479466313 (by decide +kernel)) (chk 9 4 2 3 7 25 0x009d264d120d2345c7738d335860b2b3d4698428d69aa7491a36958ee9951d8e8192e4891799a5ab0c4c4cd2d88c3448a7a41cc52f18e8d93685a1a9792ed72264b92b44c835254127ce325d32c510d4f51746d0544c814c90a46a0698a3c8898a68a06398d6409222045d245134b9c625c2f40c88c4ce348d1b08240afa9d3d549245054291a2146d1d4e31ac5f22d3242cd34a4313d51746d032648b2451e96a5444d2b459368193e358613448f1dc8b1d4f94aa6a9491a27a99aa2ad916959c66ba1aa3a26911a41af3134a15174eafc5052b58cc72acc53d47d5152d4e551165591ecf94a88a1754246d59559889e4f54348ba1a8da443da545d468478f63eab26891a63a12951a2b8894a829e9f21888b2b40d0d35ab2718fa1814a48268a06aca1a354aa74f54b446e7aaaa3e8ba8288a9f354091f434bf275594b539525412ac414f42fcce8da450525e4e8fa20a829e8ba5fa0b2b6483bc6c9cc0cc726a9ca5c8890f535394a56b11420a92a0cbcd607d20c4541828f32b3d43ca22e343488902aca823e8f2952369792ea0a2e38e0a3690a9caa2889054e5174463e86b4532a71c429d335fa26a2a46a091e11325d1738a82ac956830e75451f51d571d50f44c5b38a2e4bafc44cd64ba3ca74e88fa56c908d28acf4d4d4651f46d45d0d11e35aad1f21aa09d57e47e0b2744c09f2b2ad929727c958bf23e4e4fa463f94e35974aba2d2268869164753e50522c3a8694c5291d44f18c779592e47916712352a1dd0f564ab22c38e1a9ea1e8ba3e4b91682a3c358911de564ad5b434e33e91aa70fa4e88e558da2ea1a45a7a22d592455d479f3130fa22c7d95ab2446267aa5532af (by decide +kernel))))) (br 136 (br 76 (br 137 (chk 8 4 2 2 5 18 0x004e4714dc9ba3d592148d39c9b4fc476869598a2734396a9e478ee19eab16c9b23e6b1b13545c9b999ce46d2c458f23e9629f9dc7b4cd1f46d392d47d13c6720d9e97a95394dc891754b1dc6d234791c47d2751ed31a64d91e2d72b475791c44da6e45b4cd19cac253cbc8e24dd55619ac0c1ae3bd5d4f4ac794b5169f89e42d3318c8592aa991d514d8852955d4b53522c912349d1591799e8321a95aaeb98da85a5a7f35d5638b1c4fc8f8e8c2348631846716d12b08d3234d110647a2c6d58869a068f0823493a4684a328da893448b5586ba3ea78fe95a0c69a3d4a34cd13e9c69721a82a6e8e9c695830a248f5866a50d5156cad9167754ca1aa2acaa6a3ab68f554acd2ce325eb5cae722a234c71b0a25594ae5a11eab2869baa297aae6b4ae7eaf (by decide +kernel)) (br 88 (chk 8 3 2 2 5 23 0x002451a4a8c222a9c85a72e322c45a9673a6cb0aaa969224e8c28f14e3fd3c652754343c3b2bd390f4970764b8e6d11c461545612451e40d335b53639ce325d032063c8c24da3d173746c2bc8b10d551e46117c6b0c22092ab6a6a1e8d23588a559fec65b4a8c9d1d4b5334fe6e39caf1a4e343c8d1e48b3893a4dd27858858e3431063b9f271a164ed548b4b8711dc5d17c732544d61e4f5b4ab25daf2b1aed32663c9cea98da46ae648a2a3f9ae2347f8da9655ca725ce31de4e46c8b858a5a168d9dda71f (by decide +kernel)) (chk 9 3 4 3 6 26 0x0475354ac95a6c934041f46b4da94d138c358b656c534ace331a5a31d3681a9c4e54b544ba92f2b4552d1a262a166b3ba4e69a1e3c90d47535454ad92e9caa2969414555185cdd1b26a4baa31f23e6990334e6e628e24693e6b23a794791b23d5d4fd2b43c4ae1e3ca5c9331dae3152754d5b0bf0d4fd4f46c9740c9acdca191a3ca1e2e88935d431b66a869414d51d5656d25d8b2b538758b64e8cf5547d4354d2b4dc8d11e4d5275792239974851e4468fe49cf24f91e55a9cc571cbc26c7795a6e4298a718d66b91e308409a2852342d8f24298e9f8d153c9b81a5a43c5b406367f3ac61538e227c42d279590949e3e7713e8da5645a6c8da3e99a5e4fa06d72128f18a615a87194e55a2a4aca747c891946d4552f93a1ed11848d5789b8c70b40d391432486b16cba3c85b5553f4a5414e4c2819034ae6e5b52d4dd3949c809765e7f0c21f8d245a6e278791dc6b1f537a5a6d4a951062546b7186d214611953612ed12451e69861214792547d2248b31c4788f9b91694a361f46b959274d5518f9fc95a024789e3ea7271aa294a6663a6cd3528e21d6aba2a9c9263f8a66992f431dc69c7c44876b6a2aa0ab2868ee9ab8c50dc63ba4e87a7f2b2355e1b4612570f1948d2447d4345f575411f5691b5095b57947d2f5349716d37454e33f88d938a527491144452148d87d0c939c675a1aa591b510ee0a63ca94913193e2291a36cd442a6a6391aa8a1a3292236a6d4e2530f4fc4e69b1b40d5134daf05 (by decide +kernel)))) (br 71 (chk 9 4 2 3 6 25 0x068992a1d6c8798a97a4e419131b1234b38c973ad3546cd344d0b544951dcc92048911d1294a024da5a8b89e3ba4e7f38c46902ac99244a5d8a75a0a6891621a8598d2f4c47f46c9b44c6b2fd22ab1c4278a255a4e4dce34a46313c9122e46a1e3992634ce347d12bf1c69692e9fc4d8a6888a9c689a4eab12655a6ed1544592452aaf08d75a06a788d8da6a628974aa6e11749d7e4a8e68289e899a48d1ecd157a16459369d12f15e4fa54494d4ab2e899a3681c4d0f49c4b8fe8da669522cbf24d024492945c713c93a4dad433ab675a1669a3e9b8af39a065449ba0281a66ab42cba4bc8340d374c4971248d26eaf22c41a5e7f4a8eb50c972671749d1b29659e4e4bc7d3f40c1cd7122e66a7aaa97a524bac3372ce6892ed3829294d94b234852367f0ce45ab6c2aaa8da6303116972c2a592e27b4c559ce44937409054b94731a5a3ba6c698a24490aa38d3a58774bc2e26a52668d8f6aa9d63c9c60eeaf40c9d1cc2c9ac32c6d1a14d0f40d0559cab55cd71dc9ca7e4b9563bc4c93c7c55227373f8aba529ba5ceb47d3346d0f40c73859031223c856a9a964b995392350f4a5332d49d4d93550c8fc2cbf13a26a6d171e5164e44713d4b554eb46ce342c5d4b52916a52d27579548d20c274d24685a4da664d5278ba069c99e458ba5aa5b31474e2b1 (by decide +kernel)) (br 61 (chk 9 4 3 3 6 22 0x004bc831dc9125cf93149522c7f17d1b041a5c732248b52ab211a772447322c97558831dcf922cb55455e11a971e47319c8b17d6225d4d2449320c6b2bd8a3fcac4760614a5aa266a9898a3e906a1992388698fe338eeab678c54ac73d2d5302f52ccf248c6a9a3e96a0d4714a469dc8b5789a9a6774bc4c4ad134c46b1dc8356c95c0d1b5298a34c9119c6b25cc720d575591b20d0d47d4740d62d70894e827a746510c552446d25d034a8c26b87f12b3cd2c7719cab286a9ab6a8aaea592e81c14256873334d4a2556a3890f15d25d6f19d51bda82a3a72a5cac1fd2b6b8ee33c6d1540d335885592a3c8d696a86e754d4b13c81aee94a5aab92a3cab6974ce269b20298a2e3ba1aad9568fa4e9698a89b8c4a4f231d1f4ad0356d17204591ad569488e408e64a4f22092ea9a072f24e9a8823ca5242ab68faa244c154a868da2049595b47d431946da59f27938d514e47d19211c7d44873054353a224971b44cce6529555912e8d344851a24a5414b4815754d5d55120a1a9c9127f27293a869990a2a8c63e8da9b4a85d08d9cd154092e84a0699a1a2a8b6954b4af4c4616291f14a8e9065584ba5a7f23592498ce75cac82aa62aa1aa5c0c82a2e558b68fc6ce326d3320562a70e3435134ad0a45a6a192628c240a5d353ac89538e269889a6293a5697a345587a3e8928aaae34a2e7cb14d157838a5264a0a2aa3a8d25245a2e955883898a8e8cf3ea2e9725e588aa99a9a951e4890e258a364b92a9b1456abf (by decide +kernel)) (chk 8 4 1 3 5 23 0x09c9749b5356d4c433d36a8a4e8fa1a2c9f22893146a751d2444ac9352c9726c6f1753127e9a8b8b6252814aa5ec50bf26c821649b1ac7f19cd226669448de49c9b25cd31fc67989061dc891049d38c818c244a62349368da2e6b92e71a55554552f5451d2247381a2ea0a8e94ab613c778da5671afc8b92a358de6b9a644a969f92f13628629a50931c6744c6b0d29b42d29544555840ca44afd3a511fc61475921134c58e6b25d22ab1c6418ee938a64b8775387d4c4e729c9f31c774d9334a44a506c59ae99aeab6a9b2b34c94a6ea89c699a9e8d8ef1f828a727ceb38c7724d1b42d294cd27978ab15635912639027f2347742c0d6491f50556d4755d5d59d719ca5223ac79996d50d3755c558fe3b8ceb8ce52925e629b89a9471 (by decide +kernel))))) (br 141 (br 66 (chk 8 2 3 3 5 19 0x01047f1dcea1d51d505554c6520fb4799c7f1dcc782a6cd71744751e498ae418831de7ab68e7312351f42d2f224f205b57e631d3248d3d48934626a088f5c54931cd71dc8b10491a6d132ab3982a94950914c4d7418de7a9025c91641541204d74d848c4d414c52f478c73d4d7414911bc9b4a9094e46293630882229064a8b3314a42358a772628b1bd7e5c4f944a16ab29a8e8c5204d13c9ea4d91248ae29c8a7902c52e4d1454f526d3916d7e1f4fe133091f455245393d5314a84dd35274a53927491829f2a7 (by decide +kernel)) (chk 9 4 3 2 6 24 0x004ac85a263190620c4f254f51e47742d4b245ae1da2d2734cfb2021589e405ae8188a408f93d5012026b89f053250b1149f92a7aaf2b8a5a8e89e94c4cfe24ea7d84a69f3011f5033ca6c4d947898e648a5e94a7a93a6a44c9534d1749c9d1052553631a524e906471ce8627e488c27f0922f9fe0a3d88696a124092a489f23ab1df65858a7aa1613c9b1dc95315aeab1c40c329294c51045d514894b48bb0a069ca6a8e92fa0a3e8982f8fe67a54f91e51380ad41f73f3f91a45a3e67a168b9ea8e8ce10540cfe46a9669a6c9117c9d6bac480a3ea7a56639229aa3a7a9a212bb0a928ec24f52c3291f4a58e7013c8b5aa63ea1e99a5e46c046d475094a5412460a0a53085d2d8f24685a409ea3e8da649fd034a9f226c8aa72208be8e8e6369fc6758a9c22e5284a7282a829881f741288e305344694c53a2e9130d14060a3162693a16989fcbf20a4aa62a5ace45a3a5fa064c8c9899f280a1691558e64050b35c40e16469f629a7a69902939922c8c91d5035c46334cf94c522954750526c27a2e818929d131585f294a726b912828ee80c4d4a3e51d1847718d3d2ac951748112db091681a729aa3aa0895145132249b094751c56d1e53d80a6498a26a55a8fb294c94145320c9143d4b1ea81a0a40d014e92287a963987679064b9d0f3ecfe4e9ea953e54e2729d2d45a9167aa3ea384f2767a49aaf4326294a2eaaa8ea493a7d9f2b19037aaae8fa2a3d4a0a7a328aa8ea0abe96394a6a4cc54f939c52ace98a3a559a28a91664ce6867f2c2262a4c554559d551cd0f7aa0a3d4d14c53a38a34328ea4594b5a91a4ea82988e214c992943d13c82a7465236729b23e9e8c94f62a5a8ceb3a621fcfb26df28ec9c12939a2a81b5d1f7ac2d628f (by decide +kernel))) (br 83 (chk 8 4 3 2 5 17 0x0185014248950495454809a26b1f49faba4ae128093e9698e8aa828f9fcd62da1e9b9c67da12b09128092a3e90f1f54156d3931cab1c6878fb1d3fa5b512564fa662da0640e3e9f91f4dd434ae3a1c6632362b3510f475295353d575595468652cab7192eb38b1404a5104895154d5053d545050ca31ab627e9da8a9644a1a80ab3097da072728621aa8c9d1f7da6aa7a6e8ea564352d5c47d4f5094a51d8790f8a8a8c753545606c5 (by decide +kernel)) (chk 9 4 3 3 6 23 0x00d71e49140ce303acee4089e89a067a9fd4b24ed31a66b86ebaada68c2c3b288fb1753919c3b474e32248e8f13549cd350c6968a162e83e8527d83a5d3451e3ca5d2ba8a4e96a828aa9699a8675881184d1898b67aa528aaaa82a96759dd2e25ceb2245317c9d1b44f1cc6b4f9a6434d1638428e68913c6b6b9c64891549d01434e311d2e88d1d4eb50e4e699ea89a067f01ba041d244653d5010a4ba68a5d1e314c7415154347516c6d404d138c5f23d2aab1c44ba065645d425291e44dd3e957da821263fa06c54e4f5435332256112f1321b273b89f8ba9712e9f504771e5ae255c6424f511350d27436c2a8ca5033aca8c7494d653550487a269c8feaca4e4a8e23cc048947ad4a191ab78e68792a49a4e47c9348d2b4349f43cab9fc3453e27adf2723a7e252b08e64aa7a849263d9c4689fd2b21f37244f526e95a7e9ac4d1f3591d1f67305d52c6b68cd5094550d068ca4ff27234ee3ac4728e3da7eb392f430d71f49d0d15940433c364e9b9a687aa64ba3e7abec4ba668eab6bdae2869eaac89780a2b13478294d191c152947c3448f4de7313035ce5a31d244abc54954344a8678aa8327235c6af21a8aa4e7aa46999c60e216a8a34926af1ecf54aa166b87325cfb4150d0bc793449d1acb189e28a4ea1a1e7592a7a8ce7f13744d7353ce38eac2939f67aa1a711ea8684fe5a8a9d54594aa30b479a6b1 (by decide +kernel))))))))))) (br 104 (br 91 (br 82 (br 102 (chk 7 2 2 2 5 17 0x0083a3e65abc859968b49d1b17c45a1449cd67f2671b45cf34bd272bd0b08f3783899ace6b898fe11733425172bc7995f1b42e3e770591ac994150a8fa029f8fea70ce32d2908d23c6d5b3992b19c2666b15ecb3f55d4b3c51944c95c2d162466b11d3d52ccb1dd1346c4557913134f309c671049922cfe830ae2ca5c578fe4b8239064ca971d2131f1d47f45a323cd0f216368f (by decide +kernel)) (chk 9 3 3 3 5 29 0x0003f418ee4052b20c6732d2349c73449ea948b6af2041e72743d1fa58610f48919d274e4f353656ad9fc91a6647a3eaba329face41ab6958e67aa9a8b0ba4189a2788a9913988ae6b4a8aa8abe76a461a69cc652b93aaa4ad5f32cd34651f45e124ad194fd273b52932d2323e1e7aa14ba8fa2c8ce9593e4692b32ce34cd0b10c9943d0a448aa80a122247516c4f1f49927c674ac699c68f9327f2568f88685424d72f25c7715c3f11d1f4bc3b32d2b43d1b4f45144a3298aeaaea528889e4ca6e1ac358ee739da94cccf346d0b20c7a8f54dc758ea16476028d9e6f1458f1585010d669a7a5c8f63aa329aa02468a33908b312731747d294dd0b444fe23331444458bb3747c7527af542d0a2651714cf34ad0f20c7f47d2f1310f49c3ba0e89a6e9fa8a999c68faba878eaa5a24a59c699a2e9fa6e87a3c93a7cb89daa2a321c882898f63191e328fa8da0d5e50c671d49f1dc7d16d1f45d1310f4f89f2b4253738cfe4d8809dce723c9b0f350d4b8fa3a95a0e89a5288ccc95a2680aa22c932b79370f0ba2a89283425234589f15cc729c771fd074fca15ec9b1e6a09064da53331e68393665a5ea0c6d134252338d171ec4593e53936aa942948a729aa58fe838da6e58e4e5363291a132b0f595a264452f1fe6e91a2f0f428651f50f49c67266832668b27e8f13f99a4e848c69b4bc1420c3b1a47b45d0f4cd37478ce2044f1cc831e62a8f641a3cfe4d9613b5051dc7d2345d3e5191e62da3e9ba669588e34c441d88e1f8ae28892830ed46455145e62e8ea9aa527c893394589b96c408ea9b41c46a0a9c8ea8ca2d1f0ed2eb1 (by decide +kernel))) (br 88 (chk 9 3 2 2 5 25 0x02363c92b50c4320d1712c798870f16c82a227ea3a799068b9eb1b469fd33454731f20b70f4ac711744550d393e5114d4674753d8d9cd0d668da0b63588f1ac7347de68bc15151753542c32d1329d3d4ae369b8e28fbd4fe3ccca99196478328da22a2e209322b8ef3f418b6668769987f69a4c3aa2aa10fa3d4ea768f68289247a5e8fa6ea291750d2b1ac5119c3d1c67aa2a8fa261789e3b8a27d41c87a3d324151707b46d06718b69b9f49919d26af26c4c90249a52248b20d44d906308b3334350f1fc8e9366d23a79a1e7d47cfd23e0a10587a3a288f240a6c991753547e2a9c8831045048f7aa2a869a4471c48a9faaca828ca1a8e88e99a6cea4151d20a8ea350b44471204691d4aa8b13f1c45b434533f4612fc3b1ec311fc7323d1f828611c5ea9c83ce3a6697e8fc14da1ecaf34c671e43c8f63895e718a61dcac8f3287b0763d9167a8fe2f8b6831ea1da3c86a1e34aea979ea45a2a89a329b2fcea97 (by decide +kernel)) (br 80 (chk 9 3 3 2 6 21 0x11f2a240ac669a3e84a2a853b476abd35236658f669a1e5391e408d323d0f42a121fa750c293a7286a5238c75338eec10754493e33a56878aa47abc8121e8fa46a098e3ba150935cbc1179899671a0e8fab68da16857c9da182a69d63a4c51f4aced9a89926c6720d0b595612668649a362fa0e4d906339d5091b45545d3d204858a9e418315535093a8faa2a7a428457c9327ea5c608d6c1a367aa1649875455353052b5448ea524550a8b9fa60a6af547c95c2d8e2650f4e43c9ed2f47c7ca3a9fa6af54dd0b698a2a6a832653d0763d8c231a56879068bbd4fd32d375792b214893e5394353523a60aa2a0a52959ea869d4fd0969947d2f1313739a1e4da26479263cd2b4252950506738b62fa4e3b8948662ecac7713ce6a491e84a468bc6d2f26e8ba1a6591e7aa130f429138da1f2b45d351e5494345b425231ccfd4552727d0747d8e49c454d62b87687a36958e6308f6893f44dcea8f27a95a122aa36a29fa94a267aa0d5e0e4338e61da2a8791e448f29923a978c294a7e2d9ea7e9c67549d0947d2f05 (by decide +kernel)) (br 76 (br 130 (chk 7 3 3 2 4 20 0x094c3cada968eccc9eac611287916a69ae668f8971cd1f1fe4f2b10689a5ea0a929e98152c7f22ca795ab647a4e8fc6c95a3a53aa232c65c446734e4ea49fa49d2b25e3e4da261364592e9ecde1e4ad014d53d16c7323d1f29e36f348d4d4bd3f44d0d0f52b4f5110ec9319cfd4048f5792e27c7923d964db8c6589e4ba96459826690a3ea7e5153d2143390a3ea3e3aa5e5797e8eca5018da82f5 (by decide +kernel)) (br 122 (chk 8 3 2 2 5 28 0x03c46513c8f11d968f9fa1d886499a64690b2f29c6720d1742c13f234a48f578ce538eecd10b52c7555d1641afc9726c3f93f8a9828f86b11c8d52c831fc579a63fc743aca49b47e727caba4551d4f60247e6a4bc4cf32632b08b44cd313d3f4dc974c44bafca726cc123e6a369975bd371f49b29cc142e3a4fd4953d1345d7f4dca742e2a42c3c9a9392c2a29f52f4d4428bf1f89a46aa8e629d0f1c48921e8f4547ca7e9a8ce89a86498eeada0d9a4ad0f988279274d1d43510d1f43c8789a9aa3e418ce4a4ea8b45d7f1b (by decide +kernel)) (chk 9 5 2 3 6 23 0x008e2daaea6a368fbe4f1096299362e9c63351b398762fa1a418e2639124b97e8d0af4994e8785310c6b479061e66093c8317ef14dd0d47d1652cf347d5b3c44338d2f16d2e4dce33f52b20d33524a7399ad3148c8d31d1b1dcc147ce329cf320c8f32c1c49e78812be5333c57e8b08b32d1f49d239a85fab6f13cd2f52d4949e3a83a367926273a29944350b20d3f1dc67669a68097e4590d3f9822eb1d20cf338ccb48d2b334f22fc972bc5d1e49b48d174bcaecc5614e5332eaa18d6aea7289a1e39c051f46c52de6719398997efd07b0d9a9d43597e458d2448e3869fa4c4f26d22ea5a1e9ea369ba260ce35d553d43d1312e69a3644d0b27ea21a8a3311943d7c9174f50f2fc5f9c6a28ca26cc5137e8a7a6e5fcc56747d0b1fd0f4bce3262a6a8649906878fa978879e52f235075ecd347d0b1a4d64497f5544e22534ba2a63aa5e88d5545534bf86a149aaaaa194357d3555d538e91d5756929d0f5866e8fa468b8e31123f91eaf214671ce8fc6d3726d0b2870f31cd325e5e1fc971362e9968794e39a833148c692253747c8523d359e90f34e52106478d61d51683a1e4ba5242bc50d47c7d5f86388b794dd0f1438ecfc855752943435a630b0ff3525e264dd2354d4b5053d44d0d47d9b15 (by decide +kernel)))) (chk 9 3 2 2 6 22 0x04592e47a2e7aa1e91a6e8fa362aa4e751b4651dc694442d95e919a6879164792e3cc7f19c8b3d6569f21e93a369c8f28e9024fa6a144e346a2246de643d1b11a9aa8a8dbcc8f3d50d0d7194244bc75154052382a6c1cccaa6a129ca223492f4a43d8b68d9363592647a2e8ca1a91a127ac150aa707aa6e86a14ce21f05434fd16c79455370cce3104939acfe204bf20d0d4e51119c79067609169c8e21151b1547149d232260a788771c5ea4192936a343ca9a849ea86a0a9c8f14544941461459d4999e27ea128a9028785b4e53349c75798459d51b23c4f31c5b8290686a15363e83cc7546a6d0729c83204e31dc8f3d47d0fa7a8ea3ba127e9e28a9c67f2fc4cc83a56f33d50b27a6e1a4f58a9e28b4f9a6204434c50d3b5394d4a6a528ea565f9ea8d09e3891295916298b61c90b054bc41d1a79a6a8a9027a9c62da7c654bae4cd (by decide +kernel)))))) (br 88 (br 121 (chk 9 3 2 2 5 25 0x000ee7f02bc3d967ea368fa562da9632d1f4ad4b9ba0e8b1113f47139a0e559d64650f14d5b20cfb52c54519879563b8754bd593b5313d50f44607372863cab69f9f6889fb172631d264575145d294751e467565294445326e6e58c798f9f7270fa7ea9e97a969e9d652a627aa2e33a3b1b3f8994a47140cfd3ac32c44ed12a528ea39907191d7074e91b23e3a89b8dd1c8ea3e75a0612a4ea973d1a4ab1e5051d63288cdc8341d168f0ed555053f52743d1a39a628b8924d83599d511248326c7b528ba4c90f45cfd7a9173d54550c7b4a8552548f43c9b264838da9cd3038c74a143c39c7cfb41d137aa4e2a695a8293af2b8a9250a071d41d133ecd347e0a9c93d43d3f49c829169488e9eaea69a073741d1710711e86988fe539369baea2fcad132e71f3ee2205f338f6a5254514424a93b391e482ae64a93a3a9c43aa228b47e3249c98d0d4529d0322d1744c8ca72a2a624e8ea8b94ea8a2650cac4aae71f3d5fa97 (by decide +kernel)) (br 126 (chk 8 3 2 1 5 20 0x10f22c4a926458fa2a8a2839394c5351568f22d19254eaaf0f257a9c879064a88f1c55724eaba8ebad65075954112b193aa5c07b311548f1f51711b44cee8b8d383a4e4ba0d2a174408c20c2acb3e1e4e8e295154599aaca8f8b6ac666ab6aaa0e47d9499154952aa8daae81a4e4ecc626aaab29195657a726691e51d1b8fa56398cd1fd2b2845526e4e16c714b93b353abe489996979671d6568591691aaa4ac7725d1f11e8f8e64b8feac9d4cfa889f916a5c3cab42d1f51d2b25c8fd654198a0ef50999655ed0325d4f32ceb4729d3da0c545792eb18ea3e91e8c8ee83a3f05 (by decide +kernel)) (br 101 (chk 9 3 2 3 5 25 0x0829ea8d264731374551987a8e3a875265294156340c9bc3cf54548339a3d0b2ac46d36358ca7d91a2c90633a4e11b1552a558a303164831f63a93c559323acfc2589293aae1c8323092a468d639a963c8ca2c9dc40d274651145556829d641a1e6747881206879ea988f236a0a88a349b4541b5d67a8ee990ba82a554e499fc75875514879d71946c8ba4e86a6eb4ab2a9ac6aeaab1140ced2651e6790f4ac9941dea9d2ba66a068a8f28882ec64f52fd2333cf9454a138c9344c47aba5f99a76a6a9ca1a88a3271a268a9d7473382f2528c9d6ada963ae3e1d4e239a0a8e93288a3ccf9b88ea2b031ea76a4638a8aa0a0aafa7a41a731b4451938d133b8eb3d51d4149933e0e8b1054e5454ca5e55833a750623d2a4588f16cab20c452546f22c7d9de6a839d69ca3a889f2a1a0b2b4fd1516ca71acab23c43ceb95a7e9508e288b28b3ec4ea0c773f94a03dbad1b20d1e3ba943b90683a2e951e495a7e3590633a2e288f627a74cd8c8464ea2894a2a8fa94ce51f585151071133d0529d1d0ea9945d0f4ae4e41542af (by decide +kernel)) (br 131 (chk 8 3 3 2 6 21 0x019b1d4e4831d4759da88a748109d3e6369319a868aa88a723aa2c82a2275aa2299f67aa5c9523a9999e4ea5e9f91d6694e4cd133ed2e9c93947533416228d0e22351e3892a41a5ec188d4bce51146c9d4a5d689a4682c641ee73151294450d4551697a3266a7f0b222868264ea528ab391cc95505195784a932eb44c774fd2e1263d8e645a651b4fd0b8aa0ad32a60739ca751542d05478da678ee3b511455053ed5e5390d455053ad2e222829c4a52854933d0b1565727 (by decide +kernel)) (chk 9 3 3 3 5 23 0x0093a66a5936baa5632ce5315151d40c26c9787a06939f63bc145257587a3a81bd45fc2c8792e8195f1534c8fbac4da2625638d55451949d174cd42c53a56668e7357c91a9e83fcae0a2068a9369aafca77a84d5f2a0a0a669d48d0ec9320c9d3d5f60ee8b1ccaf34d151fe3e23aaabe51504ecd54f0ab159ca62a8a1687a7a67a5319414b38374cc9323a2ea6255a168a8fe8299c57a1a0653936f50771f4a543d1749df251deaa08f54e4838aa0afb29e0a61da5255234719ca0698a0b1f47c6c2fca73c8fe11d329e45b4b8ee12e5b1c4bf1dd472ac6d554834751a9c8bf3e85796d1d1f54a2a8771f557474cf1b5154593625c834a89ca66468ce298e29734caf40c6b1f4654351f4e89c87a4e84b93a578f4774e48d1aca7329373513693a1a89a6e8fa963c84da9caf718ee7d9a70522c41a563ca36878e653a6e1ec7503135194bf87a163b8d325ccd419168ea3f152624c66a35a169391b22c6949d06954c9294346f4dd0333c99263151c6a79f6a3a4e99a6e859151ed0342c9b3348b2753214f58ce635a7e9ca32a5a673549d15565378ba0b0f26a98c5c811f4672656b878f286aa6ad8e28287f0ec8b1c48cc163699846cc5194164e8a93f1753352d0d2551522e168312e87a3685916aaa2a81a6e52c751f11 (by decide +kernel)))))) (br 82 (br 101 (chk 9 3 3 3 5 29 0x008789e31a2e4ca368f41cab20d0942c0e31d46a2e877538e618d274fd1e3d906eb53a2e33abe9589e9399e66a8eae9070f42d4509579a630324c75c6e321419cbac97c6c97c3e021ad3223e9f8aa9ecd5f227aa58c74d514f984a269126c859264f9d6539174dd4b1553f4a5474ac511d5094bc41a7c9325f1b43e324bd0b4a5ea40dda40d1b43c8cae2a08ee97a2e8da3c9316c9f829f229c9f38d094da268508648a9a8fa1220c8f1464e319568193297a0e101445d6a746cfb1ec3ae3297a061c89284a229ea6e8f2ac9342c99668fa67a264da746793724d1138d0947e0a4dce318c9f4ad232359a9f847c64f9424d6a58f54d5370a2198d627a963490a9f9364ca0288a3c833b8cf83a268b11e3a92a45a6e339068b92222c9152c838da8a165017584acf49d144590a5a6eeb3b9572f44c71c149ec5c418eecd8c8fa0ea7692a39a7a33a0a7da1e8ba3c5b27c2a8c62ea452b13a33a3a9e9f680a6a8b8ed82a0c769f42750647c449993912af (by decide +kernel)) (br 121 (chk 9 3 3 3 6 24 0x001ec3b8eb1ed1e95898c6d271dc9f40d4e7f0ce8fa36538f67daa2851433ee4eabace4dab6999d68fa0695a0e23b074c4fb47cf5698e33ed034ac632651f4fc8f1547590f93936ada068fa56a89327f0aa3790234a064a51143c992054e4d8b685103479114d52943d4eaba4e23d329d22c8ca3ad39e9ac29c698aa8f8ca7e3d811e9248a363a9a61ea3c9b16c831ea5d2649aa4f012367da6e9e8b630abb113f87743d0745a544d90b3787ade3daf680a8aada3e559f6137578da3226e978d6a5a1e9fa228da668f81a56699298387723cfb1ac831f68d93685264ab143238ce558ee8fa367da567f9390f28419d1943cba449363d8b22a8671550b511353f87b2169a4da8a2ac6d4f050aa219c6878f15450a808ce19d1145888cdc6f20c7b1ace34150f40d5114357dd681c7cfb23e80aa31b13a78a2307252809074de2281a3a9ec9d1ecd44c3ac8b8ca1e219f683a669fa2e0f44988a023d9362d85b20d0738d354a52b22c3fa6a93c3d331433f27c8526cfb8293341c8f3ed0f2a28f91695a347f668991fc4d124652053a1da82a5e7da5245c3c8545d2b47d115162697 (by decide +kernel)) (br 131 (chk 8 3 2 2 5 23 0x0088a328b2bc8f11e4cce446d1e95a449c9854149c9f06b8ca2294a3a4ea122725d8ca3a8f555114a4954ac5b42c9f265d67d90948d3f578eb514fb4264e0eb42d1e57c645f444759231d69899a124fa562dc7d274452f2f1454e5017893f849224253f46d398e9f64251d88909444809f284a2235a3cfb939270919ca9230a4e4fe9a94893d35294fe8aeb48d470519ca7e4ea531b8c9114c89f245474651b4051d85b348da668ba56669f2595195d55d3e50a2e93285a7e8ea23132aa91906479a64a5412153f23c8e9f6d3465018d88525caf5152955434d1ba0a5eb6af29ba7efb4451d4064f05 (by decide +kernel)) (br 136 (chk 9 3 2 3 5 20 0x00055809049b1acce8fa26699fc771653310543cce8492a972ea828d28792a8326687a5ea6a0a4b94e8c89e498c63babc308c63f9a644a862a92a8b11a12a57a9e86359f625d069cb3439d02328fa4487d94e419d73d38d1f34d132bcd666a744492a359d6578672be4e3e91610633a5645c3d1b4e51f44c2553f13c8b87a3e8989529e37431d68d90595a3f2740cfe858aeaea9c904451ac8b13d361f64d99c834151f69a64739f6379c6878fe4152e938e725c6392e318d228a0a4489e6733d3666882a34514dc5f15c7308d4cd27555d6671bc9b538ee234d689a0a8b89e678c64592f431641659a98a2682c644169aaac9cd342d0622c6b4f63e850774cd2f1bc6325c8322d2766a0aaa9a67d93698a7c8b9168f936879a64fa061d76319ce74fcfb13d0342c8515e3ba7e1d8b227aca8590a5d4a49f9783e8e6938bd373ec8307a419fc8b40c9f4a90f20d2e47ce74bc6755c9b4a5194dcfb34d3f40d1b49e0a18c4491ab3a32719ce8f93269cf5034e88b9f645a373d13f1f4dc84916578fe33a7e7d932418651ac834cc8d4161e8dd0c4e5d64289294ab641a8e8f95e458a747d47186369bc65031322b8ba3095e3190a4f93aae90640537b6c9d9a8f (by decide +kernel)) (chk 8 5 2 2 5 25 0x007744cfb23c78a1e7d93b3931c7d92e82c9d032248503ed9595c05298798e5591e3b8a99d647bc4f538d3d8e88f82a3e81901415034c64e7f48c33a02788d613cf542a6c359f693a1e3d92e49936919127590a63b4c639ea94a5666a062d90b0b18e3bc15135153d1cd432244a88227a3a398bf0143c7ca0aa73d4f13f89369a161f63d1d501224313d4f113d3629d063e5134e53550d4731d673c50142cf547d1620c771f2789fcd342d2220d3a49c834f5053ed0b668235ce7ac4d0b24c7f3ecd350c94a8a7a8ea82a4698a6d2745c9120a7ca1299a4e918e62ca0c0eb2c8ab194259a7a8fe334771547f1660a989f24da9d0a535353d50942d1d43c8c892878c27691a9a9f250e161fd0b40c8d7a9a69527484a0242501a69327c94d4241a90a24c65292653a8eb347da3e9ac149b47c6c9f (by decide +kernel)))))) (br 87 (br 76 (br 126 (chk 7 3 3 2 6 17 0x11f22e9a94e4f5f248ccd1121a8889f2848f1e62aa29223292a3eb8c8f9c69394e239161ecea3b8ba45a8a4ad6c6583a1a98c8c3e6d70f23e21ef13d47725662a2a2a88a8283c6c86a2a298f648d15514f9123352fa954f6728d93587a231320e8d8a6508e286853bc51f4343b2866aa290745d1b14f0f2ac8b1c5ea4d48b1c473434ca41cbf24cc745d274a8a71ed3f88cac33a2687a56478fb05 (by decide +kernel)) (br 105 (chk 7 3 2 2 6 20 0x09724c7d0319d52e33a3c9516c6b49c87bec9f31c4aa0a4c535127391752f4a4f543df659d294e5314bd3d8f88aa6a82a3a989227789d0d5747d290ed3159c9516d3d2746d49c9345c8bc55055fc6c47cca8a89c99505455f6939f3110751f54511b1ea55171944bd133aa8b299c8f225f555163a2ea224ce0a27289aba7519d4955489444791ccfb4162b07 (by decide +kernel)) (br 63 (chk 8 2 3 2 5 21 0x012f4a46b444cd0979f52b335f7271f6808e620922a2c6e3aa4a6e94aae55a7e488ce7d9124fad6829f51f23d132ac891ac4751c910fb52cfa9f45cc722e868dc54868d647aae9ba3e4f912a89f68ba227c9e33527487a3a89a02a5a0a398c695a2e45cd68f86712d1e4ea6a3bbd41751b0c45b3acfa8b916368b79f6a49f298a028fc9c8b3c5133d5171f2789eaaaa3f1b3acee15629aa6a3916cd45ceb43c1d479273c9d4739f27aa02358e64047d1accd4a656459f68b8cb1c7114c5173e64e6346d4c5114d575405453d4638d931515d638c1ae1e66beceb22d1b2362e8e69c8fa4788e753d62a95 (by decide +kernel)) (chk 9 4 2 3 5 23 0x005f8d6471dc9716cab104912851b1e51f4c41ac911ce3a654f4f94443aa9a4f8a65f956358ca4799636a545d0ea474b6a389e48a7a4b8e63c8a9b8e2233a36b593f1541475a1a8ea4e8aa2615c7b1d48f2446b54d130f24f923435348b17e66a3a9e9422e8d6f11dd276589f3d53147c4bbac4d2446b26e47a7aad8ba4f8eef11c689a666392e3391e35c55274365e1228e99a789428a9d43b974730cb398ea959c8955bd055a555575394cccd1748f44c7b19c6b8887b1dc9594ef147e373521a0da3e92e4f8eaf5115510f489d14cd38e3a0ea45a8af51cc9527d0d9488dd452915d5932d170aefb3360a4149c917552751d8893926f0f13d454fcfb45d0d1c7051ad1347c80aa2918962da1a87a6e65a567d93913c95758a1c75e23598f2f1d63992a668449cc8b4bc7b8792e3593e3393b1119a82a227c8b64598e3ba2656c772450524df68fc6e6a077659f266a564bcd44e65e7ca9b0d50c80a6e8fa0e959963593e48c7432c45291cc8e9f46d4f44d53d7c94d55622950a292297b1e9f8ba9a92e2d8cb515352b7d8ea99aba66a2287c164e71 (by decide +kernel))))) (br 74 (chk 9 4 3 2 5 23 0x04451744d0f29916a3911515138dbe52f41412e399162ece4fb7c9d61a6a1aba8c89630a8e959ea829d51b22e52534f91750522cfb88c1c1fa7aaac7d1dc7f1cd373e50f2e8fb424f94f54b3acab4d469a368b9f241d1b93a5e1566b014c49ea323188e98a6e7d8634163669c3c46ce7290c64b86e24c8e8322e55a3ea1a0afd348aaa728aca45d272ed3e5272128ca2a94a0a5353149c9d3ecf5414428b84ea2a7a8db3943d4715ccd4167f1b1474e52743d177cbf4ea8f1f282844c4527414d23ea96a891649c7745cfb33cf526af9274891fd060f29b8ee389a48489e5d1063e9123f8f3150ff274f9223f67212717c6cf51f46d4545d1e49d2247f24e174a749e323ea0eacace7c8fe9115c1c8d22e9d68aa7d13768b6a268daa66793a2d8ba398d2ed939762a2b8e63ea26b0aceaaab2585394565295a1249e0a8b91b7c98cf51229c892a09f23d6527f2123e50722d1924e3e9f69c9ea43948a8ca55942519829c40ef354c4737ca1287a2e7aa328aa8693bf4eacb13e27d0f52d3350c9363515424fd4660a3e95530b1944d0f1f5394d4a38d71519695a36a088f738c2839f63ee5250e12252fb18e2a4ae33053f4eac1 (by decide +kernel)) (chk 8 4 2 2 5 21 0x076a3a559f69c916388d64993e8e8d2711248f1646d22c73424793aa263e92e1fc715452726a938893a91e9ca9a55bb5174251926e53a2636a3a8391f48d1b41d1376847c4f17682a2a9b271c5f68cc152228a527eb0445c676592e718d6419373c53325d4745d4d4e51e66848bb48f29a94a3a19695c14e34bd82754e4f93343ed1b41d1f4f5294748332c7d4ae0a37a8a7c9564e1e5154a47746d67424fb49d3f434eb07515374f51727cab6993d19691a12a2a1e89a564bc14f57ea848392645de28ca1e8f9d699a564992e715fa26848fe23d074647f6692f244eb464510c68cc1d333d51b2251343dda1d47b45c5518ccd1293ee7286a9a1564e3cc1cab27c457ca7a26aa3c4d1b1222ba1e4b926bf47ca723c9f7ea229d (by decide +kernel)))) (br 83 (br 74 (chk 9 3 2 2 5 23 0x0454fd3d4cf2150950c32cf6408baa9a4eac90af94147ca2a1fe52aca0a75a648a9fa7a8fd4662e3daaa94a6e42a568ca045b1b47f22e5d224853f5394de22678851fc634d48f086cb48d2919b1b7c9351751125c7b31c69468c7454973f48930527828850b6249fcc74c9da4b19a4ba0e468fe3687a758f21cc691e4972aceb478a2c6c794c8eb0f24d8da88a651925d8241d8e84c046390749c994293a378ee6095648d96478445159495531405092ac997591123d1a50d0146509444851bd154147345d4b38cc108aa64471bd9639a2eeb3fa7c45dd623c392053518cab48ca2a7e91a2e9cb2c1cdfa4799a3b93693a72428fe80c6c84c1df297a2a2323fa2b1b565074bceb7698241cfd2844718d2723d1b2ae0a9110f49d450ed4891d5d8c8da3b932222fd3ac239424293e9e922768d282860a624ca23373c8de55901464ed4ec9c3f6de59d05114695144952e4f1b1022e9da9488e9c9ea4ca0a8dc3ce64d91a465454a499234ed2868b8d68fa57273d50511a829330327a7ea0a978555e632948d60f311236627ac3c4d8c629ab68f8df1b3f823912812ad394148d1a52ef3 (by decide +kernel)) (br 130 (chk 8 3 2 2 5 26 0x01e4c125c790f46125d828390681a12a4a3a33aa224e3cb04da4f8a266a9a8924d1931c9b069798fe84aea9fa5e4b87287a0e1b4b6669faa69368da440f29746d2b328d64faaa269224450f4f49116d3f4550727c6b45d2346dfa8e91140ca8a3e4b8d6399829fa526d45d1b3d4fe11c6b434bf48c893d53621e7f2452b284971049b1ac8346e4e63a641e67ea9a8d99d1f4350748a5284a22478f665871a0648b34b93f5273cc613f98e43d0d4a51947c8f4049147503545074249b232fd49cb7a864cbcd2e8d2569991e869429188ca232b81996222591ad492847b434cb23cf587a4e42523545197e83f93697c0c3392f3327d7b4a432c6b608f234a7a4c92e4da23272929ec3de60ce8198e8fa32a49222c9e68d504799ea2d906479227f3f51726e3685 (by decide +kernel)) (br 102 (chk 7 3 4 2 5 15 0x01ea80a9a8ca74914243c5394253d5548d9517aa1287996a194a14fd1fa478f665a6a7abe48ca6a69454215031bcb27ca0286996558cb111fa868f22ea227f31ca111d234cccb46d1f2341ad1ba1a4ea89428f9e43f9a66a1e467504634350746cfd0353f9fa88ada6d8a83e4fd33c6c135fb0f5047f4551f40dea99 (by decide +kernel)) (chk 9 4 3 3 6 24 0x043cb931d35515013e519425111014666a9ca8a81881a1ef54ca127ca229d08d9aa4487a46a9936ad8aaafc54232f34e4f594aa2849f28a8811bcfd17240a74c71cc6188891954d27691f3cca13c5294fd0f26d1510646c44694ca1419582509fa229264fa72a691a21a8ca067f21e81a8284a3291a6663a0e8d534814e85b88894c3d11475152447716c9aa4e8aa06489fd320fc9b2448d28633bccfd48ca6a3e4d89279a1a99445094287f3f54148d01184304fe4c9264487f49c552047b4691e3b94230cd5090671edc67a942639da4fa322aa0715141545ea869da608aa8ca4e8aa1e88a12852ecbc970ca1fc971ac2a9e6b95d48f32c911fa888f149c6b4dd329f9269191e225013f53124c8e8b68086a3590688a644ca3e966514520498905012e5114648a479da9d2866a3f50126c6f16463464889328c9e280a34ed1a45d304a1a68977ea46808ba47ac27993d8bab62363660a3e1e9433540ced41c11ab92be99368e64f8ca9a8aa839431d7a9235ed035a55d524a1594cb3b57157d3141cfd2228091e98a3a475114c9031fe5e6527e2a11b45d0f7aa333145455424998828caea8a8d24d8aa12b4c5e6fd1551f5d5154fceb17241c653720635a6e7a97c450a08a27d362ea14f57c9e4839fa28a999ea654550352c8d3ac834ca1213523477455326548a32398aa2341069a888b67eb2c970eb419228d902994e811b1e509a6bad1a2aaa23f33d033d51545cfd08327dd64b9363786b40a2e2d9fa9d24498a561aa4e8f93e87a22869114a45f75a64731064d93e87bb50abf (by decide +kernel))))) (br 80 (chk 7 3 1 2 5 19 0x00819fa75224594e4f93346b479ce9126473a3611a8da3c9f3f60a448b675b0419cc1478eed344c65b3c234c24091289a2c9d0aa66902848c239a1a8aa0a459dc834d4fd515311045327d43254fb26c734c8de488f52267d8de7aa2a8d937053f582c7 (by decide +kernel)) (br 85 (br 74 (chk 8 2 3 3 5 29 0x0093a6a2aa449d7c9da46a02998babf26c7b17d1120cfb1ac9f3acf334ce723249d0b4e47175a6e4dda641a3c991dc46d1f1d51e4c8611fa719d53f20c12cfd8da34d3154ee9b93779a868b20299a3e22d328a9a685a32378b62a9ea4f9fa768c248b1c4e8737e9f688a724689a9d491415191054f54522ce32763ea193621a7e89bccfb1e64fa7e7da13113887722c691231912c6d2353f45c1d4811a63e93a2efd455094451e97 (by decide +kernel)) (br 78 (chk 7 3 2 2 6 19 0x001fc4d5064da2339594ed40cd322c97164f33c480a221f67ab1ce71ed062c9e66593c8925e89a2e7e9f27149cc12249147d01425193ed29444ed639e64bd966b06f27c7f32cf341b342567341a02a3a2e48a124493e26a9122c8d4344532d5551dfa889ce1ce78a0241a1a8b27d111ad3219dd6bf (by decide +kernel)) (chk 9 4 2 3 7 23 0x0011b4151d1b51e3c5fa8d38c7527c232989da7daea84a1a8aa1675478bf2048f7e89f9b9ce9108299dfa798ea4dd1147a2c7ea1a489128a8474e23ba5622a927da5e3f91e23c894245919a344149e0a9ca5c7193e659f67a9a6818da6390342cfd32cd326c9f49cf311d47b8cfb3592e1225cb9c7740cf526c57cca3a882971b62611b3a8fe8e8d6819a67ea328f26c73206939e63199689a2e958fe3088a7d8e644d1d4ad434b936894a4c7127448ee849221dc6b1fc2b32c8b224fb4fa063ec776388f9dc9b435433ed2e27d1d40d1e8ba360ac123e8ba6686a323d9d68a9168291a4f8632046521a8aa330350c8b3ac7ca0a1ba7a8e9fa8cc6d1e1b52e7398ecd0fe48819e6a86a9a819d47101d34d273a91b405157aaa27f4451e959ce63832867244ea8fb1ccf063a37152449b34cf140cea7f136459fa69a86949226d3d43a896798da338391347f3cc674c4827da5c39e2a7aa26263995b127738827750c5d1cccb1228322cfd38c41a56a1936104912346d4dd59515f665875799fa7a9c67f0f38f9f61273f63e869d4fb2093e971f681a369fa1a2487236a2e1a74f3ed174d49f32dea1a6752369fa2a7d9fa7f38c9ba2a8b2ea3c22c7f8e9a68b9f67aa260a067479ce95c0c5ad2b33826d14353e44938d31455631a441939227f34cd64453d4a51d3acfb3cd1b42cf50473ec71a5d1142cc744d031acce7a8e63cd168f8e78d9dccb01b9fa8a9d52e888d645cfd445150ea31a06671dd3d3f8eb8f9ea47e364d47f3ac6950c6746caa86e3f8ce9fa6e7545a3d9a00ee0675434ce9b09e3da3c37174530a66520c73ac66b27c8d90686a222590d59c6523d0d4a52340d67238e27520d5b33a0a31a567385e21a6e8b45d7e99 (by decide +kernel)))) (chk 9 4 3 3 5 20 0x008da051549d31435392fc67244fd0cf24511415fa94a3a13d0344d3947582799ce1827a97e78a726747833a3a7ec14f513d44c8e44bcccf0e2914bd2e3f4da8d0948d68799e799a4bf888ee48a72292788daa08522a9fa673cc832447946863c8c9118c4f1dc833cc7987a7a8d91e45aca99a4620e32719fa25c891ac8f79a2a691fe0a85067479f695a72898a79163b8e28f44c3ba62854e478a8639d1ebf20ac78da1a7523286a721d4854e50d165552ca35c2427bcd0346ab23c9e20c146c9f131e5655550d4e50322d072fdda0ce45a269ac6d0b4fc7b1fc974acf31adea4e45946d274c5175247f244f11e50d7e9391c4790b23ca155517e3cdd5030d6f31b45188a745d0f1465292feae9ba3e52e2e858eeacaa271a1a4597e949551a8e8c14748b1fcc742424e83bac7f8c9f64da6663a128ecbd0d2fcea45c8120e60c75414a4fb7a8c152cfb4f49b31c971fd113f62a2123ba2a448f283b0519444e343cfd122f323c83a1ea5a2a8498e8b04b3484b3047ea328f88660a2d1a3fa4e2d9f68aa123ba5e0a9f (by decide +kernel))))))))) (br 99 (br 82 (br 125 (chk 9 3 2 2 5 25 0x03e5e280a6b1349d050ea156218a63a9fcb6a267ca6e022561209b4ac04c92860a3e4ce4899a27f274d4d74c5393b4f54ac8d0cd154ee2fbe44ac04449ae33901203395ed0952527a3a46a7ace82a6d4628cab44cc91fc3f94e9ecc4914145d3348942c6d0b10b78a728fae2698e62a922ba92e6ba7a5090b6692a8b828927408be42de2a32bc7328442a564a9329c9933d9489d3254951453a449f334a18487b56ca347ccd095c7e82509324daf2b0c9e0b0722e8790a26c4da648547d1b22e488c94c91a2c9a68590a8fd2cf296ae69f9e27f2149d1e50b23481324d7244972e4595746b8993e2152b1a6399022c9924fa02a791a35e5685a3e8908dd34c9265124b8d74091a42a169b5191b8288d133354050747c59668770b6d705b1e92e7f1bc6b2bd073347323423455a1b245927c9147c4ca122c8de358fe30a0e4893e87c2d2b11 (by decide +kernel)) (br 77 (br 130 (chk 6 4 1 1 4 14 0x00ce6f9af114752727c959ca328ea9e88a4e95933012725108e4fa4cf24b96e83a4e99a7246a84809327d21523 (by decide +kernel)) (br 137 (chk 8 2 2 3 6 17 0x00f5285554c4670957a8989d6eaaaa673548cab2149caea73c749c90b2925687a641d50728d795754122545464fd40bc483a364c87d25d234cd46238fe8593a20bc52328d03505355bd3d574a3a469ebf4ab41c2794699a8e948ea359127a8a3a7ea08c691956a7a14fd5093b3933be45587f24c8b59c4f37d572391a35a53111fa319ea8c9563a942214971aca3225517ca3a94b242572d4e487a46f94c99e559e301 (by decide +kernel)) (chk 9 3 3 3 5 26 0x00ab3f4d74a5191047f4748b16c9f112672844a61e88a3283a4e40a145b9fa20956468ea4048940a06888fe3ba3a114f1504ab4a5112050a4fcbc46d23a4891bf66a20a4ea7ac2649da1be95c2d7b46d2734d6153d439494334d2748d755a5355c63a3b51d84a5a1fb431153547632998775bcf525d27475093252b8391b1dd078090753d2b55535888fd444d73c51d2473534d551ce64a368e93554622aaa132b4b485a56a29ce849ae88a370141d3213aafa36b2ca5455852d29b1d3247ea1619a9b6f22ced1448518c6b14cea29c7f13c5b42d3348d1b3b4851adae22c631ac535b87f2dd2340c3d1145f3b48529c934f9933111b52451575353f5be4499242a16f508e96f434b5029ac646f99e3249f98a667c8c68cc44448999f26ba4e318b685b7d1b4c8d63e6224fa3301a5807aae8d6caa7b7cb74252d3249f084fd54437d263d4c62fa844f89f35d1b17c5b1fe8610a0499a0e94c443d66691a370133c39d294251d2850122a929a9015adf24083fb7d0346d236b8c6999e9e443d0280a2217cc935c9f1fa809fc2da5c8b444776f927075958fa4091180b9d2941d32950f998a0e959ea144d64484cd11225199cace7eb4c99c8d090b70b46c28c0c40e172b33878c751b1f27ea72769ea78a6a3c63a3c51ba7cc491a1248cf142e868da72339233e91235cac458ce4ba3a3ea123592b073a883a569195c4acee7d40c532566b409392634f444e70674cc8e023c5354a5675d52d0f999a5f3141c4b8c2429124ccac4cc04698ce3d8a2358b694a0695c4481a8f19080d2c6718cd31ec9953cae99c6c94a62a5a7a1fc8daea3 (by decide +kernel)))) (br 83 (chk 7 3 2 2 4 18 0x001fc5b334224d7236564fc4481be4ed17495414f508fb5cc921f232853527c8a1dace5093e8b90345ca143dea64cacf25594b49d2f2328ba1e46a6a5590250cbd4127de264cacd613e4c90f5092e32cacf93259a2c90f4aa0afd12a828f12849542511468ba12f918de4b92a2ca0b2b7e9f24c8c63c6323c5012dc1c428a14d4512049511dea88a02489f2669331b (by decide +kernel)) (br 107 (chk 9 3 2 2 6 21 0x11f4652b4448392e31a1e3da3e99a1688a151b26a8ca442655d85a328ea229e8be7c880b7d191dd1141cb637c9942cf9444d346533458ce19447535074bd1f48d2d25a3f8c681a24993d85d3f48c9fa50a1696a6280d2d11266367910b7ea2294a56788df1fa94c2d194ad264c47741d1d43c838b68785e3ba66a3a96f14ad290822e8b95c45d4e47d41d411bd571dc757eb7d162152f225192352d27497175568dc4c8daa2809fa2068db7d4248a465ca230509d144774d491959f269a1699a9620e854b51f18d3511d0b52d16558fe4f9ac415497ea0697a1655a2244a668d88b2350b2ac894d48112e7f27d114cc9291a021fb312245541d1148d05404f607c3f0dd0713c3b2ad3248a54be4aa0a8193a5589e339122c89d1e46122d0541cd68990a989134a50541d1940cc62a8ab2e5354ae222adf22ac8c91a31a7a4c9227ca262cce47cc45314a4951e299c1d056991f19d671d4773e5354fc8b41c4aa2215a96428ca4c8ce408f63a8d72b23e7cc4d052adfa52d392353334c6707719d0298a5af54450148e36a3 (by decide +kernel)) (br 131 (chk 8 3 3 2 5 18 0x008da8299aba84845a065b2b25a4ba129390b1d1daa8ce44fc644bc7b91a2e99a82858ea89bc42cc1511202b090a88c8d5f545193c463444d346c319dc319a73d5192b0b72665b0b44495a128ea22779790b264671bd175c4aabc48d4659a575113e51d46d392351750d71116d346626890df49c8d42e564ac9946c7740a324e5226999288a0295095a92fd3c491334c2a924aca4f9476162e27ea031357d1f27c668f24291a8292a8e9dd16a112645a168ca268b8b64f94644c8b1d4b7215331bd0950a0a0c248a02a34a82cab68fa7a7aa128945d05255a66b (by decide +kernel)) (chk 9 3 3 3 5 19 0x0d31750139d352ac3f2152b2063ea6a7ca569493e80ce42253d1f48134e9a94a627caea27d422850a47531574851f4a127cf94a5179cadc2ac8b2dcf999992aaac68c8fe69a164fc441d49f185ea82a227c992fd10b4cd3922d4624e9acccaf215711fd194bc5388ab6206f5325494a4f94f505205117e8a59da7ca2285abaa2a7a89414a13d4fd5b9094d45092b3915f285f301465114f505132428f6918d9169688e66932979e3113b4f528442d423f95ea0a324a8a182bf50910a93889669024a895225394c51d49d3257a031b0953aa0264916429224c9129ca222ca8c508b23a8fe334fd42d1693946df1163fa463ea223a9ce968a61e9014cd3d33481265114251250ade567708b2350b6fa024c8fe8ca52698ce7f4645939d3342d2334cb70d331a8c6f33c75146ab44895bf47a9e27ca8a80a0a9aa2d1d33c8d2acb75092f2452b324f5165331f30b2848d1ce8c9ea428b25091a48c6c4c53523529284594fd16298763194620616df07c8b66725caf15d425c8a2888b28fa0a64bf41d4f55153f52c59449e2988c694942b73b8698ce8ba25294c48123297a7257503214817aa627891d7ca8d0f11c7f1e225a78ce4452052b404e743d1285a52b72842ad0b325054b4f12dd424e95e4abf4d713 (by decide +kernel))))))) (br 92 (br 130 (chk 9 3 4 2 5 21 0x04e4b22ed050d4d4313f479444c114421b353a9162c9a691182519ea8ca1a3fa3e2f9065048dbb53d1f60e7e94b1ed7b4350328c9143e2241dae9d0b63e916519ae4cc792750622d15838ce7e90388a7cb3922918fa8789d2449f24d0f60a227ea9c8394e419166b844d264190a4fccd071064e8bf1b16d234243ea5d6e4ad0f44cd727c832269318c6f47ca727c831e5d287dd49593a8b93e319ae538c33922c979a895a0ca32569aba52f27d6141e4e8a89ccac9aba50748d137ea844e62260a124fa2a8c8c29186b3048527c61b88ea3d52b388aa3b93e419169392e4ad113ca3519454751866a8ea9208a2a90a8d0e291a269a94649a12751268ea0eac9e527455424884fccee928c8b2661ed4b1848b214d34fe72911a50f0228e28d3b4a14fc619c8fe8cb04429ce9cc461a9b22a275a646d49505364fa1a16756c8d6092e6155950aae8b8fab0ce54b4544890a5192e50d064e12ee9454d727c9d22a4ba8e6afb (by decide +kernel)) (br 58 (chk 9 4 2 4 6 20 0x0f14c478a6d651751b274a13ec8514278a929a982f55841760e35d4f24d074250d19d3e3da363b8fe4a53348d2d41d7142499a1a7383e1f8ee819a66b4dcbc3c50d498de0e2869aeaeca5313053a7d8474856f8f23f8c2aea0ef52a2a0bc447531215be2b8feae8c2a3a5b0d3ed371308da4e8196aea9ca629189b4e62a6b885a3e99a5681bd52339cf11ea9c9828d9a696c4c103434adea73a2678a6cd78e84da5f091650b525074e4839ae4da731544c852c238a164f8deb9aaa46d0b959f689a3ef5948769129c93946d33a1a8ea7a2a9b2528ac4c5f35c47512458c2509228ac7c949e2fb9a9034253524d3f4b48912294a6a2d91291a5e98a2a8fbb5071da9aae296a62fb1bed734e1aa30914a51d20c8149a3e7d90a07a78a12b73b4fb2151b49d0335d1f256b0a628fa36939e23d8f2819f73517d463f83f87f41946218ce9c8be94cacfb40c81c7c78c1d3e3b41fdbe48a56a3af22292f0f666a6a4461215654c54908449104510f6724d4df9693593899ab73578c7491a66b8a56a3aca7dc250313548aa207a91286663f9434d64e122ed8196597a1296c3536e9 (by decide +kernel)) (chk 9 3 3 3 5 32 0x04e89d23298a3a679e28d2443b4fd44686814d94e8f94213eb29125bd2c9f4be56aba7e69a069b20c1fa5a6ba069d49ca74cd1728427d1a27c40cf50342ca14be56fd12f76c7d3935863284651ed1b29cba35c9b3b53353c9329d2b86cd411536419ae8e9025084d9068fa3517204d7358ba1e51d53a142c2609da2e942792dd0727d024ea829ca5ea6845d497ea73351653341d414690a20e429365b93e814e48d08da8a845bbc5418e8834ad1f274a129c3d1850b4748513d95aaa99a3a429ad3994bd44451a4092250e5f15222b892229e6a5093efb085475ea7e8f522c831446333cf141cfd4684f1e5414f5331ac654d45466a8aa8260a3a888fe489f61be6096f35474ca23b2918cfd42a040da99a32aba8e6720d0794a06789227e9828d4d867594fb135505195762e6090d304fb22c7f20d1941cd794a628d4b53a1fa813ecf12ec4c29ca122641a3a6794e78a2281a2e6b88e9e26b46d428d102509e235cc11b49129c7b3ec5b87e608ce819e29b469544888d4e47b22cf14bd2731a066096e348ce6511a48a5e6a24e9cc344d91a2ea1a93c448114eb89be0e449205233c53693c7426c8324e56fd42845c5ca106340cda8e90645a353e3eba43192609131926959954d434771f5da05d3ed0a968fa8a8ce633f52b0634293633ca474a3a539f67a9fa8aa3f3527d02a3 (by decide +kernel)))) (br 80 (br 130 (chk 9 4 3 2 7 25 0x0047ccd1ae8992e419d4992262ae3e95a468d92e49891274f52269327c9525cea87932710578c64fa122f8ba388d75174a3a9c835a3e8eba5151cc8b24cd737cee44cd74748537dea0eee9264735854939ca2a7253666418ad92641ce6368799a539333595866a8b1b44c5b37d1583a341353bb063e4195e12a8f91a1da3a9ac6c14c854193e9f9828492a48d6c972feb3b0aa5abea6ad62aa12714f5415848d5790a4bcac75749bf271071bf1343cc94a4d66b91b44d4b1b4df3252f49c7348c77ad9135190a45cac9d1e46d41d5546d17144af1649f1f4c98f92ba792e49846e3e93a473d41c6b1dc7d4e5294d54efd051a1b13584af1e5275252fa593e0ee9325c6069a939639ca828328a1266b17c7920c18583754e47d26545999451c6124354d4d54528c794264e20c7d1e52ee9106f5958b64d52f17d4f4cc9ca962f93a17deb2b49c28a8328e569a8c71f16c8b992808ea23c1e36b72369192286a4e4fa128a8c697a060e742adcae18255aa22b90623a0248a6a1d4da8492ee927e661472b4cd2f3d428c750f184749469110337d153f4ce87992a4a0e608ae318aa8540509358f24591b525271464ecad0f48d3325c611e4fa122e96789fa0ea7c6c9f52439e3684a1f2b48c1e475ad8ae918ee83ccd269b11f8da9eada2e9ea2a6b8558ab4a6922c8e23e9466092a8fc6ea28693e0a9d267295a968aa7a8fc6c6b27e6a4b814eadd85679cc3480ac63591a274859ccf54147ca08e25068a9aa1a2373f9c92f2b27c5854e359614f54520ebeb1aaeb3a3e4fd4d4f545adc1e4e15d36fb (by decide +kernel)) (br 124 (chk 8 3 3 2 6 21 0x04d8d685902498ba8ba1eb71234050949d0f4d9167d9ea539be47cdf2acfd262699567ea0653a1e853ec8b35cf4d71d48d95681a1293a16488af42527244d64b9160a6b72646b22c758390746d1f3d49caac8151d4342df6538a76b83193242a523cd0c774da8d3352d61435755b4fb43cf14a4f520d313a8de459fa2146f14c514fc9991637906389ea8f86d40d4b9ac6d0b2468fa7ab2a6a40a36fd5592e4990f4cc9d3f5352644a5eb393c423622cc51f174f54752943cc64ca468ba149742d6f13 (by decide +kernel)) (br 100 (chk 8 3 2 3 5 17 0x0021e8ba5a9e8da4b8e641cac19c9720cea8b90b130754348b28e56ab14b22d1b89a0693a9e4bc992151b1dc8b958208aa989d4854551b425274db9d07084a3489205464c99a9ea721129ca8c9910d1d4af60a349b27c832062a42bec1bc77518da398d660a9c15c752353e3aa164599c617e98244a3a1b51b35cfb3051d42a624d92e4bd0f0d6a5a3e46a3a97c4c67136398ef0b16d1b5b88125689cb51b454ab409d53d16e8540c5bc748d117311128ace546f529a4c8ae3baa289a9e808995390a55a361023ba0639a2a9c90a83a8ca7235ea1ddce419be95 (by decide +kernel)) (br 76 (chk 8 4 3 3 6 22 0x01532bcfd107789fa98a8c414254923a4d92da58c2339e24192e398b71d4256e8da06e94e45451b4ad0b8ea52818827ea73132264249b4cc6d5baa2a5a1657c351f1564d889c750b1cc9f45c832dd0f1f4d741ca778a6229b495c545205fa7d90b534a741c8b49cfb28cc186a142dcfd42cab40c8d8994e949413ed2942d033f48d51a921f66d41cfd37d7142c9f2059a42ccd86c542ea5a859f686886b349593641af23ca5b1d515033edd226cdf4e60260a363eca34051d1062a565311b478ba53949cfd1fb2b4547ec4c7347cd346c898e246a2a36a1669a3e8d9fa41936ab2bcfb304eb351d283a1628caf7da1e5387da368aa72ab26aaf37c424df7eb5c9ac04a742cee4990f1050b24c57458c11cda60ea2e872732150695 (by decide +kernel)) (br 142 (chk 8 4 3 2 6 23 0x0069bd4a723e81a4e80a6205d1862653902f547d31404799aa9286a56a342c9b09a9d549a192d4d4e78fa1a8b8f549c9720c794cd0b45e564a5171150b01b431184832e90af54549745e7294a56baa16752350d89adc51a249319cab2bcd31b626398c2988636b88925cee428f2ac9632ad4d4adce8694e4db044e469a171b26ee21472d6055146ca7409163c91b072de154cd1ae8fa9e2da26beacaaa93630a36bc8cba57414f54f3c5552aa366a2888d1978981925c735346718529958b6b72568f87a96906ab0518f21fa7f331ad2925d2b44d6e8da6cea11f3baad5b35c53a0e2f983431829b51460c9d0ae9 (by decide +kernel)) (chk 9 3 3 2 6 26 0x1151e26fa8c25e669474195a268aa368fbf4fb1fa80ba451a2a7d8f58da9d0f2568d860deb1345d275254f48c5b46d0b47dfa3ca867482da467542e02505018a9e2b70f145477519be4184d454851dc9b7e845d1b7abf535115094554e425151dc7d2571328d6e10aab46c7922d331b51341c451c49b2dd557492b27d4b2154347c8f9eaab43c5545398a128fa0e7935cfb21a839357d8d6215074d50925cc14cc933c65625ea4a6afd4ccf18590b525334da8c832bc4e4ab42cf12be5669a86b08fb86a2a13651a9e86a1699a2ab72ae6a60c4c34caf5187e2b88e3c93e858e615efb609074e51542cd727dfa3ed2e3692641a54435360ce7d155339592d3c6268f92b26d3f4b51f44ca35592a60a367dba4eb290da538ba2890235a2e44a3e49df6989365ba5e9e8b2a288ba0e1462e90224a55d253c247d53c854f5317e851956fb2dd2f8a89ca069f9be979fb154c5ea212ab4ccaf20c773046d43d134e484d543b8d698a1aaa8be9cb0a8510a5342a8fa37bf4af95a8eaaa368f9ae389829ca2684d1435aaa3ba726697b89a2f150fd4252744d0b455464999a539069546d3f52c731854317d455365699a166f93f5154b7ecad335348b1848515561554d67db0a51a2aa39ae89a721ac7546c6d24c8b335151246129c834abd65237cb728c2adbe81a4e8f8b4a07594a42d0aa91749f70d46c3a8d64d9be5b983151d2988c2388ba3585d33437c6755a0c6f29e563a51b504df35cee898a3204491c5133a536fd0d62832b26d39217131d54f35cce498c235c9322c9b3ec5b334611bc7342caf3c54646dbe20c754e5593c50f5bbd66a8d (by decide +kernel))))))) (br 83 (chk 9 3 3 2 6 26 0x04ea7228a0ac920ccd40493be53914441414891cd0d47d9234a5a9a90541c4d25455434894e9027ca5e81a3293c44f11e28ca3a869f24a8234f33141c3f93693a32448824aa0b110de6b9f2338d6814ea148287a789f24a85506718d362a9ec4891242a228d1f28c9ea429ae33a053a0ee911e49d082448a288a2a269f24b8b22e8c27b2a22ea02248e6818d6ba9f28c9ea4ba3a8aa04205194e5ea4a62a328be2ca1a9892a88a3592a309d1cc5d45485585029ca6246df2a1a4678a0afd10a6489d4552725c5d1cc771f485518fd204891f4851fdf28e9e23ed111f64fcd489031a0a229aa1a3eae31566a5e27ea48829a9231b19a8ba57114344e64e8aa7a958c288a8220c1e0a07d0f479334773f9462b8cac94a88da0e8899424c550f1fc8aa7e3ea0a86a5298aa29ca22954da643fa2e86a2220d614347747d1b9a9f648a1296a724aa022aba420489328f24ad4d0ca3ea6c671e4854bdda1928a865275469b7a86ba028698d1f50d2b9aa221113ca153594a2e4be3255849c9b8e8ce988b66b93e7d9298ca15014252d40c6323a40a5335749fa1ecf543d0750c6b26d2b3ed0922e212a1c9d0f41d1b3d501454a1c5df6c913640a0f114a895a362ca3eb9a5e338aa91ab6a79ea9aa327f09b41c668ba228ea028aa6a74a668da1e8ca4493087a670d3d50750511454fb46d365fd1f4ac6d4750f9395d3d6328508e3f992999363ca5287a54fd828938c2a0ab236a5288896a8a1295244850b64f90a368ba64a4e3c9fc6319c0c37d174654a90aa4a1f150da869228b8ce8ac1532c1 (by decide +kernel)) (br 91 (chk 9 4 2 2 5 23 0x02050d4448321a308f2a49ea89a3640a6c27c35a0e95a46a31e43bba4973aa2231a2e1921f4e93aa1a88a8d8345e264287a98c791952325c3d4d46d27d112041f8f29a9fa748e2368ca89a343587e2091a408a23ca161a899fa93a828892e91a2a838b68da3284a3a4350a649ea80c1536c123e7ca1a21475459119586521480a22790c52d424751fd052861aa1a38a5a8d8fa4550d4448dbe5358f8a652493a1e9ea3a99aaaa0a36a4902e74b50995a0e08e3fd0c5b78b35064345bd463cb9d33414c14d854656b09e3354f445a25111f5d29909c9ed111660e4f91628b1f1f31345c811bef51928519d0935a1e39d230d65188a34882888cb39252aa9da3192b4ccf935a1a236263d5030f0635352b46529a285130529428f29e8551ad0220b2491a36aa9ea89a4f0109abb6624ba0e91a1e7a92f48c97424e244cf528d43425075345f40a02750f2809ea848511e5013d5094f549358fa1f51b389018692b545411e5075266691c15369d (by decide +kernel)) (br 87 (chk 8 3 2 2 5 24 0x009120a9aa3e7c88a3c89119a9490d82aa684a7aa1a22714660e27a7149c79415faa5a74e9071649f222a12959ea8ea2a8d8ee468911c5013e4d35c519838348ca9d234471dd2f1b622789d2a31f4f516c451c47315c6745d0f4746d1bc9341c8b27c77292839ce7d8e29ca26750ee8d608cd0771cca37da351d22c7f34ce94ca243b9ce7d93a8295d48d1f454615b5334254141cfd15150d151adf7290a324ce28fa927e83d6a24f0f49310652a08fe9d334ea0ee9ca8a98a1a88a2a1f876668b287946fb46835a36938fe7da1f0550c8d1f4772e80ea0c8ba4fa862d9127f0f43b608e29a9a6fb3a50f24c8b4c9da4650695 (by decide +kernel)) (br 85 (chk 9 4 2 2 5 26 0x004544dc148b1d48cc4d2d42c8da1293a64fd4bcf5232424d340dfa7d955215032062214b6f91248a0659d4388a4e99a6d1f978831c42ca32958a6209031135c891ac2066a324d747d1b205f24592e8c882fd4b50109fc4489565064ba5e459fa9928a91899113f488a1a9fa6693a567e9b46344d2321445524246226f88a37d1b4d4914c8df7ea0e0a9d0ee7a87f465112755d5146b24499236fb89a4e46a12869da4f8474894293a7da52919fa4ca1b133b495a269fa4e919328092b53df68da3b054db043191540d0b50cfb3c527474c93592e328f63987e25a99c2d39595554553546cea6987da1aed4693288a32c1144f935c60932899928ca02889f67aa74f12f83b5a6939f6c13ba8c408358c6713f45b27c8125d1d46d1a3b89119c394cc8127d0a96a02136ed4d48d1d5173ed0144ba47d83f9e27d92746e868588a1296a0240a2a7a8813d53f405094a45f3249f6f888a15d27e89d2143093d26a4efd2343b89d338e69e9c4388eaa79f6278e631a228290a245111243d18c71338a28a8ee7f4cb34418de3b83d5298fce49139d3f48d154251b09c9adea8c8be94a2a86a628292313236938aaa18d685bec8da0282a1a89b5c1ac9e4f92237b4c8d5183d8969d0bc6d16c8b1cc5328c771748d0f69f8ee448baa190a3690646bee2204dce5311145915656919ea26e3284bb4691370545ccd21641a4e49c5b194851d536c909d4cc5d95c448d6f83b9068148c8b1b4434e4710f537d271bd09465029891642a0a8890691a7513175fa42d1508b204733aa52258d236a224f906cd214d326d3210a8322c731aca30fc91236fb45d2f1fa88a1adf404c223e86a2e8da86328a691a9e399f6754b51925645a369690a831069f4e491405d295 (by decide +kernel)) (chk 9 4 3 3 5 23 0x01013f519474f50772a88b1ac4091a97c1d1149d4b24e8491afb44cc646d094047da722ca7e6b8fb4e6beb8a171544c235271ae0e89a9e3b9af1d23e76a92959ae9192e5c5d280cd4ea24e3387a3b8824e8faa6a5691bed328941446a5a2b926299ea7e8fa308b26989aa1683a7e308e6a4bd4913ec2368296c25391f49ac540e5ea699fb131ea7da3693a2b013a8794652b35ce91f4fd1845f1fa8a9d53922c5160e8aa328d13ed30ea95c2e52405092ea72aaa9e91a3271324fd27c6f41c3a9fb2b22c8d1aed34342ba7e42515155514351353d1b48d2b0ea8d1da02fb8281851a6b886298ee2bbed329506518c7919c4f25c9164a3a308a23e81ec5f94a268ec552b0c54d1e43ca3a48cd47109e3e8e230a54288ce91a329a9ae95994488ce4ac5f9992a8ec151a4548b2248a92e651dc9513af54083ca462991a4490295a163ea5467424468fb15415329b (by decide +kernel))))))))) (br 124 (br 88 (br 126 (chk 9 4 3 2 6 21 0x01063c90224ca7264dacd5649d27222f2b44c9323c91165793eaaa142668f23893aa2aea5fcad1333d1f5e4919a954a78a6a19563f81e9f4ab49c97959221be57a6641b026692e5fcad2723e5281a264ad130fa50d074597e47d84919c84542c3d41c9597e5092e6995e9f9bf6d4ccab26687d652324437d365090646d132ace32fd161071b4cca323c912bcdf3b90f44c6738cab55c5923cbf22d3f54d2f3108aac9a638aae48942b1907918a34ac978f8b339aa8e332c40a3d131c69746d0f28c9110625d1647afc2990255ab6b39ce99a068d9be918e3938aa9b17e6f89d244df73956594914e64e2048b47c67164a149ca35a4714bcac44d1b4d9424099a8f90696a165f90d17cab1ed2e6f922479de6a75256bc9221432b47d3d2750f204919689d2454b1fc4116c9740d1f1245091e2d92e41a7a8f9de72275be57a7a4e9a6919470749ce326cb6c6c6f16c41a968dc7d310834cc7f28d0237c2c26ca7959970f94822e560fb8b2855b59d439cd95795751f5d422c8fb0cd40a4a141cee45cb429cc4eaa522693a16579a637c5f1ac7329ccb2bc8b46e1e2a8a54351b52ce75b49742c9d0f669a16830fa8691e93996538ab0f9493349c7f1aca72751b08aa3a568d9a63f93ab1a0c1fb023ea5286c3e2e273311167397e1e91e938fa8337d32204615584e8c22d8924e5754d4a51ac9ab7ce3b1a2d271be85a868ba2640cdf4da5293a3e7f2729a9be8b8cb37d4746c7f2729acace3b1abc22c9b41ce22e8f6970c28f3a84f34caf1ac9b1fc8b42d131dd2d41c97262df06f997955e66a3091e408aaab1966f9564094e4b8da2d8c23b91e9ec5c309d52295 (by decide +kernel)) (br 136 (chk 8 3 2 3 5 22 0x008e9951e5f89135c6b92265574454da629c88f40c974c4bf4e84553cd465946478eeb50aaa6b0f40c9712e4db7e563983d9fc97565514cd0b23d0737e5a8f8a78d93f20c8f93a541b49b35cd34b4bf274790f44bc0d1b34d394351f3ec48a7e69a62d723d2d3b93a2287a659a85d23d07262398ce99a3a32969819dc4750f1fd366d0f56a3e84fd0b5d53949cfea184145cc5511f4af4aa6447459574991cc830ae9650239a7296a44d327432cdf4dd0349cbf2750257ac639a7223d163b9566a236959966740cfb47d0b22c40a0d3334d6a26d0b1ccd74fccb2569fab28591647922df2648314f1b26b032bc9694e5f8ee4790657933274aaac93a5689a3ead8aa3c902b0a8646d135b4c94ad61605754a9af1726283a6e699f64b48b1dcdf56d032567aa5 (by decide +kernel)) (br 156 (chk 9 3 3 3 6 25 0x0012e3f9961f49720d36584fb499564cad42a93a4892e284916fcd441926338be2d8824e9323e8aa3fc5c1be6f15d22419034b97e2f8aa4fd031449920cfe751324991eaba06a797e6b92e6f8aaa3b2d20c6d244df2aa96a9ebaa3b1b40ca523695a3a2c922c2a1aa79bf353fa0e8b8b1c6d5b16d3d1b49137c1d51e9e97e7115b3ed1e559385a8fa3d8debaa4e769923894a3aa8aa30ea249562d8da9722691c0c9ba7e8194a3ab7c3a88a2d9067d87d91e8986a755143a9327d294fe4b4ed4ad4616d311d4fb48c6d3611e4d9f5351c51b37c4f28c5b1fd0d47c2110c6d5a8925785a479ae37ca3328fa992956e1464dcab26cfb5aa7aaaa6441a0e91a6e81aba5f8aa751323a99e578e62c9f4aaa267da6a8ba365fa7a98a45a6770774d50d4ac6b47d3d6593d1647d2d47546d1e32c8f0bf41ceb4325d0d1b43aaae9592f354f4e2133352d461061479f4a528e73a363ea262a91e38a46476064ba0e754d91d43c7745cbf48d1325ca56983b8761885a2e88251936229f55520c388da994f4a55ba2cb6a1e959ae4b8df2ac5b0758ba0e9aa2c4ea5e8627aa1916ac89f0f14c7747d031f69aa56a194e67c6c8da56df25d173f92911e3bafa3d9c47f4dd0329c5b2648343c974364e2d48b23622e1e6b88e35c9e4c606cb41c9d25c95a4e8d8d66ba0edf4d82e8ea2a8b24b8ba93a75154cf3894a1f533072ad3143da695 (by decide +kernel)) (br 76 (chk 9 3 4 3 6 22 0x11d43c3d2bd0729c8ea5c710b4cd32cd709b33d6a4e99a579ae4b94e389ec75126538e27f1494d8ca86a0e3995e4b94e911f46b8fe7887f4b50bab9065ba2ea8a7e238fa47a669b96e4b9c635c4d1b499dad491d53693c7495a4648aeaabc2dbe8fa1a35c7520c4b91c7d2669ba7a78a2691a6cb72bd278391d4f55345da60da20cd3989e355194cd0832d4ab3a99a9896e328b720d5f3c4cd2ae572d40d270b75a9eaaf91e5f8ea558b729c8f20cfe2d5a693c74912aa334654191e9185ad44718e931625234507a97f1d98a8e206b58999ab19f68f8b71e27f37d4595923358d9dc2dc9b95aaa878fe3888265935555297aa3a16c5f474838e66994285a1e46c8f43c5f1fccb1065a50e6a8f9748399a6d40d6a488832fc671434b4fe38a3ce738c149e220a069197e9b45c6b4349734d073aa2c26cee2ba6a57a4e398fe818af4d44d6374b22edf49d03a38af1cc3d27e9e88e969be7f1949b9ce3e94e5a89e9b42d2734e1e14345d2cd341c83c9c7d4190b194d31f68a37dae95 (by decide +kernel)) (br 111 (chk 8 4 2 2 5 22 0x2a7430e29b48c9341d3f514e352d6d1dc4d95e478ee49c6ca52ac83a1e4b95652c2d272dc4a996839ae47c5c27ab2cad5752d232dc8f24e1e9baa69fa8a558a5d4d232accf8d86d22ce325cb732e2e1b47593cc449c9123d56678c39ceb3a62a8cad2725693e0c98a4ecf2dc9348e1e06d205362c92b2b3d4572bc731ea8f1ecaf99e772dc93246373520e85a2e6b92e26e1e9384d91f1b48d2742cd71ae47a6eb1a968b8d63ec3c6a136a38b6578de969564991f1b2d26b8ea96c5d5d4dd2349d3d19d546630f38ca44793512b25d234c65a66d45690d4b726d451b41d51e838da2046d1e536919265bdd4e248a4f1d (by decide +kernel)) (chk 9 4 3 3 5 21 0x00089d8545476669e8b278ca52724e78a1e6b93a35da6369ea2f686a3b0f4cd171721642d2947cbf53d3d94a56a3a3e2d92641a465f8e65392b4335e5a89ac235c4b52a7f29c8ea469a9e22da7a9b94e4d51348ec29b2949317e4992a47c2cb709538a5a9ea3a6696a52ca4b89ae57a5a4ac5e1e4c49bcd5633250f2850b48cbf1163a95d5157555d634fd0b48cab9ad84a5244a745e06cb1512949124c7d95a4669a2e5ba920ce3ba8a52a16509ce5396e8b974d3286959ce5d4ab7daf21cccd2ae3e5ba2e71969034fd7145c75514a58e68187f26ca724c912963a4ea1673a2e6985becaafa8b1728c9b5bdd66293851a564e9028f8b24191e2edd4a13d447d2ba8855dd46d2754598a4e669c4668eb552de6a4ac9d3eca2955418da87adb891d5279492b43c9329ccf45d0b49cd328ab70713d49516ea1ae285d2ccd1b6aa9fa2e93ca44ae8e53838a84fb24c7765a4e4197e3c53144c9540d27479133d5312d56f35b0c6c50c9b34d0ba288b96e4ed246d594c912e458a323c9525e16578a52449569ada2dcc923d4735c97254d3297125d2e264aaa4a959334ea46ca325cd34fd5525712719694546c4aeaa8699a0e65bd54cd23d818da7b613c65215f9592350c6d96a7b758e92b325611d5294764f07 (by decide +kernel))))))) (br 95 (br 90 (chk 9 3 3 3 6 21 0x015d6995f2d54c9744d6127d2b28658541536564dc9c8bbc425481479010ea8ea26812549392a949272b50d46458f14054749c9543d3634c6c630d325d3e4d9128ea564e94b34c9d26c9f969e2435454d51d23cf14c64e25a93a96a89e2409134d4755748d1387a020c24da4e44cad1f25689a3e774051720e36b710b95a02b0a3a838ce1164aa031b0da45c3d09475034d8a357aae8bb2c49d364b8720db3150455164c2a8883a5c86a023a9263d9a69b20278a2630a8d12146658d26122c891ed2a0fa9392e69404754e824a827d4fce44d91625696a3a229068f99e69a2c6344818536518a326e5628e4f4d33d1f3c88f11298a2d1f24c834e91350d1b4ac49af6b791b13a4bcac35c3d350f56d02262a1cb51f2bc5798b0f44d1b55d0721695947274a8972749523d0d44d0147ccb8b88e9963ba2e4b27469818b742d1f13b274e44d54449cd334a068591e632b647c5d3f1104aa7c4b1847b1d49b55cc51e4b8a8a949352a28fc2d174a47b23e5a898ea97a5a0e578446ba4f22291dc4812552953d4545d090f55b44da62dc49a6cc525c5b936b392a9b98a67cac3c9029588649a9e91a524d8ea36a964592a65c2e1e0f6a68ee972bc955149b28c3d92a36a2e318ee83b4d2338c87a563c89e2d8c2b3ab7091dc83505315754b25479405672035b888da3aa8a58c8f83c2e4e26c674d44c5a7535051750d2b2dc5f2251f14c33a1e3a91e2f9468f8a6812623c90687a56579ce9524e479392529a9851749e627a99a788f54e45b898a58c2c511d2795a3e579dc0ee4b19d6e336168f92a808ea8b8d90f46c9aa4ea6c75414249751495ade2f93634aae9f23a98a4f392724fc7e0699 (by decide +kernel)) (br 78 (chk 9 4 3 3 5 23 0x01a46f20cf51d44895e358a24193e24556858758d8e740d161d5133c4458a27885f3a98aab35c9738bf48104d6230348d3953aae27a96578da488ea859ea8d9a64987ea6a651d4f542cd745a64368d671a268f12b42d0d4a44523cc993aa6459e2aba261f52d4a5096b926319ce918e6228f34b226f119c4fc0c324791c4994f92a229e3277e88b4ac28a5293c34f50722991e2c8fa7aa6228c7c458c628a963ac0c83a6e33aaf133c67221238a5233a7aa2a0235c9cf151c995d4f555d134084540d39256899fa81916ab9569ca544794e838ce9aa625f49593a02ab956c588848a92248f28fa527a9fa39a6275444551148922695a724da6a478de809ea22a3e4493298a2c38a5289a6a1c493536568fa02539ea8131636a3252a68f2389e2498da34aae2627d25cf123c8955d1354d1145d2387a020e69f23cc91e5014464e0fa949447325d0123cd316c7912725e56ada02839a68998e8a5341e4fd4e48f1acd3318daab8b6499a52328c5188f4f8b6999a838cb52344d297a8692648f3263632499224879ea4cc04970be92e9987ab6899015353519c698da12710714cc448dbc5160d795a2e89a46969eaa1c3d5b20295d151f20296aca889459aa5264a1e4d8c72721e3494e4d9931b42502b7 (by decide +kernel)) (chk 9 4 3 3 6 25 0x008346d4343cf11ac812c2a8a3e869026d11f525134dd1d2244948d414a546578f287a06256631c50348c8f44d4327c6d22d571e4974dd0f9a9d4579464fa068794e8ba3ef5106578aa5383aa8d028788da4e84906499332b0e63ca069f15e4b8f69ba170f8889aa4e8d9a67225a9ea26aaa1a9ca8c7922caf23e02545390ee238ae4d55e248c2a192e9ba2e751e48f4043b863578af4b91e3c8db2740d0912e95a2e9ba4f0f38a5448d1f9aa3a3c4fd4d46f1650b8d92b20d3950c7b9387e8e2448ca479d5111643ea92954348151a1e53a448e9e28789f43d3d47dea88adc89a3693a8a1941fa96a3641aaa26a8912751c5468b8d747d0b4dc6d2049b5594e8893e07147e56919ce558ee8591f81a268da0eab8e6a3236a745c8391e41d31525391cd0d1dd1151939a2a2f2743d2a5bb24d32164d90f55d2344d175b9e228e368195613781a4e4ae1285a8d1734c55abca3c6c692053588814717a6a949a4758d9fa9b8f224e87cac3a9128b8ae4999a84a4687a6b1b52c9738abc7b29c3892347d1348e9657a4e66a0671524554354526261505fa9aaae6490940d272ae22808ab14f314d5474251341c4c657298da8d2a19ca7296858ce3d99a918d350d232550b8487741d2948e3680847512868f2919fa95a7a7750e4e0cf1b16d2742d1f29d3781893a06894a44f2067d4fa8c5b93e226858fa94dc4d71d61e838f640a3a14d4b16c431847b1dcfd1d64e1dd271069f58d07849a6ab8a381a5d32c5 (by decide +kernel)))) (br 102 (br 91 (chk 9 2 3 3 5 28 0x09f45c9743c813c50b15e4b81a69b110c6814b501418c28d9464e4f144d0d4050f4751246d1e65ad4c929c49caf28c7b83a26808ce8da1e41c42c4d713c46729a8fa6a8b46d0f44887a663ccac514a395a0eada3e93a6a788b69998d4e23687a4f013c52927cc91e51e9d11343e568e9e293a5a83a3e2ca720f25d29c7723c9d585134f602444f15543594e8d93a899e48511e6131284a5a9ca0e9ea26e23f4418ee8fa366591642a046129c9d13a8f4e52d94820596ab9fa2f88e6f8ba9f44d1f2bd071851b22c428c22ca5a40a244ea3687a6e9fa4e4295e3fa3c978b83f5063b90a815147f1846985a943c4795a9116290a5387f22cb64b847434711f423b14aba7291a6e9f92e85c4c5b2367aa9cce0c2124ff2b3c4f519d5b16c959ea8fc6d0732c076674354b18a7f24d339587f8fa2678a0e659dc46cce31ad45d1ac731c4931445f959967a8a62da0e3ea7a89a3e26849e16a5cac5b47c7d3d52e810ce4cd555fe56289ea3fa7e3b82b8ba3091c6b838692045d868f51851e2567ad6c7f8f8e28b4188fa56298c623a46a58b6938d2338fec518a398fe869114fc8941d163ea0ca732d2d3c48f2462d9063388e6b3d53e081554f53893e44a1a948f53eb2c9719c38a6aaa8c239a26338fea7a1a7a849d847d44ccb16d02831e2a727a8d9ea368a64fa3e1e99 (by decide +kernel)) (br 83 (chk 8 3 2 3 5 21 0x000f6848da23d075ce223ca1e951449927c834745d19c8f2651f225435163699a06ae8b6a0a1250c6b59c5947d5d88ac29ea9419c6d134f61e4774b4614a8fb4b946478cb46c9514d4d23ca3175221b47925ca34488928d3b353d447d1709f528da4aaea9a9472b16795a6b0388a527aa461dc3d27c43d0a91255013d5967f23a87a0240e9aa3ad2a0a6a2893aac8f72b45d0147c3d90a5193241a1a55a9e4fa1e4bccc286994f92e86ab2328c25191e3e8da4ac9c4f6c28ed462209788a8a86cad1d4a48f27e0e24c951647d4a4793c49d08388a5228a8a8528c8f41d1d23b011b636c504fd8e5691a3e55a363091e0348f29e9659158551504ab9593f114a9464ad513c47d082419dd232549f1b541107494c861648cb40ca343c4e5415254aa2a6aa6a3e5192e86aaa4a8d23c9932b0ce368fa428caa2aaa83c6d22fd (by decide +kernel)) (br 87 (chk 8 3 2 2 5 23 0x02267739c38bec9a93291a26950e24aa3c7896114d570eb1f1bd2343c833881d52a288b2770614aa64793249d23d294748393c6c28d3e87a26808631c5062949543cc92d501585271f51747c440e28327d6f2653713e3ba7ab5a368e946a694a4cc9d1795b7c1d5323c8b24f8754a9ea8d9162d9f635a263c8da87a642caae7d92b88a3e9ea52a0a5478a7c8312b38a252319c4ca966a80a2ecb1012254a86a223ea8a25c994cd371bc8f46cfb48d294a89f2248f405395ac1c5854795a468f8ee8e94a8ba024787520d094a49d24c8f47d1d406361c50148c512749f45cf14a60e3e820d2a5a89d479464b8ba289274d44d0d09520ccb95cf445c8f65c3c9f47622c50ee8da264792b4d5391651f1e50f889414351347c8784923d073aa4655a8a8b9c5294a88fa3d455249f4c8a2fd (by decide +kernel)) (chk 9 4 4 3 6 21 0x04043ba0e7da246f4444dcee8392aa1b2c89a6e86a1296a021c9ea9ca3a8392a8f31473a226f90620d962564e8398a47d1b44cfb4dc29a727f19c8b20cf541d1e9913208e3b8fe9b91e816fa2e8f8f140439838948ea8ea050162a12459014b48f47c8341c20e568ba6e89a0e8f8ce3e9a51d04d2154f174fb19d07418da47a66229709945c8294a02505354dc674fd33628ea53ca8a6a428f21d44d12c85222991cc889fdbf2b3d5234a5060e6c520c3ea5aa3a862ea1a28ae288a030b45d398391647a7c939072b1651340d33348c24e8b2359464fb1441cd49698b0b88a52b58f68b8fe51b146124419d2e3f8d64face8322c4b94693a071f27295c4dfa448a322c83444e745cfb1faa2a5a7d9438592788a023ed0b4aae28ea2e2553d4451d4258a97838c51be3611685aaa8d92e8ec1d414d47f4a425a7785a4e405073f47759c8146d2949e5683444936f8489dc8b50c8945c930ea0cf294b5028890322e2e8ea029f264c56592945cdf2746126e889378b8ce44932839ac4463e40a5240e6e44ac2839be80a2d2d2868b88e41a7294a1e6fa0296b2ca1a3e9aa267e926a7aaa62c6c8fa2e8d91b93a0efb47a94712560e2771b52e28c6b4f813e7795a65fa8d8fd2452728ce7314518ee6493a3aa262f9fa9702aa04693b88e808b248a7d2a22c8fc9c42e4e8524e22d3327e5689bf52314cfb46cf54047b4185a94a4aa964f86e99c9d1b22dbe2545190a4452a789222f8ce9f404b52948346d9645ca323ec9474a525d371c54f2d4c54b4ca4dcc51ad4f27c592052d3b92d22e033323e8ba4e80bec4f47753c75998c59ba52b0a031323a8fac26fa4f0319293a3ea798a1de3a8ba0248c6c25ce23f9be8ba524f90a81bd51eab (by decide +kernel))))) (br 81 (br 82 (br 85 (chk 7 2 2 2 6 17 0x002246b2148b17c6734cc559e6e7d9fa8187f89a3e8da167a91144d1d47d1b809128f32c314fd214cb42cea6488f1d51b205134d47f42c45448cb23cc52c91f55493a7a89ce54548ccb22d1b809dc23e72659129188932e3a6f89f9a69b90a7daae6b2449722c672047b50e2255e3ed7 (by decide +kernel)) (chk 9 4 3 3 6 20 0x0274fa3b91d19d364a9e48f4e48510198898cad0123ca19ae339fa649a72d0ee3d90aae8955d46b4e55d4d91f33888af2dc7725d552148f3ee3e32d1f1fc8b1ac8f0f4978e88f2de36610d73245b51d1b0659b8b72d3ed5d34d1f03c8cc6b3166e69a367d91e2d986224752d0f22da8e9599cdf27d4b7882c9ae8faaa8dc445b3ed4950561516028912a8d88f4b50728e57a069cc7d1b7ea443251f49d1d46cf24e51b44c8e8cb23cce7d90b31309431f5612249b4091b1156342cfb788890ce8583b8389e2e92e8f24ea5a3efb4884fe56df40c44ccc6b47d6334c9aa0ea1997133edaf5f06592375aa90947d1346cc52466280a4e0f14ac89a39ea98a4e48c6cdf9a92783949555511646132c8909b23c65404596fa0e8daaeb1dd47d3163a1044aae2699847920e41ebec89265a57d5f9aa86b6a4e989ea95a0f1b25d37050d37313092283c748da0e81b0aa5ae31f1679a93701263139c842cee4d92f2b236b38c19054925d3f4ce5aaec1d3908278aba9ca468399240c4c4baa295b5c1e47f35e5ab4aba3e902525739aa731f7e9d46591226c4f14d1f3ba16a191f1dc5f1f4fe37d0b49cfb1fc32adc309be1da36279023e8f232a6e0222c7716c631163f8f23e89e83acea18c695a6cce184896280ecba2d8f63f886229dd2e1243d1e56b54d3732cdf1f72b12a65a57132962b89e3e9023b85d3c87a1dd9695c744093641e6662a07230c68193a3f50332cf31f0c53ba5dae48a6446dfa9e8ce93aba23e93c1d331eb1346d0b0726996e85ada899aea2a6a9e94735dfa93abb313088da268592e9b3148523de24f92b47c994dcfb1bea5b2d33215134746727a51ec23f8ca7ea3c85a0e89a664a9f691a6d1b2dc7eb5d0329 (by decide +kernel))) (br 90 (chk 9 3 4 3 5 22 0x00af27c89a6e9ca4e7d93f072364254d15c754b47933cc6458ce4f9be8197c1652d555394d55f22c75998fe13f1185a0612d3ae1511424f54d5318d8df4dc7916489444449be2b8a12ac9c9326e3ab142c8be228ce328aa3a9027f42c8b318b2a5a12a693e9f8ce99a16458f23fade56698a1544f14c5010fea895e7aa622a92a499274dda64f9e339132698c25598a9aa63112570b7d85b98aa0a3e99a84792548da7e738b64fdf6a2926a39a63ed2b85d9e0e4cd4b28a49a527da3ea0a8e2d92b4766b1b16e9492a3a8fe34d3755c9555ce503899dcb0822561b6c6c15542a8917393c4ea0ba40aa699c9c8b44d1b4b6028493998ae637d0b165394c53e2063a3ec4e501aba6ed340c9f42dea1e44b2546f22d3727c27e5a9ba4e94c2c85bee0e8f1be859f63147942d034e531585119b88d9e28f4250d4757358c934c48b13cc54acaf48cce205290a4992c3311f47911259d57475131e5033fcd49593291a6f0b20642932c53b93f4a4673160e4e5314252acb0c63e8f64b8891fc8f1e47d338b739d2344d0746c8f25d271fe02284611e485404990ce208863f8ca47a0224a162a9dc7d0fe8b3a92a9b (by decide +kernel)) (br 98 (chk 9 3 2 2 5 22 0x026c6b5ba147925d0329c25d4e3896e1aeb7428fe338b746d1352c7114c411fcfa3aa641323ca032b3f9e2509363250a47a74045145363da0e8fccc7f46c6b3c56e3a99685a8e81a24435562dd267d885a46b72ac394a50334d313ed1b1d50a325364ba468d8ce399e23c87ab725d0316d0b32cfb064955095662291a8a9f88a8daad3524ca0a6a754484bcacb71f5575555d3f50b40cab156d748ccb2ea6baaa5592eaba6ea59a7011d532771265592e5386f25cba174616b88d9f6a2a1a634dd514fc848b244a4e3da8a81a36ab48d9234c7f1f45d4c95134d1b424284611eabd353a91b49d0d41cd32bc9d1e4554d47580a5435cfb51d5d55c5f41d033883f4ea4fd271d4fd558fa714aa3a1c47d49c5b19d1d25c47c731fc531ad013b8ce2faad3207f1ac5f48d6e5134c6725c5b3ec35a4e9aace7da7e4eaac751aecb1970322291bc512225294046747d1e9f (by decide +kernel)) (chk 9 4 3 3 5 26 0x0025c939fa96a3e85a3d1b1f68988298912af1faa726c10d2788a466f902658d66ba361bc590f4911749393349e22a287a49e36659274dc8181a726348d4e952dc479ce3386ba8e53abe819f69fce41de571b25c6b9be9b9968192e94a862a9c5611326b92a489374acd7318aa6f86b19c9c88f47e8eac8d69b8e66339d5e4b9d66a448fa8381dd07489d43aae695ac22590146d2983876950ee298aa8f224869d4559aa0691a669ba868ea7a44aca42a8a52ccf8d9beab109325431ec811e537435395852aa79391b0ee112a38f45524673134f5231f6b1a6e99aa691a3a33c1c83a368f11d3a89991e7789a46225ae8daac9325da625495a8247a7e98a4673a3e25455144591ec6723ece899d41de3e89916658be4a56f19d3f6baac9706f264811e4c6428ce64a46a724dfa23cdf1cc8b244f5224858591b44d0b52c4b0e4455848f9269190233a528594e4ad1352e366fbd4973f42b85e35895a4689b25293ba160c62888a2da37454090912d4e4c90744d3312ca76ba15355b805720687338e89991a269c8ed12e3686a1694a153519d36a126e2656e2895681889254751bcab19d5d3d55f3c47f3f50308da256e5f51e261114aabd45194f546c5f7d84899e249265455938a0295444c919c51224991ec7aabe3d99218d428dade0e1122d89e7134c531123a9e24c97c673d445a26409ea8f923205134d43f47cf54494278a62b740dae1128488a98a0e898f23890a78a5288a6a7a98c6b90a228f23e8e280a050b4d83d5f6a59d51e194a107a809363290126cf6948fe7ea55230530c72740d01225234aa0481944358de3d9328da144049232bd54e9d (by decide +kernel))))) (br 137 (br 91 (chk 9 4 2 2 5 23 0x002367f42c714049b1b4af0891a642eae8b8c67aa5295a468314c22483a8a6634a530f4c92946d0b505454443ca0288a2d36b513748d313f48f41d353d55542d2b1e24d5296b8f15a5755463a9583e8ef3720d3513e7333458d723a8f11555545615053f226669aa62834a4f524694c2da64dc4591f174d44f57d293d4cb19c995784c63a9aa65552a2f5506361e240c752332d1b2bc4314d531fd514ac7d1314d66eae9364198c3e93729879331ad7513c7d46c7f45e02a53249cb0649a524a5310ed418da6a7ea2e71a1635831a1a94a46a09ae98a15352d5371433dc5d0b3f5a62b71b1c647a524c9125ee2f390d6949069ebc4fd57a844e55e1fc6d6991e206026484acfe49aae6b23c95ca61e19288a564f405318d8693c4fd505014f5114d894a6a98863514c944501264f54d4b5296fa8f19d230e29a902919fa88a0e23a6c45c4280abe87a4640a523f53d788e24cd3f55ca27a9ad169d22e478e24ea0e7a9c62788318c999ec7f0ed0f9589fa532b325018590f42c85a3e9e902318da42912834dd2b3d4931e4611c4c94592b11150d5f999e535104b506720c811c66687ca53697 (by decide +kernel)) (chk 9 4 2 3 6 25 0x01fd122cb148322c7392e4d8d69d2ea9ea6a62aa24084b9ec8f818c24ca547709762a1a3f826d3a50df4755047f4fe724c66a314a11deca13a45a5d3f1fe5691bf4cb0ee999224a87aa8495479928099f1b03e3a886838f2378cb2ac47d2b0563a932988c68541d1655bf483a22abc2cc522e671ed6f57d3551d1d41d3f52d0b4a417a65374591291b4dae275171379aa36429364e92662a2e6742c9526681a36338334a4472046f4d8ea2ea16ab85d1ad4b1f47511d3541dfa8ba2c9e9378e8eaaa936a7a8e83a529ca1e7d9ea8d8f12453a44b4d1e34c9ba5655a9ea5c0c9545c43d3951e628ba4695bf50113255a8640a6a479fa78a031b4a4fe5bd47574c555423da662a169925485a564a8eeab47d1710a6990647a2e9f8f23393a23cc953c774d51f459025ad4347e163149555936314675153154d0f57d4f2850b4d53f95bf4445535555f959a685a3b0708f13677274c599ca4fb4ba94127372554513d393d52933cab47d01478b68583fcc541314951649d1f4892846f50d351294d4ee3390a55a3ccf20cf18da2e1a685aba9aa3ce719e4793a4a9071b3c50345e2222d173150b4ac41c6c67c04f14453f2723099e45c760e42d45315014fc2548f5848954541565392750726e663ea068bc450f4bad43e91234de2648e24a979274f51c5451ea8e9562727b4fc7d515611754122542419225292a9893ad32cea5abe4e511b7cd636404ab25452d01244711e89e9bcd47d325968b84ce7278a3aabc6c6b4fd1145d234de0e20e94c6c8311eaca3a3e9e2aa9968dc458a139a3cc4ab48c4e67b1722f2b4d43d91e9709755cab4ad4a22906368e23a9dca3a1e419569592e3ba5499a569fa8e6791f0746dfaaf (by decide +kernel))) (br 74 (br 111 (chk 9 5 3 2 6 19 0x0041caccb08b5549b95a6622e0e47c454546d410864ad1b459364ad2e9bd7cafa0ea0a7223e5a85a022ea129c9fca10f2914cd3749c97a59d48591e31a866b86ba1f2b48e7a1d43d23c44a0c5c65691b5cfe9912b22d5b24c8f7e88f93a629bc5c4b50127c42a3d3d2647311e47938be4587149ce317c0de86219167ea3d378b91121b171fb4327b236b9ce1c6164d722461204735650b9591f1145c7533d2eab13386a6287a6e6591e8d9c648d1718455445034ac9f3f847aac9f15c5b1fc7b38e4e32c7738d2716749cc62e8b2409563ea86678c25092f2b8589f49d0342d331247b2568d8fe9aa66938da3e85a809dc9739d3626c5b4045f10d2b27d1783ad4a585951d331ac71284e795a7e919ea9ea6222f3d26549555674c48ba2231aaa2accb0ec6f10c9938c77b3cadfa0eee34f51748c9f20c4f9563494a3a9fa9ea128b9c61ac7560d4b3bcac21a88e0c9995a7a2da4680c1e4e49c6f2249341e36af (by decide +kernel)) (br 141 (chk 8 3 2 2 5 18 0x01dd5147d0b3f4d34c49149c9d26c1dcfe8f92238956e73d4832163ba9e8b9f60dc8b7a8aa6987b204a78ee7d9394c5ea994d56a428e245d0149d564ea3c122949ddf67aa1e499ce31a72a38771458bb2d5539c939592732c8f4a48b4c5393d63eaf1f6648e23b9225090655a3e8390f15ce636a1e408f6318be2b8fe7a8f29910648a94ab2751e3f48f244c526c628f63091e7f05b1cc8118d454d52b5347a9907995912328ee37a4e559ea9c93648a154e1dd0f3f4910ee4894255b2c29acb3ee568b9ea7ea4e3ba9c3f876389a70114e9320c55876ada1e48926939068f0e648a029ca4e7da461c4c549c1d5f67 (by decide +kernel)) (br 101 (chk 7 3 2 2 5 16 0x00458e68b98a4da1633c8b50d234ad175a8fb48c9b2de91a5a9c9fd291095451762a154f0f47cab099a694a53aad5f4e53d1fe46679165a91ea391e1b93e9133c9915c4f22c7f1c4b58f8c9294ab2d6222d4fd8bc0c5465694a62b7a8a38a5a8b887a8a91a94a09c691cd5373ec7f9c8888ff2d1a4591f462ab30f25717a58831d44b1fd631f50751cc2af (by decide +kernel)) (chk 9 3 4 3 4 21 0x04ac1ed7145ca5958558f64fd2d1729e5a97096a5c991374ca2e9f7d9ce4587b2649f4d91e12e47cb48b98ab5a6b2b42c9f5284ccb450cfe62885425174c5394fe7a48ab24dcad4e38c3ca0a9a8bc7c5bd2e4c9ce18a4d89b3da162fa5d5618ab79ce7b52862936aca5c62a14912654e2153e4e54b56d592450b274991e4b527d1f332deac93a3f8fa4999e8596a4f8c542d3238a6a4ce2eabc0c4c99e25d56214ab404e34dc791c491acace4f94d2153f4cc9f264a524535539091eca7274c94e54338c81aad2d2951f272023194e8f9c69993e3889ec048318aa9916adb8c9951d3f5550f0e2fb47abc73a564d9a66b9c627a712146114c5f4e22f8a688a75172452e34c8b25d1e0d740d3645a3e1e9fcd3136878409fc9187cad1f16dae419c66984534c794b8e67b42c47c5555d3f34e164095639a728ba3c9f5284ccacab428c63b9c6a7ab67326d3f1849123c5290a4ea4eac9c6ad922479fc50e662d95618a4ecacd753d6b3d90fac92247a5c1fd324bab2679564891e23c3f33c9927d3948cab8fa2f03538adacea39324fc7d0f29c4ca1eb39063aa2f2b57bf4325221ec911e45b39c8f3ed0149c999a693a52979e93e1ed014ac9954c1ecc6808fb8b9014448f214fd45cfbaca529753847a727dc9c434255551d1145d3f4ac9b5a8e249c995552909f388ee8b9fa41923234fc3193d0ed7351d4d5653f4dc1cd3d9bae6a29321dc9ce725ce241cac1427123d5920e4ebaaaa4247562a22fb22d5f07 (by decide +kernel))))) (br 158 (br 60 (chk 9 4 2 3 5 22 0x023ca738e3a4fa3e4ba566b93645dbe0d69b29e1e35d96b73d50322c32d6e6f9ea83a5a4da3eb8a128ba06939fa6d3251103d1652756e6a26d0a4793e4d4854245128471224319026ba8a9b23c9f5b95e7aa744a50995ab68b90247ad6659924a60e4263a11228a7713c8f3249d39c9c9884094e9d1548995c3c40a6c1c4c64e90220a6e2f91e9fa5264a1e4750f4d8fe4ca5d6e69822e87c251d48cf12ea847f32451274931a55ec506320c9f428fe948854b936698891849b1fc4f16d2d4a5234584d916a15450148ca8a864dccc9134c6294280ac29493f2783917202a5a2e9b9f6a38574d68649a5aab98b0f2af1f24596818850fe3d93a2c9124990a8340ca58f64c916a141ccb06722cc920c9327e62509124ea029b6f894c8d513244fa665956354d5f50d6732c94a9d27286570f1532848195b5d0320e429966ba071f19695aaea99a635a964e9928fa07177e94326ca71cc7741cfb225554dc20c9729d0751c9b959f641e872d47d1d15b339be83a6f3325703214d30471fe566b8b6839f68f8b72a22098c852056153996644cb81885544fb4dd614d9a699286b6a5aa7a8eab8fe7d9a640a3ea9a069bc5e22a5 (by decide +kernel)) (chk 9 4 2 3 6 23 0x01fa3f93edf29caf10734d5e48a4e7e887aaeb5996b726cfd3ed071be40a064da1e8ec245518c52e3a91a1e8b956d322d0aa11012bca740cd34dcfb41e2e84902136a5c3d1f2bd074cca72e3392ad037a8df2853723d2740d573ed1f2ae6a1150137e9a2a2c4cad5d55d3f40e221e23894240932b720e81a22a742a744793616c9f32d43475574dc4720d4b4c89326c551a46324eab132418d2a74292721f4d56d6b18c478e2718f642902fd40c1063d90a40a9cab1c656ab9c67dc453a27c8f8387eb5da622287a468bbf484adcfb41c8f21e8eaae32cf149d1ea11dc5354238aa249aba3993a559e22acf11eccb186228957b1432d2938d232231d35d351438895127c591557123b0114b695328ba6f115b9439a922508246469fa655f2ba9cc5dfb33459014e55f32cb6abeab9567d99691a249d099984675ba64914a5351074451f9c93a39bf55e8babe9faee91a2c9f5c4a12bc9d1ae65d51215892453595abb114a452ca12448b1ccaf24c9f95bf41fd6e539cf4312db8a6ac1aee8babe7ea3c31ac662a6afb55c4595e629ae7daae9ba6a399227eb2e1e2054355cab2450926f2d1ec732bc7f59cfd4a52343cfb27ea1a46a2aae50aa657a3b0716f1769894932849fd5b13c8f274d32564e932adce49b123285614052bada5aa2936a093f0721e95a824d93e8bbf4ab9393548c6724d4127cab45c2ace724d3f4dd4b959a64faae47a2f1106bc7dfa62b2e06a5 (by decide +kernel))) (br 91 (chk 9 4 2 2 4 22 0x0043d2725d36298ca629ae2ca9f2924f2d38cc951493aa6c6a6ab4ab2b6ab6a6c74cb19696c5ca6932b0a2e99993110cb38d3231ab228a9a23c99ab652a6c99b8d6f8e85b26d29536168e8be31ac288ad47f1accb4d488a953e4e88f26ccb5bc9f26e7f878b0a12df34cfd534c50cb0f1063ba5a8b6ba4e44593310b0bf6caa6afe0b56d194a550d7f49e62604a5265434c66a2cb29525532756d4b48956612a286b35ca890238943434dcc92bd271ae45ae24993196992a2d363a13f24d06388fa9911665912a510649a84c92749b8d8715bc9f4dcfd324cb37cb2a8b2905aa84c594d34a69032d2762e266498fe3ea0c8926c988c2a19534ca2eb0a6aa51c49d326232b0971fcb532c6b0f5324a48345cfd4b54a4742169a848be3594a7ecad4f50ce323c6d25c815093a12b4191e71ad48110c4717cfd1c46b1fc9d2244ba4ea532d3e649af1f (by decide +kernel)) (chk 9 4 2 3 5 20 0x00e749d354050b3d49d1651f87a528ea868ba4e3a93a81a6a8f20293a6283294c92447111e64922528c662abc26a25d6115c775287745d4315d6b2b215064986b50927406162868da3a3da6eb5478f12850b13d271dc9f404a39c6baa061fdce30a1625a4e8d9062490ab0a9b31284613bad4914d8e22eaa1ac24f9029b2850125296a030b225176bb7c8da0687a627d9e23090a38827ca594c3e6e9185794a319371b3c47140c913253727cee8b9aecb03da6c5d18c69204b9ac2a1a2e939024ea3c3ba2ea19a69388b45d1e1a5274da0ca78ee478be69a061dc5b50d2713c930e47f18d369f5a8b24b9226484fa6cfb0f4915746b2bcd35851f32c8fa4ea18fa3283a65936698d657ac29916517528e31128e91a9e3b99626d274f94343dae8d851c9b54dbe22cc569524a4cd5295151b35c5165288a5a3fc5e562847722d1b1ad1132c65a7e3efd (by decide +kernel)))))))))) (br 129 (br 95 (br 116 (chk 8 5 2 2 5 23 0x00a34353724c8923c811b47929e6a8895584a641666a85a5e8d886739fa4daac51176561452249a2e6b93e3e8ed544ea2be4dd04714d50d3f4afa4e998b6429369a8e22e90d3a8ae9182ae4415464d51920aa6a8d1723522478ab22471425174f936414da78902429352040fa42cdd75426e240a7d330ee55a0a739364b9032b45e22c524e62895a2ca325c4d90a9f49cc5888898c8fa3aa1a9cad41d5054691e40895c146507426d1b829b5172ac81097a8a3698a32478aa55aca409d5225a84c9ad1b23ccb1f54507ecd63e998ce918568d9224da8a3e99635927391151142c2ac99245cea4a6e8596a65a8a3e9364bcad16b1 (by decide +kernel)) (br 136 (chk 8 3 2 2 5 24 0x03ac551cccb24ea5a729124c89324188de868b2499129a8aa5c98aa30674251b4dd2b428d2258e664aac4bac46b9464bad4d30551c5571e48f4c4639a96a8a90a8584e91e9953557464794bcab9382153abaa9d5735c7123c5d47499574b92d5e29f16a359a63c88f29dd616a6ba8c9b274c5196a71465398a47d34c621a9ead5131f51b244a73149b34d3244d194ac335578ea564ecd435a175507373a56c54dd56146538aa4895649a968ca7b2b34d5723d9e8aa0498a5e2791e25a3249a4e99956958a343d2f4cd0b2aca711f27234426629ca1a53a65d6956b97231a1ab790a178b24e9925593e4b9463399e35a168793543666658632556b0ac9f5bcd72d4a342ccb9595b4cc992b65c96249aaaa5a66f12ae6e8b15644d165392e93a3717 (by decide +kernel)) (chk 9 4 2 2 5 25 0x02a3234c4534f54149544c9d649725966a5ac64a892273aa699a4e89c34f10aa649324da4e46c744cc544ea6a39d3986aae999222e4958aa4ea88ed49e124258a7882d4c6a691a558ce811dcc549e3a1c461145093251d26cc54352782862c253543c5f16c9d4144319d331094c6a28ab9c9abc4b1a96879364ba3ef507725cb598a66b7902a5a1e58a9ab189bc551f5353543c9f75a5678c2cd349d0d4ccbc368e684a9ab3a4e4596a9899262956538a7476562748b58cb5454931cd62415712050949d324d51729caac9d0b464c57888ea0aab91a559dc9d255350995aaa26491a8296f51b5cafc5c4ca9dea29e3f1b0ed588ab19d1b2c4912361613251c749127cc94551313191a37194246491a3d43c93e51cc5672249191a2667ab882a7247a1e204951de3295a1a89a5eb14244d4952b922468cea31e29f0ceab0c998a1a478ee48a1287a2a58a5f0b9ba3e464ed1da559e28693258d444c61b395349f1046922485514814bd417693278a7423d3ab546c790474e96a8ec264e0c998a7a3588a8d95687a1a44a7461282309928d4d413b4d585da7aa04f14749113a2d9ea519924da64b15388eac4ab3251527ca78bb2c55972275ce93a1e6692a8b94e30a822892b13e28d16879264b9ae47a74c54346bc7d3222c9f1e4591c55146ca718d0f42d1744d2747d2b2ad924cd274bd0f1b53d454954d531262a8a32f546c8aa72c912a9acac47a4eb7a3264c351f588add0495a4e62c656f545154ce0afd (by decide +kernel)))) (br 83 (br 140 (chk 9 4 3 2 6 21 0x00414fa42a1aa4a829aae4659d2224971f5313a4ce3a53d5d5051754947c590c6218a63da9278a5cc51ade6a50b91892e42898bcca4a6b4b3d4fd47c5b414f224a1a4e455215d23151d66a349f8f14751b16c5559ccd3f4e9468e63d82ca34794b936b120a589269ab040c64b8cde68d99a2c4a4d4475b350d65a3e154b1a36a3a8aa54154b46c8d2c8622ab149b1f5d219a9587a268ab055182c99a28a0a869d28d26c5528d0a60a444d8d62499698a1a6299a51833bccc11f4a5334cb4891f45ccd3f44946b2439bccc5444572e4fd2ad224988a479412b7352ad3a3ccb9274fd2d6adc4423c5f9aa8a8aa3f4b3d4f2a4a446945d355fd75584c51124890a939d6aec453f3f5234ae0a1e27a88a2a98b4d41462af23e9054ac8575c44235e2fd6689b8a63991e65a9431046964310f48f1f49b628f29118a8688a85175d22158264a7c445d65349345c5d4889fc5d632ad0a8fa12444b9a7e7eab7171ecd70f4514ead605f1fc7b52d3479a229fc748f18a5cafe4ea3688983350216e2eba69ae789fa1e337889118ecf4f23e9920cb4515446bf49b1cd1b24c7ea7b111f4c14546598267cd5620fab12e5472154d27511325154d54612ea5515350972154a8d962a2a82608a53066af327c8d9365590a9174a048dace3f9d66598251855a0aeb0eb544a640ace848729ea3651a0ac548aea1398b90a40b2c731d68f2347f5ac7d4f84fd9660a8e4b8feb38f7173f5275ad2b33c85878911a4854ad452360f8f62eaea9c92ea4a9425c8f31622445029d0d2b3d042cb11baa9282b04608861f91e8d8a63d92eb179859d828d9974d415494351f314ab2749118a40a623da56b3bcca349d9295 (by decide +kernel)) (br 126 (chk 9 3 3 4 6 28 0x14914925d0f4aa7e3c9e26693e55963354e4adc8d51292509e26696291c6c8dcbd6713f584b91ed7f25c991151b2c5519a90ae911a9a939245626584aa65153cc6351d274fcb14be1e5594f05b4ab5c9124cab48cb18dcc41329eb1f337994f4fe369c9964ea8e55a4e97c4435c6b1e4c12c62ac9246978b17499e55a230d11746c7f23c7b49ccb25c852655936a8222ea14fc1454448a64cb48d1b554a8943392750d2069a62c74d6d4f1824eb2ccd4bca31971b9a8f346c59588c11dd2f4cccd9463f92ef31f5272c60a2b258947394350564c7c1a4a13ea7a4985ad67878ee489468fcc497275326690227569584ab25cd6a39226ba4ebba72b4ac298ab691a9e2e9824b956671fc4ba46a3132528b234ac2a8a3ecd9a8339222ca3f35588a1336826486743c545e6a6aba29a7da59e4c12ce3e89779a72a8a54c907d0ac3b0cde646992a30d6518ba52cbc254c527ca5a6a6a64b34b124c3693e6698a39c9f4aaa29909d2955d614b9304d64a862d8d9a58992a5aae22156a58c6239464a87673a84cd59c6b8fab783ebcc674fc7f574c9b392666973112c29a9830f27c9ac7d23829394c551335352c61b2b (by decide +kernel)) (br 98 (chk 8 3 3 2 4 16 0x011b4dc3c8ee8d9fc972349164a3a4fa7e42cc42066a8ea5ea793633c34a512e4e86d4893e6491f3ad611949b325234351ba8c1453e5e99a7a2646d4146b9924b93a7b4d656988d730e0f8feb4cae375145d534151d51d4f4556346c2aa6695ade9512a8da8de71109f95a2e9382449d9a92652cad516692e51bc50901dc9fa8a6a84a2e8fa3691828611a485294991bc49d31254fe42a7c978de2972f4cc95535274266e98a4497888b3cdd6925d2740a8ae9 (by decide +kernel)) (br 77 (chk 8 3 3 2 5 20 0x039ca69ce4e9024fc44f5304ed4265693cbc630852449d4d69a49d354c8f535d2720582264e735cc9889e4488f54c992529ae40ac44c982939153f92e2648588a5465a663193e9f93a489518da4e4b82dce49925497455414251d46d8288c1424e511f50f88a3a9aa2a8d887a2a1ea97a826d1de0ac146c889ea30a8e78ace8da94c92228d8de9d23a8a8fa52ac4ce22b474bd272753730697a3a8299c4a9f48143d2ef30d68da12768de2b8b62fa0a544fa5c90a182b6a4eaaa2ac915ced21489244612352a4246ba13373d51540a8c6089d2547f1344516c8d1f467519624284e993114555b5850948d0f2c5ce4cc348dae6ada129991b9386d918854e4f346c9935cc12c47d2466210a88d55471f54d254b10f665ce4d72661ae9 (by decide +kernel)) (br 147 (chk 8 3 2 2 4 28 0x0a6902f1174a325cc12c4c947d390c19c992b984e5674f57f536a2eb27c6387ab6a08a6932aed9d3f56d4195a3a2675146d5b4ae3f0529a2aab1a6a4094acb215834cde65189fc154d2b63b9923f9225593251ce56f47479536ce256a3554cd63295474d6571130a95d243cd59aaa6a8d94a99cc52f0da4790a3f91a2e902589568ea62a4891a1e40a568e90a4f8eecb27482acea69471108f2260a4aa22a4b04ab75a5f0d13136a3aaa949a6a5eb9c2432d1f46cee369128ba7a19a9514d47d9a994c573295174f4c14f93779a72265731d6915ac7b10d9ba7a21a9e9b6b6b5ce4f32f31b2a2a0c7e0ae9 (by decide +kernel)) (chk 9 3 2 3 5 23 0x003a5492367b1748532cc9224991f46561559334b128c472565711165554cd42932a2962ba946a6a229ca3f1d0caa2a9a4ec34132911d3391ecd74fd0f919e68da3a3ce3e4a9470514932ca3535398e8ab414b1254cd8dbd44bddaa391e4f9aeac92a75a3e2949574a924dc1f4f327cd7428409ad853345d529624acae2258cc92c4a33cd4d265314e51f8e9393a51f4c4b12554d868c92c447a725c9466499658c74cd274957a84a8fa3b8e9488ca4493a51c8cc93cd1b3d51d077588f24a992294f346d2255c7e0a7f25619d1d7aa2a86a3e48867956508c66692a9129517535053d4415394ad1f4bd62a69fc82a759623a8f8b286cad154fc489328a9ae7aa3acb4e5464bc2971732de33704f997738ba3a519cea6aaaa994a6b8c697a6f310fe6593275865a73554c53a6b877254555199b2b888536a2b199c82a3e9b95697a5c9528c9914747d2e1d9228ba6e35a1e6598c7aaa275a3e829e2979fc95a6217335d2d3919c7b104892632b4cd6f41622519029d798952454d264f32749fab6a5a9a529323693af54e5634bd473344e99a51a960ec8299cd728cc67399b3fcac66946488ff1f8d8a31e57558ca6aaaad95556e0aa09fcf14c419d223fc44f318c26ea56b97275ad22eac24492a2a956a392f3f113638896250c5d391225192e3d8ee758c2a0a62589029cc7c5199a4092a98c6dd222eb09db313d5395550d3a51b20a97a8e98ab6b1a1aaea96accac978e63391e35c758335 (by decide +kernel))))))) (br 107 (br 88 (chk 8 3 3 2 6 21 0x11939c3b0cc7b1c4a123659c6b738f637a2e99a3c473e91e98a3a88a2e51a56388f6509323fa4c5b0cf468fe498e23c91e50a3e60a5c5d5398e9cea29358a8748ae3fa8eab9d4f31e4c18c93d3d51d55d335753145519918ad9822493237a8f4915d455bd312d4b7cd63616d05146e724d6f25c7b23d1d4561a9b21a98a22ae92b24c977aa3f0b0ea82a3e86a6a49b4c8c9ea25c7a9968da3c6b11c38ac29aa1a8c9d29b3a9a626ea326c7b11c7f2d4d325de62862e3a51149a043fa0a8592660a366589ac4473c344450f95a3a91c151542d366d25698a723fa22678e94450f4ad0d49874a2a7acd55147a1642c7f65a367992b46d31565393cc79c449716d7a9cf154347b4d9a695 (by decide +kernel)) (br 82 (br 136 (chk 8 2 3 3 5 18 0x0046459265635d4fd5550f45d5d1fa34cb24898a4caaa34d6b26eba87cc5554150f5bd47879bec38b25ccf516628e94f53e18a4333c7f4b92624c9f17d472b2564f5167495d4da1f3327a4faaa89a66628e92328b4c4935ecd32ccdc8daae4f858cde7392e829dc4926c994dea26988f5bc934cd2b26e45e26499ce2ea243fa34772649734c348c64c91282a6d1687cd53d51d163b93e4caa65a92ea79464d86f37cf325c9f53d47534a39588b26e665353d1fd35464d345e6e87a0462e569baaeaaa628da670b13f1e4930972448b5bc76879263fcf6562da1623d0b26c7f4e636315635b54146d395750f3f62e95 (by decide +kernel)) (chk 9 3 3 4 7 24 0x012b1b37c7f24d2319d3d504d33cc515c4a6cd51722ea3ab6518c944cd34f49d8f8815357f45a1e48cf52b23d0b0954591e7ac6cd3274f114b9ea56a325c5bc811da2e8d93a69ae63fc7c95917505bf139a8f224c6b4aca126c9533cf542c26ccb19c5f14ca1b7a5635a3e7491f4d0ce4ba1eab8a365a8e3fa9e8fcd49f98bf44c5e6262ba9e6510f5a09840ce51325e63d8ca2ba8249a454619ca324c9b1f4f2898228eabaa8d3f4c49b7893d08d18d4665a7b4d42d13408a6bcca594b458928f91a4f99640a8d0b44e6a154b51246723531122918ea5a8aa3e844a8a51a09649726c5951b25c6726de2518b21a4551645727c935a47548af2a0cd4288912147b48e2e3e92e4d8f28174c644c5354e519155e6285194c498d2c78ae31b42cf24992b4cd311362ecfc45a967a9e24ca6a262774dce44d5ea9599ea3c6ccb31546204e78984dcfc794c5356fc740c4fd11647ab6359264e9be8e946738de7e8ea59113739ea8ea324da3e6134e8227d454dd4b5051737c8f4fd390c67e98a4aa2e46a9a69c6d0f1faa09264698a87cad231269ba2e2ea8242a4695c6522214ad8ee4699e7aaa2197355d52b5154b4dc7d2663e8e9128b27e9ca3a9f48c37a6e1591e4ca3aa8a46931e4c523e45a5c87a3a91a6d4305 (by decide +kernel))) (chk 9 4 3 3 5 25 0x0015182a62752050d1ea828d69b8e7a39d28698c44a3682a3a52d334551b5253179a46299d284a1a8d1ea64a9a4cacea3a5682abe13240ab33541547324511f63e2b3354c62686bf444d752b1cc551ec7748d0d4d51b55e0a4b8f2a3a3a8891a1d2ae8d67eaea7518d028f9e623515444fb1911a7a8ae23d4753d09464513a56f46d4b48d023d5328686b82a6c8aa163a5fa9c8fd27a2aa3e498fe8aa324491e959424bcd47d42c3c9e68aa32753153e1ec8c9fa998639aa052324c4d5158e98a84a1a749d54639cf33c541424794e91d2148f45d1b4547948c9aa7e95a8291a36a334c7f22a9fa362da6e465a623a222346b23d111fc851a47525dd286a2c468fa26f19474974551f79a7e0ab910279a5689a7278889cd4d31e4c542e3a1028ba7a9c9371d8ca1a8490b435d24ad375351b4c411d324f8de4da1e4bcd479102898f28bc649591647aae9ba670b34e22b5 (by decide +kernel)))) (br 101 (br 79 (chk 9 3 3 3 6 23 0x0018d114552b26e91a568ea8f1909b99cea4aa2286a5e289330b47c3a6168d3f444a32a391a8ea568f93327051465be16f4fd31a3a146b055a38d6ab86660a8cee14655424a1305054ac6d2444311e4e278154ee19351448e284a723a9224da82513f8f54ad114647f3150d3f54b17d3a08d2448f748da888868a936829eac133421502988e2c51e21da3a9ad0538a924299aa7a8e9d11a8aa3a93a7a828d6a13396f23c9d8f88ca3a2f93a62d1caba966b49ca5c7e2eab1f440a620c63aba49ea22f3283051e681339d64a97c8d26c531251942c853d491275411d23ce224a937375250f9594265d0b3d5051ea9ca7a82cde464f4434c4c522c9b1f4a14154b51d118e90b445379794b4dd231ac6f424c58f93719c2b8ce1de46a0a226166e47a56878fa97d34b7a7a33ab68f8f25090b0526e4e1719eba44e4c95352293a82a3c65090911548b43d3923e6a7ea4e3ec4440c742328b215d24ea1e84a3b3105731a4646aaf1f3d62ea5 (by decide +kernel)) (br 71 (chk 9 4 2 3 6 30 0x00679bc4743c679b50b1ea679d2811ea8696a88a267e9393f55b5354b4f4f5264a6d24793ce62848a7c646f4c49b56d0b23aa0a6aadabe85a331b4250526313ab9dc8e9ea4a9da7e9d286a1e53d7343c6d2ac910ab57d62488863498a529121749d2859b1a447458da6752c799a88ea1a71294df4550b5348abd49d4d4868a319988a31e55b2c56343d034729655a9a798fa75cbc459e63fa629ea3b1f0eb3d4c5284ab4e62a889713b54d414991223ad64a14d4a53ad092ae5e799470ea829e6608d61b8ce2aa8e75414f34f4e91c511458ba469024aac4853154d182314b14092a85aac22c7758902b54243ce922b8c275ab6889473ad5b45a163acf3505114a8a35350284a96321d64e95719454ed1194d516519d6aca0a5718d098fcdc4f51d12a50a3b5b3cccf42d1f2748ea3242d1f2753d58d6158a1247af90543476a44b51e4993cc6b3c5111470919d0b9b909445314f4da1fccd4d54913c44632f13049542ced42440c750d47d564349ba6288a32a6a8e9542c98a7a6d3061f271e63aa3a849ea8c91947d594553115f53ceaa3afeb9a6f3549d05232829fa93a623ca2a46c3c81474671fa8ea0aa1588a6942b3a62bd98a8293b0f46d414251f3f5271dd4a1b5374f51d33c6b3f41b51da3942828d6673144f47d0949d5717 (by decide +kernel)) (chk 8 4 3 2 5 19 0x0022c7926d13425111f44091a4896a3d515444b53ea6a759fcc57ea1652a228ea3691a269e98a3e9128288b4251b17c893f8c6571311647d20519589d2454cd3d50d2368ea053929519558f20da710fa50a2a528c63fa2c8911376a6c799b98a67052a847d195194591262c5c4ad373a8a2888ce2c9928e94a86a324ad1d0eaafa1688a0a8ca361fe3ab1434c52d5363f4c54fd352450b16a64c653d2ce85cac988ff1d43485c25463f4a519c591c5315be2e7713a4c9225091255d1749c6b40a622627f224b5265111cd0945d0d3b92a8f8b38f351c2b988f58e8deafa369589d3e87d33a1a8fac47ea3226a8cbd4d698a3e40895a628d3ea948b8aea145824f2b3d51940a262f99d46cf (by decide +kernel)))) (br 77 (br 79 (chk 7 2 3 3 5 18 0x005750f205e6769ea5093284a2a45509444a597cdd0d1f4fd037d3d18ccea51c4a11ae9a4091e1be8aa3a6723d4b3a93716a95a4f3d799327914a6f992267356090a1bf3749d4221532629221ac6090a84a969f9fa6fa84c51fcda868fb051315a922408eaa8a4e86a128ca223e9fa52a549793f48c91a5ebda1667aba72091264a133aaca52d45749d2322e56e9 (by decide +kernel)) (br 75 (chk 8 3 2 1 6 23 0x000cea51c4914c4413f53928d2f445724a96a1a61e6292f5099219ca15298c48a263f93a528d26091e33aac7a992609faa7a6e789168493a8aa1e50a044a8ae38922649f4408ce3692a3d9134dd2b24ac447889bb66638a1a4ce3a93825672c13f51156c8b95a5e3f8fb0522a8c96a508f2588812c47912c9546457518a14bc7928cb15647d7e9d456e2618d05184a12c47b22d5b1b4c515e56448a14890216250c4c855346d2d55b22d49425271e47d464813aba49384e8fa26667529826491a58ab7111d51d204a195a5e87a2af3 (by decide +kernel)) (br 115 (chk 9 4 3 2 5 21 0x004fd3749d0f3a94a588a537a226488aa687e4ca0a2d8b13b85b3183a9dca127537434e95a9564ab7c488fa149289d5623f48516d4a21592226b14c5514d4b920a49a6a4c9d51d424da475354448eaad1542499294b132502444fd414b142481245592d52a7f0fe3e8de828d60ea24a0adf46d6f5652315d11265625a90a8694d264b5435355bdd248821a7d98a6a8ea36752848da6a9147a2c151169e46518475529923e8e21e4994e4e914b5d1c4415115ca1276c35413250a474853f5054452213574a5e98c351b1e53d505093f5110864fd5f55d1335a9eab264da4ac56e23375bd4f1fb2351d161327e97148d6f46d13489d4a115688af289abe93a464ca0a1fb2f86a361fc995b55948d3d4c5d23e9426d0829d31943511264fdad91943511416564ac8f8da468b5899c264ce47adea4955045c54ea4cd2d095446798a7aa6abe306a69164aa0b3744e329194757c6728f4f48e3a12a408ae7523c91324678da4ea3 (by decide +kernel)) (chk 9 4 3 2 5 20 0x002acb51f4951025c9da9aa1a849fc8d18c4e5312662697ae637abe79c74c5214951bca5324ad8df395355f4f4f31623a87923a1a5c8c62fa8221cacb52224ca0a79a3b2f24ece44cf554531534994d4f34ac2c5e719314358fe52a67114250d2d66e7729e7ea228aa728787912f4e66274aceb118d3f424f536973465314e53f46cee266629929aa624cc55593cd2b1629fa8e9ca2631c654d0d652963114266e4bd67475474461a4550d3f50b46d1d5599c434e94655637967699be51d1947636306af9bc4f34d11458d32d457434ab414da3a5194087751d4651e1e1b44151d9c9ea9794b54d1b4bcab41493ab9dd5f4d48a88ea67654e52f224b57aa1a1dd334c46d435d288947472a29c8cf0f89887a73151358aa5eed534f127278c6489a5ea6c350921e9cc441623a94a519dc574148b8cbce6e3b5051b53d264753ce4e8f (by decide +kernel))))) (br 71 (br 137 (chk 8 3 2 3 5 18 0x00a7a1a97cd5151fb313c45296a4ea6e98aaeae9fb1923e8aa6253d3126a7e98a529571125f0d26a9ba8288c644ccf4ed4568e910ab1ec6b24e5eaca6e8fa8e86a6245ccd512854159d4f3d51f4bc6d25e4ab0a8ba3eab7e93714a45cab0d6a3a94c14591a59222952d55b8c8a54447746d15435052552f6988da974754d5547d4f5ed5b37ca7a0a99a5e55b9c5edd3179ace49ca5e8da6a28eab295ce69abe628da2349a8ed465828899a4caac65232b5314768aa78a0a45a84afac4e21fc8d414cf28c6b4fcc52c5196fa2e5451f4cd4145cc14d4b546469875608fa34d35529325ace5eb1d1395898a368c65a9424ea62a9858c75194353160845d1dfa33a5f0f (by decide +kernel)) (br 155 (chk 9 4 2 3 5 25 0x0615154ccd34bc371fd5947cf51a697bcd0f16161d3f8cab260d3d635055f5671b5335855988a9a50a1227cb99ca2b171e2408aa9119ca11c5315c51924c7920517232f358a9a3198a1e66724c5147c6334d093a48145d4a4e91545d113ccda2f6671e68ba951518c994fd6c43cea4f8529623a8e24093f17584a1264d356474c7d0d454e74c4d6a38529325a9623aa2aba8fea3c5cd347d095444453d536e2af9be6092a82c66b699a2c938519633958cc54d50f869e297a622633557d05505398a94d849e60953aa96469e640a8cb53346909119d5b3c6723090219c972547f7999a87a949aaa29ea82b28fe1ad5b2c656ea61f8e22e8968ba2cb55051f2349719e7249a1e22c812746714c7579ac632eb1d2aba7aa0a9aaaa624fa727a9e612f593cc7f8289f22c913cd398b9394cc9f4bcc534e2a454d3546221e71f0a3d8d02529462890a468ee62aea82a2222e55799a651d3f738c8f33064e66c912653d1b55d545394ccd33052f49cce0eeaca8d2f47d632127f34c408ee2a9a66293eac9da57e668299c76c9cd6ab1da58846bd4b14d4ed0977a9da9ac7d495450d979e293886a6acb9612ae3299afe51d1d3f49d55748b92d50f1e4b113eaaa4e588daba96a45ba533456230b (by decide +kernel)) (chk 9 4 3 2 5 24 0x0034c4f57d735aca314a51c2c9f4d48b1ea489e6b1a6a85a360cc7322c91314633cd428da835f18cc542c814d5734251d1bd2f1ed4a519d63cd394d4b54c8474f8474e2858aa199d4591e69ca8ea593c631ac8e9e67f28d1b27d561d5051f49127da67709cac6e9274d31dd1dad8f354d6756ce9264b15ad6357d394d6365193e535415551d8596311d5613a6091d58a626f264ab75c9c4c876ad4952947d3f54b5550534c792746d3a9220fa9147616244b13041a4b52c4ea488c12447759558e90a3bf50b474eb5934c7d2e4a1294634153d458cbcbc792c48b2752746539758b92947d5054d4bce922515414f5086ab28cb522de69708d5592aada96294971d495284c12c5595255f58c56e32628da4c8f24697250a7aa4a83354cdd258ce92c658c6541274f57989e8f24ba66e9274f57e8732d46d47499a96a09328aa3a35a2c46a9a8aa3ac12767317 (by decide +kernel)))) (br 137 (chk 9 3 3 2 7 25 0x0e928c7b18cc509d264893a5565892a9a9469ca1e7f3044592a408ea5ca5e44a3a5198adf33c2645b3a4c12555f4baae459358d9a68899e11a508c6a5a8eaf9fa8ba2c7534cc522250a2e42a32698fe3398a979269733d4a0c115c7f95a5ccf22d4633d173f4a31fa889023f94633a5cc1325565f11a415fa3a8c62653d1e4c916d154652f22e64a567aa3249a5e99b7d1d33c86a228ba0a414951d4cf475428f92f47d3146517749329722a8ca629c92e868aa49b0562448914acf507c5d2647f06395a2e97926a11d4851853d0c511555314751724c8d3da3e3f4f24d5323fa5c1fdbeab92e50a66a399257d47325317ea224c9e28b5291108ed652e49a328ba23352556a24c6716d4725d311317486388a0a9c8339c4df9592b45cd41ec3b1e53f3252e2a916fd47c458ce7f28e49a32a9aeeb3a823f9323ec6d460d63f9d282a3251b9cfd11a4090a60a3e9722c0b36f738319d48d5ad5f4445922d194baae428fe8ba243591a67a844ba7e97a3695325561da78a2e888fa48a5cb546da677 (by decide +kernel)) (br 59 (br 149 (chk 9 3 3 3 6 29 0x060a3a7589e1e488dfd2f48d8a50a3a4ca451b4c4450ec534fd4a408fe588da5a92ae742c37d1a8286f9fa3c9e646e3aa11be678aa9ba463d932239e67ea1637a543e9d23d8e31924d62285314741bde6cf424c94dc98b7c22992339befd4446fc2c4aa654a5aa2d2718a7ea6a368b90fe219262fa163aba46126edf3cca88b25c902749ec20872308ba82a1484a3a82a22991fa859d26fa7249a848b529093a4eb3d4f122d19255115a8674748ea850d3f5111fc933050b264ac9d562971091ac848ea86a72a2a8246a9b2f0c65fd6f60ca149d4a2588e6724e62c15d27e83a4ea82a3a88ae4732558225c9b9d6508aa8ea94fd3d4857987f12cb5334a56f8533d4f14e4c14d4793acdf4ca7c7e9094746b2851f434c5154e74d56f9786498a97154591accf5bcf632511204fd2653527ca14bcb15bd820fe553045ca5c4f2c4a557c9559d4722de61165099e7e9ea514d50547c958d92f1fcfd12e99916e910a97a0a938eb0d4644690b312224dd634c8e2a7a6a265115ad631d5774351d4fa668492e82b1497a3a8da6a60a0a93a72b1a66314f34f99ea159cceab14d1d50932527524f147499a38668ea499024cb0686a1337358ce7ea162224292a4ccfc2708c71204730cc74c2444b04675586b546460beeb32499414a12c55f3f40ee3e7ea8e3eb042b27f47ea250a8282ad693b16bfaee8cabf0926ebb99d3f10d4751113d3f1c58a3fa4d0b4b86b2954d0ed333d5be4dc6f2650bb386f2550d2643f9eaa694238a1b3745a36a3 (by decide +kernel)) (chk 8 5 2 3 5 19 0x0057d5b52d0b2d4ab1d62c458ad69ca5ef5264796093545dfa1e509284b12c69aa728690a545397ea0a75748ab2446d14c11ab7171cc4318c7d294793ac8b79a5c5cdd2358b53d532759095bd273f497205d2a54d5174e45529ab6698b90d67931443264d314de645c6d3ac911cc792d48534c9556d4b14d829f1fa8ca8e9a8fe628c6a58fa3c91d1228e99309435d63251d85a721ad734154b3f41e682a96a2793149914c9ba8e2d92e93c247ea96c14f916a31571b (by decide +kernel))) (chk 5 3 1 2 4 17 0x1054891655a566692a3f94af33f47924e45a964ab056b22e990b72f24e75a96a324ecf (by decide +kernel)))))))))) (br 134 (br 69 (br 111 (chk 8 3 3 2 5 21 0x010b064915114d465959dd1539c1dd7235c1d471375ca3c5f32cab17255a6e96a224cb5c3f49b5c5114b4891b47d2be7ea6a3a9ae98a52769329d24cc15b87eb2517579154c4fd474974452d4e5172254f21572454fd264e74b51738c9350c4c4093e5590a304ab4fd114b448ae28ea12859ae83a5a7525c6b8eaacaa288a1572fd214895c49315ccf1dd01244511f5094b5453b5424cba41fb35214ab2748928ce32bc5f32c8f41d154c8fa1067391e9baac8941c855088f4dd22cd1ae64a467191a1d4fd1a46516f959c69b933114c45d41d4d48c913b48d5788d60a1e3f9369526a28c8f252a19fa228096e18255a2e9abac9d38c39c8938d5f1356c9b2de726b91348e1f05 (by decide +kernel)) (br 116 (chk 9 3 2 3 5 24 0x004ba8673a0e8b8aa51499335fa8ea0b2b23e9585c8ae4694258cad4351857d51acac32b23d434e55959656a1b2a8b8aa5c91f3535c616269ba32aca9eb0ac72996a124adda1946d23d012ae228292b4655f5363a1cebf32c9b17e474b0afa2e3acb6269bacab5a12a6a0eb1965425513f5192cb2953505958cb2dd174de46564651d54d5163b3f12b555492467e479ae8fc2c559424ca8620a9aac51f5154d18c99284ab1968d154653090732d434fa16304691d4af2d49927c832e50742cb12851e919374a52360c2c6324690a88a92a7c7c675bd0b5f85aa64812e5054744191e5c97eb14448d28450c2d2e1329493eb5415392c48d3044fa3c9cae4ad97ea1a56975bbac2d5124a902428fa468af05f5a9624a8ba57a5d063d9460a1254e25ca0a4287546a5caf244a33b8d60d6ada9e891dd49555975850b0d7374784693247c5c672bc48a2e478faa2ac50129a289da3a962b528d7e1d42853595a929691e40ddd114d8bf2d5434fd53604cd2bcaaa8aa9ad2554812369a3a9fa96a0b2b23c7691a328ea88a5a42d3266a44b4aaaa99fb398393925c4d91e36926838ba3b8fac12223e8ea80ad413c731648f1b4bf20c978296a3aac4cd0893989e4b97e4091a368ea84a0a5163aaaa9280a656e4d4851223e90a234854452d575391855636ae4951da42a72b0a0260ad488a65af33 (by decide +kernel)) (br 126 (chk 7 2 2 2 4 20 0x000eb71535314a50f4fc9fa1ea596f394d4cd25d7546511284994c54741d452554b5897f2b23c2844453248b349d234952fd56265154c4934b55948ce72fc7557a0e2fc834cccd52ccb0b29523c7d244aca663354f5e52d6566a30a0e4892aba8cd566aa52e627558b8cb9 (by decide +kernel)) (br 136 (chk 8 3 2 3 5 23 0x0b1a52c1a32b8a9aac9a651a865fc7cb7415531ce6696a5197ea1ace1dc9528cb72fe9f2b119a7ab2a996e69c5d470b7839964194334d31369569acfd0b1471465fd1c7f20d7f5dd3283a2f2b5ad432ac2fc9f4d57f55686c1b0e5bc2dd64d90ba59355dc9945d0b2de260daeb51c9b52d3544d0b9f99250da66bcb450d8b2c59ac1a2e6992b5f956a9a9e2fd6e5c49d2dcb88b230aa2a7956bf1749145caf3048db49355955d58d534fcd3253432e3515ae0a2c4ab13a6096246a3aa5cd5870af2acbf23e869aa54851549b719466bccd37 (by decide +kernel)) (br 131 (chk 8 3 4 2 5 23 0x04a49595afaa6aa68ba333f21251aa2b4a9a9b8bf2c4b946a2e22ea18eb390d63b92ea697f2b5ba921da4aa9a5c91a42982a2ce49d5ad658ca161625cd64612d4cd42d1930652eb1622c4cd4e4a11625790a5c96e9cd64d79493660aa62c66f150c25c936509ae6083ae8f434e49b2dd594ad0b33d632d15156e72b72648d20cbf2149f25d6d535592855150e3a4ead6aa91d334b716ea1aab39276522dc468935bb1aaab02a69433961e570548c91aa29591a50a860b57693296aaab0a04915f8ba6698211b2945d451c4e32449b48ced588588aa3e99a5f906b5aaaa49432954d232aac9939264cd3065251ad69fa9a8fd460b330b14b9465ba322e93a9f91e40982488bf2c47724d5b8e891275331de0ad3 (by decide +kernel)) (chk 9 4 2 3 6 27 0x026e559423393ea39374ac6751c995f91aeb0d68fb9cc922a9aa8e82a3a38c4c5f871184912e4896ba0a58ccc4f8ba40a1e1334b4454dc75b8a1e5ca055f455554ad055f84e912418e6499927147c5d455da1d634ad4c92349d19b4b4150f39ceb2bc9720c8f3342d26469176e26491a7147cc5c0424e96a7a3e82a02adc4e7209d7684ebad324b9069aa3abf3248d2e441a1273a467591e8f9c475c045d0fa8ea563a91e81a69054545fac238a56eb20c1c545828fa2e96a8f90f26c6b1ddce758eb4794b23cbf1dd5b89a2f3958adce30ce9face95a465890a4b89b923395452359d1f828af4dd3f2250f8988e942348a2429a655a527720a8f8a2519028c9628f758af23c6b2051d32457a5655a3aa58671dc7d2bcab2645d9ca4636922b1719aec115e26a4ac3d2b1de8e0b5a1a469fc3c9f8b8a18aa0a286b0c550554481274a126cb1768af0af454812149d43d6b19e333748c58a6a46a2a2fa1e9188e3399a4e93e50c5ca3afc4155e4190a5f91a777586684c99a35194714153a2147146915133394b50523d6158bad1f26d135b9aecb (by decide +kernel))))))) (br 79 (br 130 (chk 9 4 3 3 5 24 0x01f67d0aa9523c4ac972adc647a9287a02c518acd0fa36bac8528a49cea47a32718a2469ae8f899b7d4b5455325c6fbacc547d3728cfb25675c9e0245c4b8de41a0e538a33323d5955444a32b897e22507999c626a9932c8595bacfb4de229d08d2746923c971c52775a3e97a6e9993662ae46291e23ca346551202a89325398afb2fd119399a3f9192648cc1d4947493a8caf1fd23759368789749d3735caf41c773149b6f88918d0a49d3f74a4475a1e65ac65589b6f89b2ad2b58cb91dd075155b27294922388ea35ac65c92666bac83922fb1f6a6a8a6f895a9d0a66c9c5452726d2b41d0a9accc97338297335b92e55b8d37145aca72a6ba50711f959da71a1ecb20e87a4648cee4ba2eeb132718ae46bed5ea108ea526d2e4a3534955148525c50e5242a72959124bad2ed2648f2a24ad2f9caaa83a463685526469214a752c5123c4aa8c9b30b39274b994bee4e2e5394d529275112e56e34a9d53544fb1190ad1d53d0c9513a508e246b2ca337c8f09cac6a19bf3f948a12de57070da2dd432554e46ae665939225437d8a14e46f959393ed6711e0f27759071279ca872b16d2326d1f12b2246317d4fa59563791ea18b66f8b749d435153983a46eb9982e51a3f90aa6a6caf23c4e55148d295391eeb4749737e1ec11f649c9745cb72551f609066b98ad3 (by decide +kernel)) (br 116 (chk 8 2 2 2 4 19 0x002849a8dab89223e9068c8a29ca1291a12a4a16758a291535291c52d5ca021cceb25d1f4a542750a749c7f28d9a4ba5453a4e97a6ea2ae26fa727ea123ad273f49750936852523aced5449b55a5685820572448d2a89426d9aa5a5192ea692ac111984a5a5ca3ea5a6a3b5094fd290754cbad4b24e9fc2c9b50a02218d227e969a48f888b8a15291a582b50c11a46b3699a889060e2a6a532b3ac8d3052a489da26a4cc4501304a13b56aaf (by decide +kernel)) (br 102 (chk 7 3 2 2 5 20 0x014e992fd2f58507464c528cfd252558d64e91e87a126584d5294c96a4291eb71fcab75833aadfa812bc42ceb5aa6e359965a956418ee3592e578c685b8d3716d273ad2d1f532a12eb0123247a0e7e9465bb2420d3a5391e3692262894d948f575752528ecfc99ce50a3f5273e8ab1273f4c555a046d4e4c9086991fd2a1fc833f55e25221a04990e44d17d1950cb72146723c5124c7d5aa6f11 (by decide +kernel)) (br 95 (chk 7 2 3 1 5 23 0x004cd2f1cc8399655a6246a1eed042a648594a6ab09322da04b91aced40489234ba90a404731f481a691276a756e4a9224652b49d1d5154723559274b0cb491554634e60e1549518c512157520d454059655bac275014c48d2253975a2e4d98a48b4c0c65592a4b8a24c8b749d55429229d4e4429334b53540a3a4188f134854cad5d697a6e8bc44fd (by decide +kernel)) (br 81 (chk 8 3 2 3 5 22 0x002e49d24e5646992449a6a191e6593185a3e7122a93a86839968fa5e469a681093a86839d572648d75854f47c971cc4d55902469a642a449a91283a2a5a91e3bb04a194325ec554555949122c24093a5c9829aca52b2265a8a899455474be725456351e9a224c148d671c46293a9ca56988ba5ccd51e3b8b62ca72578d6208fa4e9724aca4511824ea564791a31b241d4c53ba6a4e92e468ce30509448fa9993850d0b456529ca9aa8cfd8348cac8ae5c96aa28fa64a1691c9c40a157183855a049a9223ea6451296c588bec2224cdc5151cc8518c973b86fd1c85225432349795a46858d64796e154b51d5391dc8f4b50b215154a4b783a4eeb1a6358d741d0b2554323cab1af3938a4e8f89d204d33248d215614892f52d1f1758235c6b50e633326a4a9224798a5ca2246a0e23c776484a8fb2b41d32fd (by decide +kernel)) (chk 9 4 2 2 5 24 0x04c52d205451f49713342d2758c8ec25151550a49a5a4ba85111c637d6e49a3a8088687ac65391ec51dad30b1a9631a2ae34cc5b3ed2750a221d58a49abc29c894450a769fac11fa3a9f68391eb90fb464cb87a227e9c632c9d304b93b4c9444ab3f51538cfe35ccb8817eb5d3a33a864db0e9facead8b660a1e50adcab4dd2732dbe1c4931da33992911743b9faa12249a9f6398b63fa8a8a9fa993055e6b2d435a8a9ca7e2d9c650ca72447f49e22469da3a8991dc85314a1235112ad96252fb3ac9b174c923463245171d533838839da854b9351cc7f7e840a65011b4a1164711549d1fc5316c9b3b483a32a7a6685c440861bbb64e2d9fa429ae4b91223c832146d888ba4c8d2398cb35ce33a942ab235be4a4eb3ec659a4550b62792e7e871b151a711fc891422ea45011fa34aaa3fa529b91a93c44719be758b693a0e0fd1e8923688e319dceb509126591a99579a62bc8d0e683a5a508b64b95e46a2a9c883290e683b25110a723d0748d323891a8591714e81264712848ba350ba5bacd33f58295 (by decide +kernel))))))) (br 59 (br 105 (chk 7 3 2 2 5 25 0x00fb3b5292d4d715e50adc829f64a96a6b9422bcb194a4e4a956489725fa329aaa68e9d4ed1db1f414d724f33518c13acb92bc8f2856e4a5054d627391064d99e478baa99053ecaf45d3f7598a5bc445663a96a528aaaa8fa9e4a9068b8af828b2aa2b1272859364798a40a9aaaca5050aaca55e4798282936b2c9d0954d457da4699c1cfd (by decide +kernel)) (br 117 (chk 9 3 2 3 6 27 0x004d5112555510539184bf23c34a6a8897e673b5090eae925d0b41cdf13d2941a0298a8a368e6479074a51123c51184bf5353321694ba5234c4ce58c29144531b50b254e92191d9f92684a645512e47a7242a3244a7e41a3a468b92351f49d3f8898aab07f88a6a368a230aa25453239a628099641c816292aa726a6292a66a0a8aa5a848c51f46d194e94c9da910429d2baa0e75196ba926b0a0242a1255a0433a4f112556a2ea0a3f88144531215154150b5c93521449ceb0525d15335094890b47d2d4a53125493a168fb350710119c735a9c47d214911fca7425321c461404911be0a6914054e5fa646f8e2a7a92b1a53052ad8aa30ea8a8690d288a6251a64519d51d1666a1334fd179aa3a8aa5aa48ba98a52df2fc8908d94a6e3092e8aa5aa2a67072ad8aaf0df2255e539564ca3aa28e63a4953b5052352914635a564891a4aa0a41d3956ced25499539073f4b4ab9392b24515425450829473f94a129992ab8a8abaa2b072ad2d62891404ab53d1f48d155853151d2d85a84989028ea02668e92d419c5b6697e84a5a810cf114c5014c880a24854b4654448114e6697e40a2a948b53a8fa85a3a4b47aa58cab790a83a654632c8f3155e4a4b7a969c9075ae4e4e48142527949da6fa16a323419e0a98a168538c959c6839daaf56d154b542b711a29d569596a50823d02b5285071bc5d4047f244651235bd2752d6e3fa652951828cc691a649145c8d4a52a16f1d1a4412143ed1eab165192e4931564746d4053294a6a37972348ca49a9c41d3721425a9729404df5b8c22cb371c56d52d4d16f2b584df93a84a3256c0a545791a11f27508ca4a9464ca460ac1 (by decide +kernel)) (br 111 (chk 9 3 2 2 6 25 0x0fd1ac554e4c5234244aa4b8c23488d8aa5a3fa3a40897a4e85a5684a45194a5154c4434b4ea1c44924484a96ac9d499a4ea8a05194c54d4550a62a6cd708aa0a673da96958834150a969029ba160ce6b9c6828b68a8899ba267f19441a62852853f305320d621ae69f9c68d24c990fa349326d18c81133338862da4e419ae82a12854dadc95093305428e932889514e5172e581304694c499a6aafaaa40c74d7142ed444820c2ccd4339555134b5234fd191a4d7256499126b92e34a72ed4450124650ae258551a29261052b446029974881405111a44092d475398884089a28cac71ccc8544d3f49ea2992529ca56a16682665a2aa2e9cc04c1132a8b5d310aa34bb5234aad41db515d4d71551926f093aa5a9ca6a8a93f2166649a468cab2188aa44a2a754d52d13349d0b76a049ac05115a84dace9f897a729b92f294d52d959d50150880a849aa2273a5266a2a97a4e98a3a9cad5322050141c934652742d2a284b9628994750149d2335e0a26489334c5445054046564915474854453531522a311345c9199a464aa2298a529788ac4c9576a02718afadebe9da98aceadc4c9396e4c84b6029c96e754c48946511174c14bd1d24499a4e8d314b64bb8cc9a589508d2551348dc6990ea8b9327491a91658419fa6296a4b9c69f8ba44c44cf2dd292843e92a9a9c69f8ea948f69192e7e9229918a3a92a67a34669464cb2656af (by decide +kernel)) (br 87 (chk 9 4 3 3 5 26 0x012f2654b4151d4dc5264e94a2e38a5e5babe9a9358988925d1f1c5372d55733465071112e8d266a3a949fa518cd19d3f4a4fd1953219495154734fc9752c7b46a2e404a323a94a9a7ea6480906588ce1d95651a7e94a84163272ad422ca348a97a132b041a550719cfd5547d4a6223a91d4894223a2792ac125d5931499c4507244bf46871304671f52f0fd1c55635a3c57d2916dfa609354759639a0e8d1fa9ca45622c5135346b23d45424635b9594250748d330ca84abaa699a1156a6719b554a44358d1d524611fccd1c50748e4e4b89fab335535fa849d4ac8b695060a22954764e4692e65a125fc04912269ca7e94c553219c831c4972549123cab41e0ae309b91e33ac283ccd23508d26591d588ab608cb53475488bf47c752de728cbb449e5e51a0aa5ab29c97e5895624632c907158e4e96a6a5a99a9490649d1a989512350141535a694b45d37454ed3254d414564a145d794047d82a6a30b591f5834151758899668895356a4a9c6afab7279c84fcc95c55f536c739595299598a132509222866a6291a5892a5a9da82a52a69559cc9d530994a64f4b4ad3797860d51516b276aca4e60a2a297aab391325191ec9948948eaa11a4b5a6c9c64a0ac533d178395152c83174c154cb12451731622fb (by decide +kernel)) (br 81 (chk 9 4 3 2 6 25 0x0404b5605510cd2465a994c4aaa6a595351c4974bcfe48d134d96e4ace77ea3e754642da6e9142e5ab111335d1951d2f2065a7ea5698a17292025a9fb112c67db2440a628fa5e9b96a55a2280a2a4c8ba64b042a9834d3b44dab2a8aaaa38b764a027e898c8d2b4ca92968cb2dd2f3f65309252a8a9b1d12d97a2aa8abe4d4b7ba4b73b55189ac6525511d27d936a690a76aa2d7284ab918d78ca0e26315465115354f48d674dcb74a6163f5475748542488bed451564bbb54d9589b464952165b90244abaaaa32a490b50aa684a47154452d3f5921fcab465454a5373352f3063b3f41484aa298a02a4a7eb1a6e2fc752159632e9632e5255880cd4b551d7f25498bb52f2ad293252d85a724249aa8a2a90a82962608ceed9589588551672a14245aa8e3fa5e328ea2190a9925497a96b3a0a668a2848ab011429ca0a558e2c919a911229ca5264a0225d012453282b0447a46508ca48ac5f72716e5c98220335444454a4592e467194852450207b71544a125ccd255273a8a12acd75a929534449425b9d51149c6526c7d414a721495212d7245320b27d3f43096e55a7275245623a53910258b5d1f4bc9597e97a732741c304812e4c92c52e2a9ae4250a4aa269b4fc83a4e97a46a5a2655abe8ea630b0662dade9c8ca3e8aa588ce5f98264adddb33097a0e7121527948aa2c8ba8a9122ad923269a8289799a3518d0548a22c5 (by decide +kernel)) (chk 9 4 3 2 5 24 0x01324297e32c953ec468cab1174bf479051022aa02952c4912fc830c1a59969597e7d92a48a14c553842932a7444fd2fd5638ce91d22893626e1cba4fb45d625ca3c834ac58a0284ac64055123acd2c5056586625e58a3a811a4996092f889067e93774a9c25a84b15552e65e5a838e227ea650b155016691d20d2b444fd588e3404591f68f10582ab1c6ad9121969b93f95a02e94e4c938cc14c91eb73fc9c2450193dcd1353d535154d415715d5f695ac69993f2aa478994a5173152ba5bece31622546d25b4b21553534c5719728fa6e97c9c1c48d3da96479564298b33889da8a8fb5352f3b4750997dab6959dab5a8ab1445051c7532e47d9364a8cd26d6a499923a9720e246a2a95ca54524c5d0617d9c69958a2e54e0b3f12ba8a16318ea9390571a2e4ca5a6698b338392aa296aa69730765d4b404bf51c33cad175fc7b54d1f29cb8a522f9269fad626a76a3a88a5eae92ab126aa292697a0234a229b9dab5859051d47b16c954694e11347972408ca428826722495335015592ba58b120c852ac9520501525731f49135c7b1ae3acbd3733089d2d37244bf58d1f0f72b29e6ab58559c47d244694d94b8c9354464e5ccb5d22e466a04bf0a76697e74a2638a5a9923429a85629d433a8497a664a92228e83a7eada4e43216948e2b8aea98aa28c99d173aa2ab1325fa0716689b3154e8c91a5c9268b923072fcfd0ca4a932a68ea5a8b9266569691ae98490517489214a7284b51f513091589fa4094e4685b41cd749d2b0f54d2d47d29ca14d846937333f52d29cb52c48155ba4991fa4d9552733f4b55357e2616e962c64ea6a0ee32a288a0ea693293a2e82bed8297 (by decide +kernel))))))) (br 74 (br 87 (chk 9 3 3 3 6 27 0x01134dd1f29d1934c889468ca3e3886e9b92e7692218d826f9d241a2e2a2a344537464e92650f304b111c931fd3920ca720299c5c8935d2c749da51a4e69a32919be25c298d61b8aa8f265c645ce71cd2341aac94ace66ab2a298a8ca7e69a2e889330711f889da5891a9f9067394e82a4694a2e8a8ea2733738d4745cc126501445be2c49cc156120aa3c5d594b431c44a18a11c54d57509604ea8aca4c12660e0c74b45c8d87bac378fea883186e38a646b48c6f414a8a35c6898759da719325098cb11fb174fd073aa222c449d19769d4551c4c51627f488530c51d48d284b11bc5ce323e9f9d64e8ba7e96223a5a918e667a2f071fd06cb0e343e5e1c44f404931cc531548d609272388d4ba6e8b8eb889964193f4154d58d7145d753352f54c9caeaa2aca34ae291aa683444939da58a2291304993160efb08d1d52f71882a4e6f18c7333d333360e0faac92e48ac4890b1a9aa141a345724c690e2cd748449bc7f50c711cd172c425a352960a963aa8e97acea1a7e319373a4e3309fa8496f93ab27f2844f334692ac3491a3a9cd1719aa8a8e4e99e3a9c63fa0d076586094239a34911397591a8497e96a5ebaac2753f4ab3354615ce938cfd444bf32ca7146631ce8d0a349df673901359d67f2aaaea5aa6c1d3220ce31d4690c1a895625c73315272ad4d38cd27e91a67aab1120271a65bf2b (by decide +kernel)) (br 105 (chk 6 2 2 2 6 15 0x01176bac41bd1e3b5334a52e678fe3ed534b51f48c6b1d4ab415aea320c60b5c8350d514dccf49d624292282a8aa68c14fcb575c1cfd (by decide +kernel)) (br 81 (chk 8 3 2 2 5 25 0x04448d29cfd4ccdf2ac204c6bf33c88c14c6aea8aa8a99a5a0ae99a4f2d082a8ac25fa224da9a99cd5023151a3148d1fccf37d132fce74ca13013b418a8f25c5f1b9da4e897739124c8493348918499314fd5f8fe75182559da84a6696a327e97e0829999a938c123c97104cd185199aa127698d0225cbf3a98a9107525e1250a622cd350519499225012acbf39c975864e119479362b92e328aa448dea79f8bf236724ad3f32d393f8e21362a8dea4a0ea713d8288a5a2fe666fb244b509414754c67e13246ac33537d393b5051d4c92046fa96892fd2989a3e156df4a49328b090c12f8fe2e9932d1fa752fe561fc8d414c95343d91a19a6c4e9d4bf41cc5918e93f511264c1234c931666d7 (by decide +kernel)) (br 111 (chk 7 3 2 2 6 23 0x0b8a2ea5a9eada26971bc9349c3052e498fe38a2283a4e6ba053913720d1e20876238b63193673a7e83a566b8d29933c98a8eaca2a97a6e6ba56939514dbb412b71d9c471d4534dc7137ad4692145d415373b47118d0110c75424c92644ccb54f479363b4fd26dae7392b45ccf5453f26cd71ae4cd929b8bb1124476c24614baac8d (by decide +kernel)) (chk 9 3 3 2 6 23 0x0065b5c6099a629fa4c84d98a991a49142a9c832fc8d3b471818d4e5a932b398a38ac658a96e335d3765a666784ca9c8f4cd531d4cf45cd72fccb7e91a2c4348ea7d8e235906a4a74c12346f17499588ed424c51556a8f17eab15c4e9f676a02748fb4a58254e0e1f683912c1a66a997e6314d1740465c45924c96232cc12145fc44992c4fd1be5662a9e4e7308ba4e60a72319ce993b48bc1d190c12761e3aaaa88a160ea8b91d22b124e859d29baad1e2646917c7b39c6f11c94872b1414852acc55f9114b549555514a4ab3b460aea9c99a889d283957191022eb14b12654e46bac47865a5e719ce8b8c699164833b61e49c18a6e4ea2238b9c933aca499e4c90b3eccb53c9e1d6859f72743e7e8f0e93ed1f1712219a26a58d623a164cb04d7588e9132fb3f51112f14c7b649fa308b6888daa88cb48b8c9b14d649daac922809628b9fa888de82cac3248d719f62528b8a6811ac5b1ed825892b4d90a8283ea4ec1334852b2811c6669853276c3c41656488590cc7316c91609d280a224c99aeb539fc1db295a94ea2a2e8ca722e92282a5a6491a388ea2345d1cc4e9ecac9d6939c49fc5d62404fb22697a727d97e2fa0e479623ec8f205061ed929d0c2488ba38a5223c9129c713262e23c895644126d134bcfb4dcd75599f2d23493a673f8884b4d2b54145d42e7e4ae5a8faa68b876559ae50e664d8f61647538ac4a129c8394e558c65aa028894238bad09235d2878811434b43d40a2248aad1741cbf1845d2848324e9f91e83a2a5fa86caa329893f50d2b45652888715599e8b88ab1235097e87dc154b3f41f63d12e5248a6a74a0494a5a879c63ece38ba16b1284c92358297 (by decide +kernel)))))) (br 81 (chk 9 4 3 3 5 24 0x07392e9b23d1f1951932cc158cd729c6741cd30c132cbf31a866f9263f94f375463ab0a9e91aa6eb3ec17eeb2ac6537ccd32e3a83936648fd39d07265474065e7daa22c32f16b3757ccd48ca72fc69a5e6fa8f6794c247e9626998276873cbc47b7c9b44cfb264fd3066a37d4b5846734cc194c540ecd32dc9b3a8912c69bace32a8e6f9425c56125c9126e025bd0c4ea9cc19a9350c132a44cf11507888df3f6524554923d0b515474dccb29d0764cb4478475615cf1e6354ca684a5ea3a4634d374d8cf23d09304ab658cb2ad2f324ed23b115f94d4a54719d3540511584cf264fd26c632754b538ed5bd514a497a5aa8c2cd350d37053a9af694ace9b982eb33e0e41cc9274c1101a4a6a5aad69690729ef66098ca2a6a80a53677dc9c0d685a6e6554d1e091668ea55a1633ba57e3b5234bd11535474a60e17ee9444df0ea96b0e609921d65ea2a23072dd014dd364554b2dc9b274c134d5148c2fcd3544d631d4d134a5ae2153553ccc479964560e75ace89a322e48d2748533511304992accb15684abea4a668f2be8ca464c9d63592e8a90aa74896e4dd672852f24c9b32d472dce7252424c1b2a5eba9970710a9a8caa744d4f8e8e749d1948d373eccb44c948caa693a96a66a7648558cf8b4dd5f44c931fd5954ccb52c679329496a33a6655a6a8a9bf2341c8aaa31934c8abedaf3f0d69f9d25890a94a2266a6633c7f2e46b2adbe0749d4853ad45919ad3330465324b5154675b8b51948d24d2e066b70caa29824b69e30a5c9948ccf4dd364bc9b305f61f4ed24c9926ce94bd11584651d2b121299b04b5564fb6b8eb26a5aab2a2aa264ae32d16e7499b0949d2f5f8769d655265294245c4b75468a58aea949945ca15333f54f2b (by decide +kernel)) (br 88 (chk 8 4 2 2 6 19 0x1451c65f9ae7499667a5e609b433d2ecd93a56b09d2a8a5a209366b97149cb74bc5935d0f5452e2ad8211e93bac9724e87a869f92f1734d2f4899e182959856754491334d349ccb1971733e8a652844a60e3f96e759228799e979567ec5455a5e60a748eae2879ae508feac82291e3fd84c11c47d476521822c8fe8f32d5623d9eb512e25d1e3992719cd31fcb95b89d26d965592b50c6752c8f38d1714eca65a8e8aca5515655534dfa1fc731064da52b88ce478e297285d275 (by decide +kernel)) (br 102 (chk 8 4 2 2 5 27 0x0013548d3733c58e1e41926428b28e8ea2a8fa328ff2945d016f97e848c3ae284a5a978ca8f2fc7f6583aabea3a7f5114296a4eaa90729154cf839f61c40f4e249d3f4185a5fa66971f622b512b3a96a42a8aa1c9d494554b48d3345d013251d1cd376f9ce274fe628ca488735f8993249104358d332ea9fc5d2d718a6848aaa7a6e73b7c3f96a389323aae2a2a6e949d2a7a2ab0a5a62a02eb2851e13f889d27e9928f4baac3397e85a2e99a129f9063247f1c45b1f52921e65a3c424eaa28e22998a2f8925aa0c449066fa16339cc6b18a5a9d711215322fc8943c7d515013253ab7 (by decide +kernel)) (chk 9 5 2 2 5 27 0x0025c8f32c5b065c9cfe6b8fb37d63305334b8e6ab34c23e924ba2a95a0269a8460a026290a508489829f8e7353251d3f5091ec854561e88896a8a95a12fb3b51d1ecc9454fd4b87399a9c1fc8f304851d53613a5b142959014445149c8d4e9829bb7c731be33a56879fc80a3cd35b839996bfc9cd74dcd35587da9a9a99684982aa90ab1a2b0f445074cd4e6b2d44bc5596e9fad697aa68ba6e2e8b799a8e6b90a8ec4488a52c14b86588241ad45d1ace7286b733c5b8789743dfa23a99a7e76a224112d1f5454caa63d953325291ad422a91a4d53f5547d224c94a4d74e98226a94a74854753f44483264c14dadc39cfd4b52f13d3f4d9825a91e8aa2e6bae4916f8b52acb769c4ceb13a2749916e1e739da5ca168391e4d896a128aadced5150f4bd2e5596e398f62da8a9a896448a6b0906b191ea9a1e8085b99d29424614cad48d13296a229a8a64199639a9c55244124914047525e9a20ca74247d245320d497428a3d352d1333559485246229d2add669afc5f8c253a0e49a4e5c5114a5354cd3641a5a5b92e37c972dc9aa666b9224d92ea74b46511e4d90a5392eab6085594e7ea14834052d4d542214a71150940532e9 (by decide +kernel))))))))) (br 139 (br 74 (br 105 (chk 7 4 2 2 5 18 0x0454b527ceb1f66b8fe4592e5595efb35cb11acab29f2958458cc62a8c94af34243aa0ab39262394a2f906949af1b1ae2854346d5e2bd2e9b90a1435792f3935e0a1e64bbae3284a030713350c6b25e3efd44cbf (by decide +kernel)) (br 126 (chk 9 3 2 3 5 22 0x08f43d194e432dbe8792746c4343d1e89a3e910b689a3e7f08f0b6a6a0e95a451948c7f74a7a878d779a2251d4156d053a48f6fa2c212df1063b8ea219ec7f95a22939e69ca1e47a7e45a5c93c668f2b4ccf517ca5234611eccf56c8f6f86910c9d114a53d48d1c4754589d1d51189a3e212479168f9d49f244432752eab0f549ce9465394b5095649d13b114151f41ce6256f348ce935d3f56c74a231b47cfe0f68fbcc8541c5b3a5052354f4253f4ba9c08e7a9cc7b174771951f25d02838b64ca0ac10650ee41a6645bccf554cc18fa465ed3946523898829328b8393e8794e47c2dabeaba8e8f91e45906889434328e9ca5a6faae8fc4d072732343d9622af5244f343e361569f18253a345724c7f1e48312e6f8ae918f246932a51a45592ea0a444192e9ca92752c2a093260c1493a3e3e8b235a863899a4bc450f95abcbf05ba1a268ca9e3fa5a4d5152fd1947d6d9c889abc8b47d634cc9741ca7996f51ed0641ce958cbf45497488974cca74b51916cdf4e43fc4c4b5195792e3fc7c3ac9d4f798ee83a5aa2a6aa3abe6594e219263fa462babc5f116839d23da5cbf0b1d2d4317d2d51d074e5169985f4b956df958e90e954d0550d4517ce63f9172b287151eaa2a7b0748cbf446364acf55661eb1 (by decide +kernel)) (br 140 (chk 9 4 3 2 6 24 0x0015e9fba47b525474048123d315153d09f798a77498a8f865a0e89bcc8fac72b3355e9f82d51e8b71cb464e969e8afb38b6b18a723c832fcf32c45b2ad3d1aca1b2dc614b1129b1a96afeab98240ace84d34752c53f48d6d4e48f74a0b27183174c949cb1585394a4d66092ea751c5b2be9671a5a989065f85398258a526293ea4b8e56163434ac4f68623cd646a2cc12145b0d642a9cc527c4f916478e635abd970f069604cd41d3155d2743d3f32e22a2ab6444753cd6312d7491a89cad2341d5e4453f48d431d488a35054c4f355847a4ee311d9222c9712d22c9d1dc8d1d57b798e65786e1d8f665a0e8f08b27aae8b65f236729a92257c4ca5a4c71d6c4595eadcad62df1673a4879be3d634cb21495a3e65ace839be429d3714250259c9ca7e308ba3da7a14f8fa7a9fa96669c63ccfeaddc69aa537c839be9cc149d1c48548a6247ce3214554fc9f1cc633143a8d2328e6be9163f8ae2aa95924d53d12e813a483a7a65ad4ab26a93a7247a563092e428fe98a52b1a0ea705395497b1c7c4ea526fa5a4991a83aaeaf56c5a95e8390a2f8ae539563fcfe22414a72229fa0e27d6a811d4498fe478ea8d3258232c8322c4f5d49349d571cc7b25ce929260a6a95a8b2913d9ba9ea9879e25615fd75324691c4abcf4a5c44489565a4d4e325b5359672988e354c97a2ab693a3c94b0682926538862aaa69eab7070939bab671a6293b7c6589356c6b324532351e2d94e419373fcfd62eb (by decide +kernel)) (br 147 (chk 8 3 2 2 6 20 0x000ab4c482a7294ba68664a1ea71dc1e6a1c44c12751b4e55f2ad0f48e6284a0acb142c0ae6a2a964f8d652a62748a54e4a7506ba5965ac1ac6ada863d94aa6d9c3fade98c3e225891b0ea389623f8f68dba4852753d8295684cac46caf958b2cad792ceababf3d9c9d2ad89d58d5e38a86b1aca47a8ebcab69896b1b28e4794eada62a4ba464b060229266a8ab69429e95e98bcd05282a48eab299ab6a625a9631b20a50cf32258518e823da62c18a846d32c4d2531575659687325c851dd1b94bec4b4e66f9563f92e608ab2d4cd07f64a6b3d8a94961cdf2ac9d14ec180a72a6850d4e559bf2b56e2258b8c588b680956bf (by decide +kernel)) (br 98 (chk 8 3 3 3 6 23 0x000eedf1d2719d696a3cfb0d723e228086b16c7b4889240912309fc7907b1c6df4dd313ad1e959f6348b61f6f338d091dce941c8f4fad4256fb20311405051edf6919d24891e42a631b334fe8399684a66244852044c9fc7b534e93cdd6a714eab14a42559504fb4153f838e2558ab5354f225592750f21e468ba52bee2298a024fd093ec9f4a52d74a5cbf1f63ed015060a9885097505245018aa5a949071fd154b57523d311d61227d07335094a52d74847bcc912fc799d247a024ad334feea9897f1b25c52cfb4a531225e7154244dd0723cd23ed134acbf2448fbd92e498ff2d1377dc3e22af (by decide +kernel)) (br 154 (chk 9 3 3 3 6 30 0x02c4a11c5c6df52d5747cd73ec911f71b304589d6488ab1e4948aa34912ac996af29c917988d3cc8f4a48126636b08fb46cf3244972fc8f988fb3ac9152e6e38cb14c51b4e4d76f9831523e898d6b1a7e9ba9eb394b8786b29c9f286ab8d647c3dc64b52b38ca584f9b49920c8f1c4b560e8696aea0792c4a5a5dd5430f332ebb3f2654d55e7a95a9f0f007fc0d9c8fa1aee29a6f3d87a5a89a568f8cdadabdf611e4b8f6a3aaea7932fb4cd2b3ccb1aba99ae24e94a57a56aba72b3c7dd6614adace29e96a0847aee67d2d4dc0a2a23d671dcf3abcf4535471fc377d916a0a86b7ab72b2fd618d879cdd3309ed2d5b79c4d1b14d1fcb2ada8eb9a5ab08ef2b55dbe4551b4b56308f3f8e65a9564fa269bab6a7bed336b81de7ea788f53d4387d74a1d5d4d294832bd7d56e7afb22cdf3cc8d305675bc5cdd72b1817dace7993a5294eb7c6cbf4dd1398c4413a734fd6f98a52a394e4fa9aa099a4089fa66a6ac2a7cb55d43d317993f44c592bcf34ad4d1e48327d3128471275be44d2b2851f41531608a5abe3a94b57d3d4c90622e9ab2ac29199b814b417481589824e99b4956c4fcd72acfb2ff03318dbd447aaeadaba8a85293e4baba4eaf28aa724ad5ea7c3df62045555c8d2ac4ba3e4fac26bac65591e35ccd3759d13798a715e3ba647523c879c6459ae3a91e899fc712358256cadad5314dd152747aabc9f15e4fa632b1ac4e92240a6eab6fc0419ab694e79a971135d012d466932799628fa9a38aaeb896a2d60253a4775998508c648a94c11c4a1a92bc94e47c14b7852a34631fcc12d602df5b4cd32ceb3ed4f4fd299ca623ed43584a5ab63f9226bac37523d3155d298d88b2bd132249920cd737ceb46d33141c2ac32b55e5ae9 (by decide +kernel)) (chk 9 3 3 2 5 23 0x009ba3cbf1e46fa1e8986e65a525fa2ceb1e68d9924a53146d4f47d134f52b22d62259fc3cc992c54d424e91eccd3fa9c83a72758e258a7e94a62899052c5d2970ab3b916318e6448aa2ea8a2c90698931799094a53174a269b9136f97e1be7765abc499164b9d295a522728f4acdf22c730bcf332d5e71b046f9963d956aca5274a7e5f8e937cd72fd0938ccb4586d22d825388d9be4fc1d0f1d29ea8a98a5258a2a830308ddea74a228fb2cbf2366fa5265a3e60a229ca3c82c24f329d5e20441d4ea53249f15e7522c799846f91e2f8a6408f674ac471b052e37c4fc9733d81306caa3ac4c906e64a9a6097f33126459326495f1b7acc5633a539038d3edf46d452647d91eaf43c73584b19c97e3ca9b050972d50f2fdc70911ec0a96beaae7d9334e6c69b88b2d54b43e1289879a7b333ed399f8f24c4f343c95becbf57847d9505534e98dc4425d075cd4557dea4ad112bd9157d6151cc98d93f27e129c98274ca4e2182a699252a02f5071e3d5d59e9a3ee62a3aae9ba7f11414949c6334e34149948d611554e7a8831cc5b1ac5511e8b14d62a08fb20c8b26245a3c6b3350557c55093a44ea96829d2b1a127193e5ab7ca5a722cb394f48f82adaa796a428b14154d2947b29c85264b5888a3cf65253caf1d5298a81ae37589933128f29414857aa125b5d31b3fd0d2d (by decide +kernel)))))))) (br 64 (br 116 (chk 9 4 3 3 6 29 0x002244788316c674b8e6358fab13ec7924c8eae4a1524cd0969d5758e9fa4896e369ae53a4f19479fc7748d133ec6b1155d4cd274acfd16c8d94e498f6398b6912fc8322c750375bd273ecea398ce53a5d62244931851d14c71304792dceb23c6d29d2737c9f1d42f9067e916975c9323c4974b45346cd72acfd585275092d4fd131fc8f4a4fd245273ed3d4448d154a166a033513346c9727d2b2fe3a88a321d678a129ea6611a4b8feab142a724e864fc7427e52fd44519b293293a142dd358e956ae8fe5390a1dcb71fca78ca467d8a71fd2b0fe47a262447fa190adf09722cd748d5d9b95641b0a1fca74768683883bae3289a933f7891f4dd0717cab234a7244cd23c8935c4699a3c47322523334975b8f641d3725d1e8b216661d64baca83a8e53ab64890aa4ccc9f37d5d07f2255b51d334f5378ea22aecaccb2f72313d505654add69fc661222691ac60b795a0e9eb5c8f48e668b25c958ea3b92b6b92b84922296b4a932b9a8fe4794350626df7e8b713e999e67599648a9c8f4ac94a9afb20c9793839b3cd757c9120c35dfa35ccb9aabe448b93fa2d271faa723e36a50a73c8488ea2f8d69ea3aa0abaa5214b92ea428aaab24ca7224bf9981f6a73f92e2d91f63214bf938fb4f8a51d4551b5655c48529c8350c6fa9665a4e5b9e7114f4a392319023d9b8149c8955c5b759be4ba26a793e41c767e14e41aae2aa9e2da3f2923d1332dfa14e9737cb713eaecaccb3cceb46453a32910b66f93e53c765a27a8e922a72945b20cdf4052b2fe36c5 (by decide +kernel)) (br 95 (chk 7 3 2 3 6 19 0x0022d3d47d1949c9738d2b1eca74244cde28f94e4fa4e71a5684d0cadab23892223238a4f433152d95aeaaba260ca2a93a4ccd491454cd49cc510aab71c4454d415654950c713d48d45a0284a5a9598b07424854054f55d294b48b4749927c8f16ca1a4696bd61e55a8acb25696a4e9a84c92699a2c5751d0f4047928e80a741ce53354b45ba3ca77a92262c6c12d45a369d474972656ed3 (by decide +kernel)) (br 137 (chk 7 3 3 3 5 19 0x0719e688cb4d73c5475bc8556d2308f51cc9275191f4b94454347dfa629f68398a7ecb535444a12dcfb50d415955b51e7e9740480a0ead9ae95a5a8e9115b864acaa3c1cc14d4bd9e3110f5a0ac264ab2b8bf52f3311a91aba9598a8caae3593a509622eb014a4f15853f9998288847943410a5a0ab3357e9962ca58adcb2996b52e44458aa29fa3ca9464a849396b7c3f5114b5e2d3 (by decide +kernel)) (br 102 (chk 8 4 3 3 5 21 0x01dceb49c448fe970eb22d564bae29e96a948589ac4b25c8b3ed2778894c55354b5ea8f22a25af54790a3ea3a9591252a4e62b7c6f8912d54129485479168ec6c4794a29ab562933071324992eeb22cf54f5159ba4eaba3625244bc47b4f4f554d2346d1d83a3e95adc8da86839c44a48f5056e6f8e246b2c25ccb559123c8a13158932d275a9224ea1e614c552c0493a024e96aa18fa8fa367d89f214b543ccb4550147c4fd377993e87d0c9146cfb097528f35a9233549d1e16a5bcdd1f1ed0753ccb0cba5c3d2714ab2ab25b8ee33a4ea0a5b2b1bf011569abec47c6d8b111276f96a22d1f4b4c943d1e4fae23f90f32e23090458ce3fa36ab1e53f32cf143d1e5b82ad436fa1e8d99c932dc4a54265a128d9de5618a3b91eb4a7ab9a7e4bca50983a3efd (by decide +kernel)) (br 88 (chk 9 4 2 3 6 27 0x09ba0e6593a4192e71a567dcb5650e34f51f5b9f695d05332344791a53a0e3e92650a5a99ca45053d3f92245847c9d895d4f54744685d939a7412922d8ce41916a79ae69ca57179a6a21e4b9168fbd56e9b8d711aa14dd1d075adcd3798ea8ea5cc929c918382acfe4b916f541d1d4b5274d5be1ae8f24c8d4b50f244398ea55d24592932716c8b34d3560c548ea6a1fe565a883d248396f2d2d44766e2de5a9aa57752ea52f10fe4993a659066b83f9f71b3985b2dd6d4dc7f1dc934752d6f93553d3d47d2b3ed2e710b54d5c645a3e3720ce34ac6b29c772e47d34c91274c179aca122678f2539ac776589d33c7f154b53ccb74f6863ae0e2968f32d5b48d2b1f49d257436f8972868f1fcb94747d29e4e6b883bacd349d0f1f5474acf3788f352c6416e831dc8f9ea4e6b8a19ae47c3cad9ae47ccd1b11643cdf49d1e5392e4ad4f3f9a67dcb54a16ecb1dc833c54733c7f1c699906a725c53996fb21e6585296a2ac3c8b55c53759be20dc68da4e99a3d1f236a39a66096eadade6fa66d79a822d2ef335cab4b54b4d4fb24494c3c7da3d3746cdf49e2b1126622d755947f4d51b306864e88b37d96879271e66fb2cb71dc7d24d2328a7aa9c9d25cd38c894a831b34c99a5d3d83822e36f520c7f1e2649ea41942a71c43bb7c5c94e266a2bd4775a5754b44d0f46d1747550a229795a3efd (by decide +kernel)) (chk 9 4 2 2 6 24 0x001f642c44f548ce34ccfd4667e5c8c5464b796c3c9f9fa9590a8ec9d0128426ea1d2c5390afb57d3355ce31c4a135d49564fd3d45bc061e3ee4e9d157091754558aa287a39a1223c4891e8e9fcfb55c45214c549d4a448b622284a953e3899216f093cd4217938d1f3ec7b88a12afa950749c851c4c5514a14ebac3d48d4a5093f465104da4293a808f54449d3ac5b5346b9226796e832ba0f5aea9b0f308761bab68f2154a3f48d1b51d244651c4855c91550a2c26f4b3ad0750ca1799f6d31e65a94a5b8df475092d4d74551f304ee419375d51d47e9e659fa064d24b2ababaa5adf4256d536e2fd474a6842b23294b51d2849953bc49ab04b595894a9afd304b53ec16ec69bc56c24ccf15b4d345429e6a9691ea393afb1fa96a4e3c686ac96a7d89d2de6b2b47e221e6a725ca1274b522c8d5948f584fb32c6f92e4eab25aaf2a79f665a4e47cd42966b1134e0216a5296e499e26784fd9cee60cac93916a38ae679becb14a6096ad713e8f11e88c7c3c5114b5755951d358aa1e29a94a9d399222e972608ca9f91e27c9132c9d28aa6a1511304629228f47c837592ea78c86b8eea52e47f23cc947cc114a649824ca3a9a9e24ea0223cd74063665a9c7ea85ea23a14e6d2e62a6b9f6b299349274b54a4a1942f51937138cb710d6124c773ec8f1fcf532d6a195924891a26a99528a72953a52cf54d48f424d3a6c0447a36c50f387a8a84a5aaba4e2970f4069a52d3f41d43429af1904bca52d5d55d49ca19594d8c91eac825d4a479924f943617abf42125942853a746135c2dcd746441879f6850be71932429fa5ba5c5b9aed322c7f528831ac851dd3f34d0724ca746cd74dd2d1fd725e5378a8528f63396e8313eb9274851fd6a47c467a79 (by decide +kernel))))))) (br 69 (br 154 (br 80 (chk 8 2 2 1 5 21 0x003a4f5404e3174da39892208c28aa0a2bdea71a1e0dd062bcf22d4cd23d0538c771cc5f0b5393d4933883393ecd7e8f1698d6990911e52974ac2829c67a82ea829125c5937c9f124797e9a6a5274154451c5d2668cb37c830551b4df20ccb295d2668bd0f95a26335ea3b89599c5d264cb514d643c7771a348e9ea9887a9bf2b53d3747ccb38d1a2ba2a2946d47d5b234cb154df06760d476f9968dcadfa3d4a51e47b879a6b1 (by decide +kernel)) (br 88 (chk 8 3 2 2 4 22 0x011f4c4eb50d1d4553f55c234eea79a6ab9d68a99c898ee74956750ee911571b43c1d477294574752d6fb8c235be8f86e279d27ea8e20a96679ea8e8ea4c95e264911a4794c53751cee8ab2ca592e9c9fa7895674a2a1c49d2e455464ab51d151ecea1fa8dba47b489a6bf057a7f435e55747dfa759e3434f5233ac452945711c771fd1319c4b8ff2b5fd3f7486715c7f8d9c6475394ac8d56d4747d1938ceb46d1515c47658972945b1c4591853f2b29f92ef51e5151b4f15ba0c749e2b1a3698a3e26f631ac712747925c574450f758e944d439e89ec3d134b5630e3333c45f8ee3ca66398c238a631b7a8558f25512e9cab241a222a956239c5c68f (by decide +kernel)) (chk 9 4 3 4 5 26 0x001af1318c73605454546517c7927cfd3a43a5b88e1a9ea8da8680a3a3892e3ad1b1b4734546e4fa328f13244b2ce3234479565f84519c9f38d2b2fe223a88948c8d788388da8f48b345520c3ccbe2386647c5935d1341a62788f10ad57444552247318c595f99a40434c6b78a0a9191a9e9fa9ca0289a56bf1fd1f4cc2fd329f8f63f92e8930444cca3f4f1405053d47f4c90144d333aa3e8f5ba7412e5f8fe4fc453135d3a369d23c860c151b4a4834c4bf1dcd73c4e9184ea1c51d0fd0525d390df4cd3a4bc4c829dd1b3d4bf13f4fa6ea5a82e90e29fa2aa58be791c63bb04958ca358f2f146ae48da7289a5a9bac68aa1e78a96669ae2b313334f14c4bf35ccb4a5613a4ea0f388a7cba11f3d44ce334d1b3ac19ce2cd35cbf1335f8fe919e680bc446cf152e22809294451399a5ae94cad40ce899befd4dd1d22452de6919a6a0a7eb1ab6899aeb0c64669beb7aaea788f9dccf0d52b9caba4e48f44c6b11eae86a6fbf441b093f56e329bba52271972949194fd1b4dc79a327ea7e9bcf5132869ba9eb38eea3a674b226df0b6a245f586665ca824ba7e4fa26a7a329bba4cd27e9ba96a7a1e9eab675a363a6aea19c6448c28f1d26fa728da56a3a9e8ca5a69a6e87b5e227a923464e3515139896f08974a464f9eaab9c64792f330611e48971c3e021d26688e09799a9657ab68d91b4e4696fba50698cac3ac6b9ba3c0ee8357cab37d37b0a564053744a32a7b5de2a5 (by decide +kernel)))) (br 105 (chk 6 4 2 2 4 15 0x027cb71ac295377991a49a127e9e47b6ba3f4b23e17cb7142a28d77b83ac4ab0f69492e4192d514834a56e33a028ea6313414809ae88922a6858d951540491a5a624fa8abf (by decide +kernel)) (br 126 (chk 9 3 3 2 5 23 0x011ef544c71445494ac853a51f245191647d32d05132155153d49957889a3cd7215565fa0ac91564ca464bb042fc67419454f4bf3d48d1d56e38a0a9d0ab88a2a8f9d2a48608b28d1448582a5a7aae455a9e3f97e679d2338bf2a89932c5925c7137c9d514c943e0a5c92b05fa7497b899255ca49943d2d7a93353ccb4f523324f34e62a02cabe52f5454cb445058f8f51f49e8aaa290537d0f464f5b8aba12e83a3289a2b713a9652d47ac4588f344d3d47c88964ab3b93f358fe4fa9296a0a8784cd2d88c4c99bce72a2a5a88a5283ab6b15242ba8e5895b35ac6a499d1b414791331fd4b252a0aeab2b7c9795a36e933c5ba52888fe42c7d064fcdf4ac470b7588cead99e6f90a82a0c53d694456296a8267ab63ca1e82a927d46c3e8ee899222be56a7a92ada36e947d96094d3485749be831f4f547cb91e51943d2d1146fa3699c444ac83a57291d48517491265d24b541899ea8ca1ef16b825e0ee946cc9162f53cd0f1e71944482a229ec4cae996ada971f4b51ea5145455071659a6ba26498f2748df24c6b324595160a454f14a4b89651f3cd0f58a5a162898aedf0af95a3647a66a5a3e828851248d4a47d74945164d6265293cd252d529410b23e90abe8f2499e64fca50f44d2d264ab2954d35deaa1 (by decide +kernel)) (br 140 (chk 8 3 3 3 5 23 0x06f95e798d6839965f9d2912dc9711485574915353f74a4698a229491a3ea26969ea878f2a4b04f108371a3e899ae7999a5f89fa3c71234bf17ef12244511e5fc444add70547d6e9d0ea3c9ea48a82256eb8297e87ae438a5a608f266ae24c4cb2fd1326274a7e451751f35c8f88a8a52e3ab50751f49d4791a5ca56154f354d234ac2931d3a8fb392e5d61d47d2449d1754552c555265a4a5ea0ea5a93b6556cbf4ad29445e244cc93d54710646a8660b8c2d906ad992a59d248a86cb272829d3239f8b557465cb42d6e3314ad294443ccf61eb11239f8e6428c24b99a808590ce8399a489e6a2a7d371963b8fec1a22b7162c3a7e56d63184553ccb1ce485444b28f16288a6e95a5dd64a4b10972ddd6a591531789ae4748eabab14c4a59c665a8680a626bcf61e8993f43ceb0cb41ac54d3365aa5 (by decide +kernel)) (br 91 (chk 9 3 2 3 5 25 0x00893d4af234cb20cbf0c14c513404e91c4ea3a4831fcd732e227aad4771ac94a5a9c882278ea98a268f8755a926668eb1d52b3a4f34051b35c473b9943f1fc731dc750c485444411aec1424f12d4238a2cd1115aba497448791d289a028e9ea2ead47f3c5054193744d1f35d4b504e94e424c4f1c4774e56a74a02968d6f15f87aa2a7518266d2478aba9ca224f4bf8a91346dea44543585494f60a6d47a645f8eb52cbf8aa3e3ad4b45533829eab90711eaa6a65492e48d78a3e3e91222982809920f35d67a5fa151f11c6d889411c5114cd3982a129d0ee788f6308f2348da8a8ea1c5314fd2d43d39444b8a929ea729d3a499454c91d51f658f14e4e94147a9d51f445153257e4b87515b47d417aa5a78a72389d288a0a8ea64591f506226349d43a96a388d2991447aa0a3dab6a29928896a23a747d1551eb1083ac2a7d8e0a27b0953d6d4a5d296a266b9ea474f59888d20c3aa0e999068f8f5ae8c53d164694b5451e445588668f34d265134dc0aa7316c4f4149735e666fa72e93d43351b8ed150f808f337c7f58c4f93379a7ea7ab74b3ad1b16c9716da5a82b1a0e58a1282a263fa726fa368335c9e9d695c3c229966ba26418d72d888cd52d3908352c63291750f46d233d5452265ec8b2d40531172adc75e2a5 (by decide +kernel)) (chk 9 4 2 4 6 25 0x0304f11dd013cd4b2ac7f16280b8c46d09575293c5074e54ab2ab32b44c78a0215d52942e91e499275619998284a2a8299687b5c2c4ee3a92682ab69b932609be658861f8feaf14a8a96297156579c6bf16255834a95452747b194c1265091b49fc14f543d151e5ae718e9335634046b43cab22a6590689a3aaea0a879d260a1280956df11b4fc61748ea9b93a24e0a8a9ea87b5c58b8cce1f4731ac67514e32ac792e4cb43c55b053e1f42c47365a0e6f8c2834cc7524d5e38c691b4f144ce92c52e1065c9564293a3593e87bd4d74248290a4ba124f95ee91af395f93d4045fa364b8ea6b9123cb24c144cb9594e93c5390f536ae2b2a72489d23a9825c86d5ac749d2127995660a269c9d24754d514691d5e3290df114612349d2fc971065f91f29615eab10454f547405575949d2c51b4e50f5a9e3111c62fcc955c8d264b937d0f8ea464e9628dac246d574050f474a137e7a2c68a5c54f5752b194892ac9f35d012fc5f97288b8e7305388f144cf3454994fc7b3d44717c3c53928a949d297134c5574199266a0a9b93e35a2a58b7c78c3cc10a52e46b6fa7ee3296829631b1124e83a5e227c6cf30e9a4856329454a4fa125750527c9d5ca2ad71e66099a0da3ab34c13d4f1154512e51b5593a226669e2992748946d6a524cd1ad1b52843d37799318dbd51158a3cff43 (by decide +kernel))))))) (br 95 (chk 5 3 2 0 4 14 0x01275bba4f110d331275b9ac8516c93d5c8f2ad0732cd3 (by decide +kernel)) (br 116 (chk 8 4 2 3 5 21 0x004252d4d4c12953f6ba0f233f43b8b7294f13154325252a6f4b578ea0af78cd4853154b574fd1c46d4458a42ab7092d41428d9a96b390995a99a4498a7e8fd509832d295bf2b2c65bacea6a8e1dc3ba9b6352d4759d0727105294fe2dab6a723c7ea4ead98a319274e5123e906478a12248f20d5635932968da0ae892342f10cab1e67718a528ce7d109448fa939ac1b46e938ee55a0d5ecb0b52be6a1fc4fde683ac635abde247a629e98242a0aa19411599ea829aa9aadac695afe4b8ee47c152d4a64efb2568ea7aad9e2a493298a5a5a91e4b9053c4b5445314b64e8f89ca7a4143b9263e8e6479074d2c92ea51c4c14c48fa72b54b63249c6f94ea78b67dbc49fae55747d314b48f1b451d274fcce6f8630b47565aae5791e8fa5a911c48fa64444f14191e9ea629f9265bad43aa0a3ca7e9394e349725ab066aeb (by decide +kernel)) (br 102 (chk 8 4 3 4 5 19 0x0078a6649a132b1b4ab49d0f2d4853f45b17188a6433a446fa325ba028494b3ae3e244eb3c499838f3215c6891e29e9194d42152b4cc6d75adc53316228f9ea7ea8680a0ea703acdf889e4af5251a15ea2a9299314f5404df3f4673e90f4252d49d153ac6d4d4c54490a4d4c51d696a6a8890a37dfa8fa94ab48b2c1cd4a428915596e5a91949c188b1c3cab9a8da93c44b73c4b52650775a3c6d1cc5b1ad5e87a125a9263150a3e8f29394e15e3e8aa469268290aa594e87cadfa478df38d56256fd4053547d5b4dd0538cab659d6a1 (by decide +kernel)) (chk 9 5 2 3 5 27 0x07db1488a9a7aaea9c9fa64a350116e6f8ab6288299142649321a9fa2e4aa34a5a8c8e227e8d1558a91091648771c4831fcb762abc31a3248a12388aa16edf54c5b2ad5b3ecaf55c6f8e65390698a564af02a1869ae91335888911c51f1be2d956b2ab293b15457e84ce86c4cd5293f52d56c897aa729d083889fa1970f1dca1424e32344f1cc87bf5074889ca22eb3ecc513d271ccfd578fb38c3990671a92b73f4b93fa942bca14754d4d5734dc3f56e1d94a35a6aa1b7c5ba870f1fc79c9e568c852b7c992348923cb71c455214f535d5b5145bc547ec9ca16593111529214b55847114a43e6a8cc4509285d6698af2948511587a4ea2bcceb4a429cb5b9aa68aa6e9591ead9d6b7c452d41df626afb47d5721e60927584a532de6abc045294e4ea52428d63891e5c895cd5be6b9295baaef10d349e2a34d4332d755287d9a693a0c772dc8f5a8591d6b93c4411c4833ec99274659bea51f6b516a44a3e6b1123f0926a60942428ea6594a8fbf4608fa418d65c8b915475304cb23d1d55d439a96a12b9bc458351d79164914055747cd73f4cb52c6696791569a98a7da7e47891265d68ca4e579194e94a649328788e3891e71a464ba9229b451e46d1ad42eb35d1f16d013d56e2729fbad234660e3ac20d3f19ca125dc64653547aad532bd0729527314d752dbe43d4b23d574e5273ec4347c2237b87a32a9ab6918b6a5895c45d67da3e93a74285d67d98a65e4e46a3eaf65853cac7932ca1234df5e48f55d3f4cd0726a87bd4d7031a7e3c8e647d0d5b93bed82699fb05 (by decide +kernel)))))))) (br 79 (br 154 (br 130 (chk 9 2 2 3 7 25 0x00a1bacdf3147f34d4b26ccb3a53f25cfb29cd7334fd4a45c94a488e27e98a2d2b6d0d53574a361e666bcac116e326d2b5099a5f9d655c9b4ccdf4893a1fa773d49b4cd82246a20eb5b9224492a418ee4d94a5198333314e98085b9726599a46bad4e7d9af234dc20250adcdf30491314b93f6466692e37e5252d2f25c892e4bf24553405439b8b725c950563992e5ba669bc44889c49b2e4c5202719da99916a124446a6e4bb04fd95c3cad91ea7a860659ac951648325ca35299a488e274983394a53f28a9f982a723dd662a6f1911e1e62265891809574649729d0f58d820af5ba964b94e4cc053f509016b8948baa092ea58591548b1e48988a025cb8c8f28c919b923404917dc5414288d8d963baa669972479225192332cb725d2b29cb97e95b2227e848982ababa5c60ae6ad9a666aa22dadd8729e66444d37dc7c1b6a2246a597e52e7acb4553356d4580844696a725ca319d8326cab9daa2abaa6b025593680c8d152be6e099abc731389e4e8ea478fe405965192ef38f901505375b54552d5b5356106d14cc547d4d5fd3a52ac651c44b7b06a6ab6aca663a8a08a6f38f9d25cac2c1286562c3232c6aaa442bc9719ec6a14044ed6cb3cac4fd5baace4bdae72f52df727 (by decide +kernel)) (br 76 (br 138 (chk 8 3 2 2 5 21 0x000a799a4e57bcc9743c4d882459ac791047325c775098a50d4e4a96b3148ca32fc5590691a964f5315b91e879164b97e4492a8594ee311e1c8d240bac2ad2e9794e9fb345596e4b8e63c936859160f343658d2989438898a32d434c67e0d72f4f4b578922609473717353d56a9ab6a18fd5cc97ab8cb719465f89749ca7444af4c4e322557759439bc7c4c56a50a4eac97f5846b798f333a724b84aad54653922fb (by decide +kernel)) (chk 9 3 3 3 5 27 0x004b8834e95e3f91a44982a19963591e53bac4b9ae698b65198a959165f9064794e5bccc59d3755d53798cb1acab18c5b14d46ad97e5b8771ad8955ceb74c9c25c8323d2375a962a2adcbd3732a75d5d2b26d81584d33064e6fa66334a122c8337ce919d4b25d5723c66adc9b1314dd574add28093a51ad42d5335c5631b52b94afde2718cb26cd751d2b23cfb25ef11e4bf4cdea3c4831e24ba4e41a748f2544aa849b305fb0b0bf1153a369be7d9e64d96a9c99a0b8cac5398a845ba0c8916e9b17ca70415b96a4491a2e89abf2548f4b47599653912479a447b06023ee56399f67191250a8e99a8685936609be2689e4792f2f15e951014c56ebf335ea0c12848125543958b64da4ea72bc7114ebf7e92262c3c25c791357535cda208d31e94ea296f07f23c972248d49ceb4ae5f01608aba5a939d679505314fd0f47d6a49c8d2d5465f89116cd3628b50d48329cbf6688131471404a11469fa6e269beab2fc62a834329c3992278bacaf4c5d2304a3104713c6731d0f21d8ae298be279164b8d2209461e5310f44f37c97234a34e8e640906389d21be93893cc5d21ea0c810eb47c8b4f4739893a40a3c3493a98a4e4089abf28d6a12d749f6398927f544e32ad331d2972248d274d32fc4b49d3ece22ea66a3628b54dc3918c5d3f43acd729d6f989053912d3ac715a9a4892fc81544e34a83a6164698a368fe9e8eead92e399be57cdc8329ce33f53949ceb4cc12a3d5c4a742e5a468da50e1e584795b64e9990f4b58a9c9fb2b12a3f946578b7bccbf3ae4e3ae169b9fb1f6688128d2311 (by decide +kernel))) (br 121 (chk 9 3 2 3 5 27 0x0a735d5322cd32dc75aaea359d373eca9aae99c9c1e4508e31dcf235a622d5723f94e5291a5d26eea5a98aa291e65a569fa4f2f605313ac8b0aa5aa7a7aa868fa0262e24e20baa52d47f234c55192f24e75c7c5350c51b5ccb0eb76a9cb526d3f4c58266866d149795e75857d2e56f108132d4f4fd82a1af27899b2d29c9b31447d8278922aaa7a5caf6b798a529695655595936bcc9dd24acc13a51f4dd2750cf5a08b49da6091b1f50d4153ca52d4f138d4b9cc74fd4a467dd6bd8ce559463f4eb4b4c53a55b28d6e7d92e4f4954b5ae2554e11253cb66e9885b9464bd8d534aca7504fb4dd433a63e1ad979f9872aec3c7c8f27a34ac6228da38a86d729c78a6e6623e3f99acb4dcb38ceb0d8c9bbac433a569575511aca35349b19ca74dece558fe4b835a54c520d9a52af72b4cc405371cca514c955b57f4c57953a674b93c444dd6729d6f49c5ba5911474e31e34b295435bd2d4bcf5658a719c4f15c6b4ccb74a5274d858e7aa7a9671ca52d4bcf57d9d70f1461673ba54b532cb72248f759c612e6bcbc606af1f9c85191f8335cb1aa695c7d29444e39687491e459962fab73755c97306d720c9bd9c4de5ae3a59673c46753a7a32c9b38c7337d392557b1d639a9c971670e6a73068694d2e1f191725b9c64896aa18bead91e8c88b49c879fcdf3acfb29d5b11e8f9967d94e939e67a304a147ceb19c9b25c5ab5d4323ca749e5e2bc585292345557a849b1248f1e49eac23f8f24da3271ad48f96a4db04a74a91f4c5534fd2727a8fbed46142ac91254d5ba09471f1d54b2459b15 (by decide +kernel)) (br 85 (chk 9 2 3 2 6 24 0x0013a449accd11a50a7236a3e4a9da7da8633915489ea4ea02af0978ef0b25c5d154b54e409ecb4e53b19474e2669728a8672fc893348f2e4592552219d153c46b2754325cd74dd274fcfb4ac2ae8ca7e9d338eecb40a8c409ea94886999ac494b4b525c8f1aea35c9964f50b28d3a459061378ca748f2352a2459a3348f1c48122d42df0cb23d31465013ac4e4eb1f25d37455465093653b044e47742cf1234cd284ea4b8696290b4a96ae91c6789820e92fd1ab94b4d319cab9aea3a968f9c64ba74c10d71751a40916718eea185bf41c674a8695668be6b97e759a64b91e458ce37c953ec5f25c8b4e96a5c9820c1448e6419b451a546722cb5334ba37ce350d4b1245932cc522527404fb2fceb28c713a49528648a6e71a6651b348f1bec14684797e4e946551acc511e62906b50974e98a4064e2d8be7ea5433916a192e7e9be96a6e9fb3462ba50311 (by decide +kernel)) (br 148 (chk 9 3 2 3 5 24 0x2c296a7f19555233d4d73151f49ccd0c1c3d4e859365a94605385a32a7ac69d5f9aef1216a14cc5148d33633431b4b08e2669ea28c5f81c4753f97f0f28c40c64d7a69069d125e242d4252ddacb2568591ea3a4e9b996718b09428d2d53150e7a6b91932cc55194a669eadf0df335025092b1522b39071988df3c49d1ac7149d4755e7a1c6a13c59a5f91e9992a4fd4b4cd4335c38a541d495a5a85572c2cd49e162e62a8fbf49f9be3896a5c4952d47175adab0a869688ca3ea1aa2aaa6e4da56a535cbf5c46d1c4b512b78a3eb0a86a12e6169cba43f4df4e9c61a8a64191e49d154acfd26d0b4a8eb25d2720cfb254e337ce915d14c6b49cdf4dd155448f36ae4d312a3499ab54088fa864591e4bb34fb08b4dc8f78926a192ee934c4e87723c673159a69a5a788fb3c5464d8aecfd4b50dd28119647946951d275a4e5bd2b50ceb29d271dc9b5b9314dc936f9f63c49b338354a91f49d467952a6626c7720c7123c658e23991e9530e5f94e719be85a66a19ae7d8bf23d431e5335ca341379fba475a16298ce5391e71b351f19b274e5434b533349433eca31055b3a4f126ca747d274ccf21469ba863f94e9992e939e52aa531c44958b755e3293a16ac95743d2b28dda7e89546545284812e4411a46d49dd2c1 (by decide +kernel)) (br 58 (chk 9 3 3 3 5 26 0x005348d5e5494cc895452745424cd6699414c5154e501758b67a9e26ba5687a4e4b9372f3ac7340912a0a3e45a86b0a62769ea3486a8aa72469393c572564c08c647aa2a1a6246a3e939c476ce53abf1ea8fa56cd2668aa021013c65a99a04ed4fd31a6a4e628f14c52723d370bf52e5aa1a665c62a93a7e4bc2c3b14b50d155f86b23e3e44bac49d3f52e16fb4ae5e46501294975552747c1e3715063299a4f2b3ee72a305b9ae4f244cd216f124678a6295baca3ce6327d9013ae3e334f18e8f52fc3897e8d224953ee1e1e28eabd428aa4ecb20212536a596a5b9d6791c4cb1ac8b2448d53c8f254ed879ae38d2f5446b4c49125e713d4cb26c494e48d3163a668a128c95334b98a86598a398ce6b11ea19ae2d91a6598aa326c26d1d3c572478ae2c946659e49720c9533632df23e3b8892929c8a3b8a62ed8e87723ccb15e99a8c957a89ba56a6a8ecaab68fa0441225418c92e6b91f4dd4b5c5338ab0442c6d1fc6722cb55c4c137e02172f13053950d754b4bf28c78a865ca728f943718e88d314789233f25471304811e248cb5418cba46092b9391ea186fa94b723c674bca4a629b5e4e31712056142f2abca84713061e8a9ae24e95a870b8f97efd (by decide +kernel)) (chk 9 5 2 2 5 26 0x009b92f0f28cc53ece942cb923cdf304448b23899a488951c48f2fceb2e4d285c648fc9c1f6f14e92a989427a982ed1227aa5a9c927464b73ad333ede22547919ce980a94489163c81c57e3ca74b513a488aa218f21aa5a47a54c134819caa7da72aeae4e92445f9d2c52546fb051a42d3347d373ec5553796a8623dd671adf4b49c658ce47a022c9a644ade8fd9cfd4cd4328ccb47d7f51d73958ce4d94e479aeada3244a6e7da7f3d27e9ea027da6e8fa86e95284198a3394e46a94bf274b5082398ee9523229a3c3a5511765687ade33ab65f94e99a3e5aa4e79266158d629a4e3c8ba8f94e9166c441726d4495e399be2c92a668cd4885922471584a735d43244953d53147c4ac2cfb216cb4543c96a4aa84ba9468ab04e976822c975f8f29d1b4e912e3b9063cb343cad4350a63893a4894e3c91e95348913c4fb1611ace995a5e3c4a319d374cc419dc18a5ee326cf24a89a1ac4719ccb1e4166567da627729c33ccd2216ef1574691644d32d33404e3255434f4e944c4438d3350ceb28c9132c8f224d74fe229889735ca74ddd29c9eb1d1e27488323ccb759c71909151ab650996419169e9d24491e7ec7d4b71 (by decide +kernel)))))))) (br 130 (chk 9 6 3 4 6 23 0x00a107f47cd72fd2f43464749f6888da9bb043a55e5cac64b8be4454141a9225c7919d676057b58542183a5ba4ee5fadc4456e9b9429ea328fb2c2549d215ae7da229b98a25d6e5f99aa329c5ba6c504c16ba3e4c92a88d2c671bd232fd4650865d8d2308e91adc9150d5e114c11dc991b4575253f2dc83284af2fd2e8394efd4044458383a9291888a9280a52a0a727f5383690a4e9435f94e1dd4b9c87717c6b2767f115151d52501172839231b49d53b042392e468af4f56391a72a15b879947394253f045525724e99a64ab680adce9095b3b0474b2c4fd6e849063ca8a799412453f4a48344539a1a9e32eb1073046b1de828484b97f431dd4f56d633057352d6e425fa538b716e4dbcd09514a709b1ad732fd6f438e81e6839828b4b99a4c90a4a94e55d0ca315d4a54a369926094bc3ab6b74dc2748d244953cc997194ec526e222f77141c2beee5bd0d5b2ad75304a726d379cccc0d63189cbaf2e299fc9b526869989e4595e39a524b84be86a7c04b91cc7953555424854a46d0cb20d0a57a664dac6498d6a10da9491ac10fe3587f53ac6499825cc456e29499628b399c452747325dfb0f09161612aea024e92aa6a7279a8a6056740632838426b264aa66d465455363a23eb799a4890a52adab0afeb9aa6534dd0f56c9559c66ab664922b19b509888cd20c994454d47c6f1dcfb3049d23ecb922529f47513a6594684a72889d22e8ce5b93941d4d3f501444b7244c14ceba5930ec6ac2bda7eae8a14cd6d2fec67ea3e0ac5319d39444fd2dd3a669d66d2224890a4b9e69fa6683a3e4259758d335bd825fa024e91f58c9151a568327 (by decide +kernel)) (br 136 (br 74 (chk 8 5 2 2 5 24 0x00eb29c8c9fa4da1669304c9294e925a2345741df65f94b182668e25a93a2bd4496c65d63ae1e999fa1a4712745d718412446b2247f4cd291f4791013c8de358fa2799a1e8fe44a8c730831fc8925e9a495284b4a63cba50f3acbf59e4e5398c5a9fa71936538be758af1ac9e25a866b88e838da2f8d6468fa42d449b314e342ca77d8a72bc4713d2737e1e15c8538d7e3eceb41a6493ab69f8d651a96506de6ba6e10b27538733ad1f505431fc6b28c52cdc9d668af4cc5729dc62f85f4b9f64dbcc999334fcee4682e8d64c9dc8950d5e35c8d6f93a274c952ccd46477266c52342e8e2fd4b8f325c779394eab (by decide +kernel)) (br 82 (chk 9 3 2 3 4 30 0x03acfd2623badd4719dbe39ab685a3249a3e448be3594e839e4d74dc533ecf12143ba0e8591a2f912338fe5ba6e8f9ae2e29cd9df6a30b71fc671ac9322d1f7595e29a6e789be518f10d4b74cc491745341ca728d8acd16356de26ba868596ee9151a58de33a6e87aaac0acab6c9c359463e912488cd3f5163990a32eb7214e342d1f10ca74ccd741c6728cfb0cd5eca385ab6a594ea3a3e3590a4e9c67d94d0fae84b90a59196238862f8ee4bc762b9126b8e68394e7884b9dca7338f14d90a790fe809acfb19635a0e9b8be998766b8c57d85f4ba8c0ef4b78a865ba6e84a629e8e6e90354188e4b85ba0ca71fcf22994616522465432dcf142b36e26309d2bc8b5b955262a192e358f150eaa37c85a6d2c7e96e5390665ada42cf4f21e48d3c4971dc851e27e96e2f8b71fc6b316964294533518a19be8396e8329c5f1aca319d7343cf14cd37022dc5fa8493a5192e46a9ac56684da7ef14f4b774ca45c8d2128aa2e912488b21e86b1cce347d5b4cca7267373ec85047448ee224fe3994e7d84f35d2cf2204d725d4b3ed4629829a7a4ba6f3f7481a516758f23f8922995e8319c9d37d37196358fec5668cd52e4ef3 (by decide +kernel)) (chk 9 3 2 2 5 23 0x09907d2dd3d43cab5f9f64194e3f8a69d474911b44fceb43cdf1e4b72c9e64c9020b27e9446328d2714cab584f3206cacd26c3cb04e914e55ac65c93ab38e684a6610a0ce4291a692046b78a6296acaa72de1eab4a54d32481264cd3f491274451f48343cb74cce30b2bf4b85d25c8d2052d43c4e9d3293cc424992052d3fa1e3192e9f90a4bd3a4daddbe37c7719c8306d46ba4971743a6e2891d23593aab49c36a5af313a35b355e3249d12e99334bf3c4849727e9225f9e210b51424fd3249d2dc91b899a5951b144b46d3e90f37c5f33527214733c8e25593a13a38914c51f57e1062f8ee7924d27144ab3147d2e8831e41348543c973345f274f1419ae25d0f62a7243c7f4d8428d22f93a8335c15dd29bae9146d4c8a335c47314cd43c7918a5b916a18f27dac6559264ea1638a0c216524c94650d1949dd696afd02b5 (by decide +kernel)))) (br 142 (chk 9 5 2 3 4 24 0x0459824daea3b99652922a394e9b9565092f4b17e65b8ccd1432dc9126cb9b2a329b93262a82284d747d67a1afe97a8250a6e3ba32752865ba949b51ca196ec5a595ee90eaa689bd4c6b7994e4d9320ed25d125a9724cd2cf542d671ccc55199638d7e286a0acb4b26d192bca174a0e535375957550d6751c5532d3f41caf284a742d9b2d0b3a8ea332e969f8f31aeb388e41d2c8d3d46758cbf32ea25093627eb8a95d28594ef1132489360eae9608a0d55515c89924549234856287f2dc9b2e410a81316e2a89d547125295285ad2d4542c9b234e914b40a947a9ac99788f51b4409064c936b5524cd3244d8eac13a4448e2282e940b141fd0b3369aba936338e662a965adf1824c99a359e6468da5f9425a96751c5197f2d4bd3f3052352e864bc9799aa096a6fa8a799836732d438c8a58c11dd42458fe5199a751e69494666a9a4ca14358c6458e64ba943aad45a91a448aa45a5a358eabf5b89ebcd3f32d073346d2fc993054eeb1e6579326f92253b0e0a54badd373c4a761c26cb76f9517994e0d75b982bf9bf71a1d2cf28598a10284a9aa08a2608e6989e2d71dd0b315460a12ad431d69b013c50b29d9a5fccc758992456540455668851ac75509720eaa325c9911c592848526ca71b5822b6c0a0ea1ade84ad6a09d4af749191015bab6a2a7e5c95e42ba4a1628508baf3534f14f50740453491a4a327891fa0ba509529091e485264673045195c7f3156b27 (by decide +kernel)) (br 148 (chk 9 4 3 3 5 31 0x008c8c551ade97b7c5519a515d249b0ab892f5accb85ab2839e642adb3f29d3d1c6c099a78a0e1e29792e98a866b9367aa949532471274c12e43a56e978ee519825c996a1c2c41ac70729e7e1bc8358ebaa6ac24d91650a946b50cab275850d6a31c4b95243d572559964d9164296e41a8a7499b190e95bc8dbe9e8335eb07305494f63efd2fc16ee9a29723a98297a0eeb11f5de8a97ad2b8aca18a9d2e4518d2298923993a4ba94a7254cd7e852d744298a8110a791c5491163cd14a7789834b0a759e869ba0e2966ba0ea3a83435ae3e8590b6f8df66963102b28a34bd4335e8291b0aa5b7cc12fd477e94b58d595ae7b0904aa3e5faaaac96f6350e4675a7f3920e41cdf66ade6b8ce147075fa12b09825bccc19aa5214972fcb9254991c5fa2fc950fe4a9d68c98aa7659da197376f91916a508fe53bb4993344dbf4c55b85abb5193f5830f (by decide +kernel)) (chk 9 4 2 2 5 25 0x0096abd5b3b50107acb5555653da6aa6a3a5e5fa46799827d9d6a08e90f396a72b7a865abacf541c4b60e3b98a5397ea5cccb72b327809db1f4fc60d019391664aca99ab27a9da9f951284e33ec8b25ccd24666932f12fd59146ed3d53396c2c4f56e609f65c8992954d50d4f5dd679888d2755d27a9696e4693a2a99aae9966fb25270cb25cb7a69f693a94b58098a2169398b4d788509be52dc49393361d4f5ad51989393d4cd1c4af4c9929692725c714a9034d305fa76c3c7ea3e939be998e93f49b2843a43d144412feaaa2a147489a318fe4da4eb502521491274cd4bc5d3f4df18e929987a20b147e9469795e9985718cc126c69104831fdbe954c8913045ba3e6ba6e839f653a1e96a64af2ad2728afd6486f8e67d93a9b89e3590a8f9924d99a87dc54a43cdf30498aaa87a6e6fa16c0adaa8ac23a48341c74c7c9b43c95b89d53d26e459468fa4e99aad2f76c245191257982669727498a4e5ea15ec142469334a71652a1d24aaa23192266bf4788c587f60d1f35a8e65a02a35049729c9ba58579463e9162f93641ad2ca94b5043ba46a253bf50b15e45bc67ea59d27995e399063392e2c9dd43124e3214a732c1e69639946669d28088e4baddd6244794c49b92e53255678789bba4f125d4993d354a388c5294a32fd273f4f53047116e5197e75844a8d0f29c7d1d6bf3047197e41912348fa668e242a4e6fa569a63085255be7a98aab6487a96a4297e938f35d18b208e26fa55490d725d462d5be53a1e5356f7116e2d4cb2dd31978b55f8d72247d1aca5524cb2fc3e8d696bc4449233949d4612ea34a9d45d4f127f395186ba8c971cc8b1fc676faac759499c94ea192a16b4b255434c65aa0a3e1e4a35264ef3262528fa46ba5db19 (by decide +kernel))))))) (br 111 (chk 9 6 2 3 7 26 0x028650aa29751d0b4cd6749d1b554d726225cf316457204a38c942ed07f2152e85a4e3c9363eadeaa89b7999f112220f8771fc7142d362ba46879ce994d902af906262d787a6ec491a3e94691a0ea0a262c94226c45a8283c4c732844e4ea419232339cb7a8297216b3a4e2a996508ae488e645c3cf37e84d4c51e56196845cd5074de73131cc4c936b7a163dace67a7293c3c4b86e96aa23d8beb3d341fd16938a6398af1b8084ba82899432d7684d9462ea5a9ea1e71d7cfd124748b2a889241a022e9fa750c232946648f2992849784810c5731a669b8be1da16679123d932799aea34884a879c62e8f6398b28391a419ce2b8fa7e89285a2caa8de67927799d6b7a1e3ce8e71824a2c6f49c5318d061e61fcb489205ae488e67f175aa9d298a7e46a0e4cc434d8a3ade2b9064598cf37ea16184912044962a129788a948893683a4e2cb046b0b5245513b8e93791a3a83291c711b461304553cc7b1bd1b1ead73f9ce264f53f4ed57ca0a8a9ac650b2230f48c8c932e750c7ea862b8beafc1d1644ca0bf42db5579aa26bc44ed1d2a19db193ad074bac450c6b9aa6225a9b9dc5739c9720cc52342bc6e02505234cc5739d47535fa93846cc63ad061251d411f55133c9aaca73ac4798c90724e1da6e468ba7e98a77107748b2b7aaa799cc83d1c124c67e8e2239623491a679e69712e11c43174573ba0e8b39c34aaa589ce398f24c9ac2673f56d8751cf31cc473acd2b792e45aa20c6c55285d2959eaa86b8391a8388abc38c812c4751c51b14c432bccf93946459362f93346d2d3f46b1cca17389c9367ea5a408e2989d3111cd2e918ed42c99936a8a1697a7e84c44f50f640bf5aeab (by decide +kernel)) (br 75 (br 126 (chk 8 3 2 2 5 21 0x00373a50b4cd0722ca11f4612bcf34f50f27252ac29887ad0cc12bc7187a4e4bd43859e68fcd48ca5a9392d85adf414249d052ba666b695e9fa6a9ea722961e84ca44d5310ba629148d53922419ae17d3f52c8d175561ed4a859555747d97947110f6519161f4ea4d91a55a824e8d252c1420c474e8f3164691cc7b47ca11dc509d447389194a5ea748b78fd551745349e164fd274b53983ac453a9a4ea163195ebf (by decide +kernel)) (chk 9 5 3 4 6 29 0x0038a5a40a0e4e99228cfb504a714b272d5e65653560c04b13b48398a389d25188d50582429635fd451f4692ad5b52d434f4b1294795b64f054a49a93662abeb09da74a7e1f4e326aa8a529b916a08b2259ae6290623ba56d4f52d2dea2a7a80aeab9a7ea3a72969ea50c1e671329aa1a0e7aa7e286530b2732f0a6b24a52447d96a7e82a824b4b52ad432bc8322d0b1edd24d5272c5053a529608b0aca38bb53550c5329cbdb0e9ba8aa58be53bac9b38c76a62b0aca7190ab69d327505e697c6452d1975a7e768ea3ac50c9cb526c755860e5794342d4926d5f325194b582558b28eaed14b554bd452c68ca8aa19066b936a4c15d3091c67a8b1989ae7d96a508fa94a12aa830ce52982c3c1bc7322cb1414b26b96a858ae4895e468962bb347f3ad0b4255535c8b17c9b2d483414a8916b17494e71992878690c667a9ab51e48322c489ae4d8ee4e916ab4141a6c6c94288395e6311c8d26c7f609635ed7552ceb1754a2d51915cc5164cf10d093a45394a4d6523e8b5315072169a938eb488e258956678b174d4446a3262a4e5f8feac8e24e9621c4fb55556e326a75c144e8aea58c68b0e22aaa724483294c61f9628299f0f35cf64a4409d32d12c8d16a52bad272ac9a8e240a5b3333d053254616daaa8689a6e518fa6ba62b5ab32d5d49b0712c5052ad29294792bd4b20ca7a1a62c3aea2347126c4735e6a9bccc3347f96cfc4b60e41adaa0a6a2adc69893727465e711 (by decide +kernel))) (br 87 (br 147 (chk 8 3 2 2 5 18 0x00e9519e6a3abe4eab7355051b4f5615950f14d98a9287a7283a82fd4243596267956519e63c8e3192028fa86a0a9a8c8d684922504528f2389fab6aab1f4243b9223e85e2390739509071dd0147c8332c6b465814d4a0d65092fcea87c14748e91c6748e32d4a7274713194cbf41567a692d43ce72fd355bd1b32d075553219a834dd9e1bd052654613a37d9d3350d47534534b4cd2aa71d2d4128de639c7720d5711 (by decide +kernel)) (chk 9 4 2 2 6 27 0x046ce928cb11c696758de509facb4fd334050924cbf156318910fe94a127e9d45d5187eac630a9a629d48d65909398969fb114250674a2c55174c115ccb3aca30ecbf1bd391fd293ecfd1cc47dd2838d87db02a5c6ceb56475aba7e99aacd545d505e629699d3513133544a3228de1bcbf2453f3ace255c45411358da5a60aa265ad6418baa4a8297a62f511166bf451982948d258a22748e29797e3e8bb194268e7743c2e8d24886f265011e4a53ccfe1431b4cd314b55143d01628b11cc5920ac13cca38c86b28ca108dd7de65561e5197e918d6737e8eb264f328c519bc7d24d1a4e8fb3d48d24c6b28d011dd9a84a9c14d5653282abb014a61ea2a7e898ae3ba5a51a66b593f4b497a7282b0581514cd8ca826293d5161229aaca730f3d52d07362c24914654165884a5aa0a0a66c64734a5d20870f0fa488966295634ab2b68c187b02468ee5652d84a334b19646a33394cc4b5d284a32b6a729a99687932cd88cdc88962245012360a94a1e43d334b41c48d80c4487c6c8b5153266811c6b4fe22fb4cd197489994e96a8a8d97e730ea5f94a5594ea0b345397e5d245fa58d3f4cd06e71268d8c64c8ea8f9d6459ea80ae64cc6322c2ea029499a84a0ca723675ae6aa8754a5375061351468b09d275c1480cb484aaa96a8248a0b1162a46294b10e9a0a4638a72ae98329091748eb0514acd265fb07 (by decide +kernel))) (br 63 (chk 9 5 2 2 4 25 0x01134446bbf50b50c14a7e902f558473215295adae8ca0297888a0a35916b58e699275191263e8e6968e24ea52fd334c1215ce76c3c969435449141541444e9124b50cb29a1a8a9aaaa968de264f3154e91bc33528571bc7b3b56a7ea6dae299261929919479594e9204912c4b57387739873a6d0a41a031b4243cd4a9b9da4e8f641519404711ecb543cfd1ad377390a8499660c9c93826240a94c1199324c505504ed5d52d4d547205f71b44d3748ca59829b9263c9fb090e6848e2acababa992b6a0a9bc447aa15ae66a8c588d641a4e42a86eb0b1315273ad754b6227a87e2528ca4e2ca3e3eb24eb3f4b14446d41479234613159629a32511534e67aa1e3098c30ca4b13ac199623dc147960846cc6c94a5234d52d4e48d9f697a629cab23ca823087e46a52f524eed2ba4ea5b113ad053f5460cca31e48d38cc547c3d798f332c7b4a46d4e4534147d9ce60a721b4538d8823e8ba1f996939e6473ac409e48d11b809fa9c91a65a4e799461fa7e4c48d1e622a0a0a8fa524b543849c61e5d6614c85d274769026f2650a1116494a7e9ed3f32c88a64852459aa7 (by decide +kernel)) (br 81 (chk 8 4 3 3 6 23 0x0032c4b5014450b4dc53838d6a5840a226f93a95232ace2808aa30916668be37ade9ca6a26a718891a489353aa0a8c901465554f50593883a522aaaa468e68591993b25511f505185da9bafcfd0f3185824289f90a7ea860a1e89490a6f2fcc11749aa0e42a12a118502285270ba4da7231a4f014fd094c89d4b45f54509175da0f631c6d334e52341c6f4143cd2d628aa198be37a72999cc84abeb08aa96a3276a72a6a0a88c9d9228449092408de611947b4682354d80a12889ec9321473244fd2659aa706152d6361ca11f4a74c6361f6a1863234712ad439495396c6dea6281f0ba3d899a5273214815354b55c6d077e94b272c0a9eb18b79fa62d0e96389571b24d5982a6e918a5a669f8a71e51a4990a5f1dcc53f6124d48d3141dcae538f24093627956468c59fa0afb4dcfd8897ed7 (by decide +kernel)) (chk 9 4 3 3 6 22 0x00bf424913cc6b10ca50f3305314a51f8caa2838856299a4c9191823dc14772646e46a9c4c98c711051d4de4c9561fa96a124289da196f62a0a46aadae08ecb2147b2ad7e0cb3cf0f1948d114e4b79ea799324156f50d317e97e84a0210518e3e42956374c5438c8b38dd927d87b124992223c9224c9fa50a12852945f9425d62c6c62a026488ca62649ecfb564c54e9222e90aa6a22c54e463324f540559414474d532589db0f0c662a0a0d2489da8ca0e50ce5094e8923150a58888a32a4942551f62cf11465e6c1a9a630f222c15821f6472143738ca54f5354c89916788adaaea82a4a3252bccbf2c50958dfb2753a167333c9b135415191e71b48cb5404ee42a16a1838e6c3a6bf1b2153748e0e878991d69b8ee8cac5093348518cab52c839631b26d0b43d7e609fa2227eccd3526d1920f3f1fb4b14a588ab3891a60ac6498de6493a428a5a0a4e90a4f0dd31324935f8c64d96b1b43dce0e6528c26587d50c577a855d0c9b8297f1b0cb2d5ea76c3ca5a8ea4a3e79a7aaca8283cb425343236365fabe87c244691b43c7d50c49114879854144d4a5fbf4558b52349b8d9969ba7e8490aa197e39dfa87927113045fc2dae8b (by decide +kernel))))))))))))))))

end OMA.W315R1H2R1H3R1H1R1H2R1H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 :=
  OMA.W315R1H2R1H3R1H1R1H2R1H1.closed_to_case OMA.W315R1H2R1H3R1H1R1H2R1H1.closed_root
