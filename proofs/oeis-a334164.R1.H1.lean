import OMAReductions.R_oeis_a334164_R1

-- Step oeis-a334164.R1.H1: hypothesis H1 of reduction oeis-a334164.R1
-- Credit: @elisemory

namespace A334164H1

open Finset OMA.S_oeis_a334164

/-! ### Part 1: Core automaton lemmas, D_6 symmetry, outer-shell Pascal mod 2, and a(2^n + 1) = 2 -/

def hexNorm (p : Site) : ℕ :=
  max (max p.1.natAbs p.2.natAbs) (p.1 + p.2).natAbs

lemma mem_neighbors_iff (p q : Site) :
    q ∈ neighbors p ↔
      q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨
      q = (p.1, p.2 - 1) ∨ q = (p.1 + 1, p.2 - 1) ∨ q = (p.1 - 1, p.2 + 1) := by
  simp [neighbors]

lemma neighbors_symm {p q : Site} : q ∈ neighbors p ↔ p ∈ neighbors q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [mem_neighbors_iff, Prod.mk.injEq]
  omega

lemma not_mem_neighbors_self (p : Site) : p ∉ neighbors p := by
  rcases p with ⟨x, y⟩
  simp only [mem_neighbors_iff, Prod.mk.injEq]
  omega

lemma mem_next_iff (S : Finset Site) (p : Site) :
    p ∈ next S ↔ p ∈ S ∨ (neighbors p ∩ S).card = 1 := by
  unfold next
  simp only [mem_union, mem_filter, mem_biUnion]
  constructor
  · rintro (h | ⟨_, hcard⟩)
    · exact Or.inl h
    · exact Or.inr hcard
  · rintro (h | hcard)
    · exact Or.inl h
    · right
      refine ⟨?_, hcard⟩
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors p ∩ S).card)
      rw [mem_inter] at hq
      exact ⟨q, hq.2, neighbors_symm.mp hq.1⟩

lemma onAfter_succ (t : ℕ) : onAfter (t + 1) = next (onAfter t) := rfl

lemma onAfter_subset_succ (t : ℕ) : onAfter t ⊆ onAfter (t + 1) := by
  intro p hp
  rw [onAfter_succ, mem_next_iff]
  exact Or.inl hp

lemma onAfter_mono {s t : ℕ} (hst : s ≤ t) : onAfter s ⊆ onAfter t := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    subst this; exact Subset.rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact Subset.rfl
    · exact (ih (by omega)).trans (onAfter_subset_succ t)

lemma blocked_forever {p : Site} {t : ℕ}
    (hoff : p ∉ onAfter t) (htwo : 2 ≤ (neighbors p ∩ onAfter t).card) :
    ∀ u : ℕ, t ≤ u → p ∉ onAfter u := by
  intro u hu
  induction u with
  | zero =>
    have : t = 0 := by omega
    subst this; exact hoff
  | succ u ih =>
    rcases Nat.eq_or_lt_of_le hu with rfl | hlt
    · exact hoff
    · have hle : t ≤ u := by omega
      have hsub : neighbors p ∩ onAfter t ⊆ neighbors p ∩ onAfter u := fun q hq =>
        mem_inter.mpr ⟨(mem_inter.mp hq).1, onAfter_mono hle (mem_inter.mp hq).2⟩
      have hcard : 2 ≤ (neighbors p ∩ onAfter u).card := htwo.trans (card_le_card hsub)
      rw [onAfter_succ, mem_next_iff]
      rintro (h | h1)
      · exact ih hle h
      · omega

lemma hexNorm_neighbor_le {p q : Site} (hq : q ∈ neighbors p) :
    hexNorm q ≤ hexNorm p + 1 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [mem_neighbors_iff, Prod.mk.injEq] at hq
  unfold hexNorm
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

lemma hexNorm_le_of_mem {t : ℕ} {p : Site} (hp : p ∈ onAfter t) : hexNorm p ≤ t := by
  induction t generalizing p with
  | zero =>
    simp only [onAfter, mem_singleton] at hp
    subst hp
    decide
  | succ t ih =>
    rw [onAfter_succ, mem_next_iff] at hp
    rcases hp with h | hcard
    · exact (ih h).trans (Nat.le_succ t)
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors p ∩ onAfter t).card)
      rw [mem_inter] at hq
      have hqp : p ∈ neighbors q := neighbors_symm.mp hq.1
      exact (hexNorm_neighbor_le hqp).trans (Nat.add_le_add_right (ih hq.2) 1)

lemma not_mem_of_lt_hexNorm {t : ℕ} {p : Site} (h : t < hexNorm p) : p ∉ onAfter t :=
  fun hp => by have := hexNorm_le_of_mem hp; omega

lemma mem_onAfter_equiv (e : Site ≃ Site) (h0 : e (0, 0) = (0, 0))
    (hnb : ∀ p q, q ∈ neighbors p ↔ e q ∈ neighbors (e p)) :
    ∀ t p, e p ∈ onAfter t ↔ p ∈ onAfter t := by
  intro t
  induction t with
  | zero =>
    intro p
    simp only [onAfter, mem_singleton]
    constructor
    · intro h; exact e.injective (h.trans h0.symm)
    · intro h; rw [h, h0]
  | succ t ih =>
    intro p
    rw [onAfter_succ, mem_next_iff, mem_next_iff, ih p]
    have hcard : (neighbors (e p) ∩ onAfter t).card = (neighbors p ∩ onAfter t).card := by
      refine Finset.card_bij (fun q _ => e.symm q) ?_ ?_ ?_
      · intro q hq
        rw [mem_inter] at hq ⊢
        refine ⟨(hnb p (e.symm q)).mpr (by simpa using hq.1), (ih (e.symm q)).mp (by simpa using hq.2)⟩
      · intro q₁ _ q₂ _ h
        exact e.symm.injective h
      · intro q hq
        rw [mem_inter] at hq
        refine ⟨e q, mem_inter.mpr ⟨(hnb p q).mp hq.1, (ih q).mpr hq.2⟩, e.symm_apply_apply q⟩
    rw [hcard]

def swapEquiv : Site ≃ Site where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

def reflYEquiv : Site ≃ Site where
  toFun p := (-p.1, p.1 + p.2)
  invFun p := (-p.1, p.1 + p.2)
  left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega

lemma mem_onAfter_swap (t : ℕ) (x y : ℤ) :
    (y, x) ∈ onAfter t ↔ (x, y) ∈ onAfter t := by
  simpa [swapEquiv] using mem_onAfter_equiv swapEquiv rfl (by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [swapEquiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
    omega) t (x, y)

lemma mem_onAfter_reflY (t : ℕ) (x y : ℤ) :
    (-x, x + y) ∈ onAfter t ↔ (x, y) ∈ onAfter t := by
  simpa [reflYEquiv] using mem_onAfter_equiv reflYEquiv (by simp [reflYEquiv]) (by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [reflYEquiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
    omega) t (x, y)

lemma card_neighbors_inter_eq_sum (p : Site) (S : Finset Site) :
    (neighbors p ∩ S).card =
      (if (p.1 + 1, p.2) ∈ S then 1 else 0) +
      (if (p.1 - 1, p.2) ∈ S then 1 else 0) +
      (if (p.1, p.2 + 1) ∈ S then 1 else 0) +
      (if (p.1, p.2 - 1) ∈ S then 1 else 0) +
      (if (p.1 + 1, p.2 - 1) ∈ S then 1 else 0) +
      (if (p.1 - 1, p.2 + 1) ∈ S then 1 else 0) := by
  rcases p with ⟨x, y⟩
  have h1 : (x + 1, y) ∉ ({(x - 1, y), (x, y + 1), (x, y - 1), (x + 1, y - 1), (x - 1, y + 1)} : Finset Site) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  have h2 : (x - 1, y) ∉ ({(x, y + 1), (x, y - 1), (x + 1, y - 1), (x - 1, y + 1)} : Finset Site) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  have h3 : (x, y + 1) ∉ ({(x, y - 1), (x + 1, y - 1), (x - 1, y + 1)} : Finset Site) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  have h4 : (x, y - 1) ∉ ({(x + 1, y - 1), (x - 1, y + 1)} : Finset Site) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  have h5 : (x + 1, y - 1) ∉ ({(x - 1, y + 1)} : Finset Site) := by
    simp only [mem_singleton, Prod.mk.injEq]; omega
  have hfeq : neighbors (x, y) ∩ S = (neighbors (x, y)).filter (· ∈ S) := by
    ext q; simp
  rw [hfeq, Finset.card_filter]
  unfold neighbors
  simp only [sum_insert h1, sum_insert h2, sum_insert h3, sum_insert h4, sum_insert h5, sum_singleton]
  ring

lemma outer_shell_pascal :
    ∀ t x : ℕ, x ≤ t → (((x : ℤ), (t : ℤ) - (x : ℤ)) ∈ onAfter t ↔ Odd (t.choose x)) := by
  intro t
  induction t with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [onAfter]
  | succ t ih =>
    intro x hx
    have hoff : ((x : ℤ), ((t + 1 : ℕ) : ℤ) - (x : ℤ)) ∉ onAfter t :=
      not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
    rw [onAfter_succ, mem_next_iff, or_iff_right hoff, card_neighbors_inter_eq_sum]
    have hnb1 : ((x : ℤ) + 1, ((t + 1 : ℕ) : ℤ) - (x : ℤ)) ∉ onAfter t :=
      not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
    have hnb3 : ((x : ℤ), ((t + 1 : ℕ) : ℤ) - (x : ℤ) + 1) ∉ onAfter t :=
      not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
    have hnb5 : ((x : ℤ) + 1, ((t + 1 : ℕ) : ℤ) - (x : ℤ) - 1) ∉ onAfter t :=
      not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
    have hnb6 : ((x : ℤ) - 1, ((t + 1 : ℕ) : ℤ) - (x : ℤ) + 1) ∉ onAfter t :=
      not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
    simp only [hnb1, hnb3, hnb5, hnb6, ↓reduceIte, zero_add, add_zero]
    by_cases hx0 : x = 0
    · subst hx0
      have hL : ((0 : ℤ) - 1, ((t + 1 : ℕ) : ℤ) - 0) ∉ onAfter t :=
        not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
      have hR : ((0 : ℤ), ((t + 1 : ℕ) : ℤ) - 0 - 1) ∈ onAfter t := by
        have := (ih 0 (Nat.zero_le t)).mpr (by simp)
        convert this using 2 <;> omega
      simp only [Nat.cast_zero]
      rw [if_neg hL, if_pos hR]
      simp
    · by_cases hxt : x = t + 1
      · subst hxt
        have hR : (((t + 1 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1) ∉ onAfter t :=
          not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
        have hL : (((t + 1 : ℕ) : ℤ) - 1, ((t + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)) ∈ onAfter t := by
          have := (ih t le_rfl).mpr (by simp)
          convert this using 2 <;> omega
        rw [if_pos hL, if_neg hR]
        simp
      · have hL : ((x : ℤ) - 1, ((t + 1 : ℕ) : ℤ) - (x : ℤ)) ∈ onAfter t ↔ Odd (t.choose (x - 1)) := by
          have := ih (x - 1) (by omega)
          convert this using 3 <;> omega
        have hR : ((x : ℤ), ((t + 1 : ℕ) : ℤ) - (x : ℤ) - 1) ∈ onAfter t ↔ Odd (t.choose x) := by
          have := ih x (by omega)
          convert this using 3; omega
        have hchoose : (t + 1).choose x = t.choose (x - 1) + t.choose x := by
          obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
          rw [Nat.choose_succ_succ, Nat.add_sub_cancel]
        rw [hchoose, Nat.odd_add]
        by_cases ha : ((x : ℤ) - 1, ((t + 1 : ℕ) : ℤ) - (x : ℤ)) ∈ onAfter t <;>
          by_cases hb : ((x : ℤ), ((t + 1 : ℕ) : ℤ) - (x : ℤ) - 1) ∈ onAfter t <;>
          simp only [ha, hb, ↓reduceIte]
        · have h1 := hL.mp ha; have h2 := hR.mp hb
          simp [h1, Nat.not_even_iff_odd.mpr h2]
        · have h1 := hL.mp ha
          have h2 : Even (t.choose x) := Nat.not_odd_iff_even.mp (fun h => hb (hR.mpr h))
          simp [h1, h2]
        · have h1 : ¬ Odd (t.choose (x - 1)) := fun h => ha (hL.mpr h)
          have h2 := hR.mp hb
          simp [h1, Nat.not_even_iff_odd.mpr h2]
        · have h1 : ¬ Odd (t.choose (x - 1)) := fun h => ha (hL.mpr h)
          have h2 : Even (t.choose x) := Nat.not_odd_iff_even.mp (fun h => hb (hR.mpr h))
          simp [h1, h2]

lemma odd_choose_pow2_sub_one : ∀ k x : ℕ, x < 2 ^ k → Odd ((2 ^ k - 1).choose x) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this; simp
  | succ k ih =>
    intro x hx
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 ^ (k + 1) - 1) (k := x)
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [pow_succ]; omega
    have h1 : (1 : ℕ).choose (x % 2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> decide
    have h2 : ((2 ^ k - 1).choose (x / 2)) % 2 = 1 :=
      Nat.odd_iff.mp (ih (x / 2) (by rw [pow_succ] at hx; omega))
    rw [Nat.odd_iff]
    change (2 ^ (k + 1) - 1).choose x % 2 = _ at hluc
    rw [hmod, hdiv, h1, one_mul] at hluc
    omega

lemma full_shell_pow2 (k x : ℕ) (hx : x < 2 ^ k) :
    ((x : ℤ), ((2 ^ k - 1 : ℕ) : ℤ) - (x : ℤ)) ∈ onAfter (2 ^ k - 1) := by
  exact (outer_shell_pascal (2 ^ k - 1) x (by omega)).mpr (odd_choose_pow2_sub_one k x hx)

lemma corner_right_mem (k : ℕ) : (((2 ^ k : ℕ) : ℤ), (0 : ℤ)) ∈ onAfter (2 ^ k) := by
  have := (outer_shell_pascal (2 ^ k) (2 ^ k) le_rfl).mpr (by simp)
  simpa using this

lemma corner_top_mem (k : ℕ) : ((0 : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k) := by
  have := (outer_shell_pascal (2 ^ k) 0 (Nat.zero_le _)).mpr (by simp)
  simpa using this

lemma noncorner_blocked {k x : ℕ} (hk : 1 ≤ k) (hx0 : 0 < x) (hx : x < 2 ^ k) (t : ℕ) :
    ((x : ℤ), ((2 ^ k : ℕ) : ℤ) - (x : ℤ)) ∉ onAfter t := by
  have hB : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  by_cases ht : t < 2 ^ k - 1
  · exact not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
  · apply blocked_forever (t := 2 ^ k - 1)
    · exact not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
    · rw [card_neighbors_inter_eq_sum]
      have hL : ((x : ℤ) - 1, ((2 ^ k : ℕ) : ℤ) - (x : ℤ)) ∈ onAfter (2 ^ k - 1) := by
        have := full_shell_pow2 k (x - 1) (by omega)
        convert this using 2 <;> omega
      have hR : ((x : ℤ), ((2 ^ k : ℕ) : ℤ) - (x : ℤ) - 1) ∈ onAfter (2 ^ k - 1) := by
        have := full_shell_pow2 k x (by omega)
        convert this using 2; omega
      simp only [hL, hR, ↓reduceIte]
      omega
    · omega

lemma sampleGeneration_of_bounds {n k : ℕ} (hlo : 2 ^ k < n) (hhi : n ≤ 2 ^ (k + 1)) :
    sampleGeneration n = 2 ^ (k + 1) := by
  unfold sampleGeneration
  congr 1
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr hhi
  · by_contra! hlt
    have hle : Nat.clog 2 n ≤ k := by omega
    have := (Nat.clog_le_iff_le_pow (by decide)).mp hle
    omega

lemma sampleGeneration_pow2 (k : ℕ) : sampleGeneration (2 ^ k) = 2 ^ k := by
  unfold sampleGeneration
  rw [Nat.clog_pow 2 k (by decide)]

lemma a_pow2_add_one (n : ℕ) (hn : 1 ≤ n) : a (2 ^ n + 1) = 2 := by
  have hB : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hsg : sampleGeneration (2 ^ n + 1) = 2 ^ (n + 1) :=
    sampleGeneration_of_bounds (by omega) (by rw [pow_succ]; omega)
  unfold a
  rw [hsg]
  have hfilt : (Finset.range (2 ^ n + 1)).filter
      (fun x => rowSite (2 ^ n + 1) x ∈ onAfter (2 ^ (n + 1) - 1)) = {0, 2 ^ n} := by
    ext x
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, hmem⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · by_cases hxn : x = 2 ^ n
        · exact Or.inr hxn
        · exfalso
          have hnb := noncorner_blocked hn (x := x) (by omega) (by omega) (2 ^ (n + 1) - 1)
          have hsite : rowSite (2 ^ n + 1) x = ((x : ℤ), ((2 ^ n : ℕ) : ℤ) - (x : ℤ)) := by
            unfold rowSite; exact Prod.ext rfl (by simp only [Nat.cast_add, Nat.cast_one]; omega)
          rw [hsite] at hmem
          exact hnb hmem
    · rintro (rfl | rfl)
      · refine ⟨by omega, ?_⟩
        have hle : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; omega
        have hsite : rowSite (2 ^ n + 1) 0 = ((0 : ℤ), ((2 ^ n : ℕ) : ℤ)) := by
          unfold rowSite; exact Prod.ext (by omega) (by omega)
        rw [hsite]
        exact onAfter_mono hle (corner_top_mem n)
      · refine ⟨by omega, ?_⟩
        have hle : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; omega
        have hsite : rowSite (2 ^ n + 1) (2 ^ n) = (((2 ^ n : ℕ) : ℤ), (0 : ℤ)) := by
          unfold rowSite; exact Prod.ext rfl (by omega)
        rw [hsite]
        exact onAfter_mono hle (corner_right_mem n)
  rw [hfilt, Finset.card_pair (by omega)]

lemma a_pow2 (k : ℕ) : a (2 ^ k) = 2 ^ k := by
  unfold a
  rw [sampleGeneration_pow2]
  have hfilt : (Finset.range (2 ^ k)).filter
      (fun x => rowSite (2 ^ k) x ∈ onAfter (2 ^ k - 1)) = Finset.range (2 ^ k) := by
    rw [Finset.filter_eq_self]
    intro x hx
    rw [mem_range] at hx
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hsite : rowSite (2 ^ k) x = ((x : ℤ), ((2 ^ k - 1 : ℕ) : ℤ) - (x : ℤ)) := by
      unfold rowSite; exact Prod.ext rfl (by omega)
    rw [hsite]
    exact full_shell_pow2 k x hx
  rw [hfilt, Finset.card_range]

/-! ### Part 2: Middle-triangle delay and 120-degree cone sealing -/

lemma middle_delay {k : ℕ} (hk : 1 ≤ k) :
    ∀ r : ℕ, 2 ^ k ≤ r → ∀ x y : ℕ, x + y = r → 0 < x → x < 2 ^ k → 0 < y → y < 2 ^ k →
      ((x : ℤ), (y : ℤ)) ∉ onAfter r := by
  intro r
  induction r with
  | zero =>
    intro hr
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  | succ r ih =>
    intro hr x y hxy hx0 hxB hy0 hyB
    by_cases heq : r + 1 = 2 ^ k
    · have := noncorner_blocked hk hx0 hxB (r + 1)
      intro hm
      apply this
      convert hm using 2; omega
    · have hrB : 2 ^ k ≤ r := by omega
      have hoff : ((x : ℤ), (y : ℤ)) ∉ onAfter r :=
        not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
      rw [onAfter_succ, mem_next_iff, or_iff_right hoff, card_neighbors_inter_eq_sum]
      have hnb1 : ((x : ℤ) + 1, (y : ℤ)) ∉ onAfter r :=
        not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
      have hnb3 : ((x : ℤ), (y : ℤ) + 1) ∉ onAfter r :=
        not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
      have hnb5 : ((x : ℤ) + 1, (y : ℤ) - 1) ∉ onAfter r :=
        not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
      have hnb6 : ((x : ℤ) - 1, (y : ℤ) + 1) ∉ onAfter r :=
        not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
      have hx2 : 2 ≤ x := by omega
      have hy2 : 2 ≤ y := by omega
      have hnb2 : ((x : ℤ) - 1, (y : ℤ)) ∉ onAfter r := by
        have := ih hrB (x - 1) y (by omega) (by omega) (by omega) hy0 hyB
        convert this using 3; omega
      have hnb4 : ((x : ℤ), (y : ℤ) - 1) ∉ onAfter r := by
        have := ih hrB x (y - 1) (by omega) hx0 hxB (by omega) (by omega)
        convert this using 3; omega
      simp [hnb1, hnb2, hnb3, hnb4, hnb5, hnb6]

lemma cone_sealing_top {k : ℕ} (hk : 1 ≤ k) :
    ∀ s : ℕ, s < 2 ^ k → ∀ x y : ℤ, 0 ≤ y → 0 ≤ x + y →
      ((x, ((2 ^ k : ℕ) : ℤ) + y) ∈ onAfter (2 ^ k + s) ↔ (x, y) ∈ onAfter s) := by
  intro s
  induction s with
  | zero =>
    intro _ x y hy hxy
    simp only [Nat.add_zero, onAfter, mem_singleton]
    by_cases h0 : (x, y) = (0, 0)
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      simp only [add_zero, iff_true]
      exact corner_top_mem k
    · simp only [h0, iff_false]
      apply not_mem_of_lt_hexNorm
      unfold hexNorm
      have : x ≠ 0 ∨ y ≠ 0 := by by_contra! h; exact h0 (Prod.ext h.1 h.2)
      omega
  | succ s ih =>
    intro hs x y hy hxy
    have hsB : s < 2 ^ k := by omega
    have hih := ih hsB
    have hB2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hray : ∀ z : ℤ, 0 ≤ z →
        ((z, ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + (s + 1)) ↔ (z, (0 : ℤ)) ∈ onAfter (s + 1)) := by
      intro z hz
      rcases eq_or_lt_of_le hz with rfl | hzpos
      · have h1 : ((0 : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + (s + 1)) :=
          onAfter_mono (Nat.le_add_right _ _) (corner_top_mem k)
        have h2 : ((0 : ℤ), (0 : ℤ)) ∈ onAfter (s + 1) :=
          onAfter_mono (Nat.zero_le _) (by simp [onAfter])
        exact iff_of_true h1 h2
      · lift z to ℕ using hz
        by_cases hzs : z ≤ s
        · have hsm : ((z : ℤ), (0 : ℤ)) ∈ onAfter s := by
            have := (outer_shell_pascal z z le_rfl).mpr (by simp)
            exact onAfter_mono hzs (by simpa using this)
          have hbig : ((z : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + s) :=
            by simpa using (hih (z : ℤ) 0 le_rfl (by omega)).mpr hsm
          exact iff_of_true (onAfter_subset_succ _ hbig) (onAfter_subset_succ _ hsm)
        · by_cases hzeq : z = s + 1
          · subst hzeq
            have hsm : (((s + 1 : ℕ) : ℤ), (0 : ℤ)) ∈ onAfter (s + 1) := by
              have := (outer_shell_pascal (s + 1) (s + 1) le_rfl).mpr (by simp)
              simpa using this
            have hbig : (((s + 1 : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + (s + 1)) := by
              rw [show 2 ^ k + (s + 1) = (2 ^ k + s) + 1 by omega, onAfter_succ, mem_next_iff]
              right
              rw [card_neighbors_inter_eq_sum]
              have h1 : (((s + 1 : ℕ) : ℤ) + 1, ((2 ^ k : ℕ) : ℤ)) ∉ onAfter (2 ^ k + s) :=
                not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
              have h3 : (((s + 1 : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ) + 1) ∉ onAfter (2 ^ k + s) :=
                not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
              have h5 : (((s + 1 : ℕ) : ℤ) + 1, ((2 ^ k : ℕ) : ℤ) - 1) ∉ onAfter (2 ^ k + s) :=
                not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
              have h6 : (((s + 1 : ℕ) : ℤ) - 1, ((2 ^ k : ℕ) : ℤ) + 1) ∉ onAfter (2 ^ k + s) := by
                have := hih (s : ℤ) 1 (by omega) (by omega)
                have hno : ((s : ℤ), (1 : ℤ)) ∉ onAfter s :=
                  not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
                intro hm
                exact hno (this.mp (by convert hm using 2; omega))
              have h4 : (((s + 1 : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ) - 1) ∉ onAfter (2 ^ k + s) := by
                have := middle_delay hk (2 ^ k + s) (by omega) (s + 1) (2 ^ k - 1)
                  (by omega) (by omega) (by omega) (by omega) (by omega)
                convert this using 3; omega
              have h2 : (((s + 1 : ℕ) : ℤ) - 1, ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + s) := by
                have hprev : ((s : ℤ), (0 : ℤ)) ∈ onAfter s := by
                  have := (outer_shell_pascal s s le_rfl).mpr (by simp)
                  simpa using this
                have := (hih (s : ℤ) 0 le_rfl (by omega)).mpr hprev
                convert this using 2 <;> omega
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
            exact iff_of_true hbig hsm
          · have hno1 : ((z : ℤ), ((2 ^ k : ℕ) : ℤ)) ∉ onAfter (2 ^ k + (s + 1)) :=
              not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
            have hno2 : ((z : ℤ), (0 : ℤ)) ∉ onAfter (s + 1) :=
              not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
            exact iff_of_false hno1 hno2
    by_cases hy0 : y = 0
    · subst hy0
      simpa using hray x (by omega)
    · by_cases hxy0 : x + y = 0
      · have hx : x = -y := by omega
        subst hx
        have h1 : (-y, ((2 ^ k : ℕ) : ℤ) + y) ∈ onAfter (2 ^ k + (s + 1)) ↔
            (y, ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + (s + 1)) := by
          simpa [add_comm] using mem_onAfter_reflY (2 ^ k + (s + 1)) y ((2 ^ k : ℕ) : ℤ)
        have h2 : (-y, y) ∈ onAfter (s + 1) ↔ (y, (0 : ℤ)) ∈ onAfter (s + 1) := by
          simpa using mem_onAfter_reflY (s + 1) y 0
        rw [h1, h2, hray y hy]
      · -- Strict interior of the 120-degree cone: y >= 1 and x + y >= 1, so ALL 6 neighbors are in the cone!
        rw [show 2 ^ k + (s + 1) = (2 ^ k + s) + 1 by omega, onAfter_succ, onAfter_succ,
          mem_next_iff, mem_next_iff, hih x y hy hxy,
          card_neighbors_inter_eq_sum, card_neighbors_inter_eq_sum]
        have hc1 := hih (x + 1) y (by omega) (by omega)
        have hc2 := hih (x - 1) y (by omega) (by omega)
        have hc3 := hih x (y + 1) (by omega) (by omega)
        have hc4 := hih x (y - 1) (by omega) (by omega)
        have hc5 := hih (x + 1) (y - 1) (by omega) (by omega)
        have hc6 := hih (x - 1) (y + 1) (by omega) (by omega)
        have e3 : ((2 ^ k : ℕ) : ℤ) + y + 1 = ((2 ^ k : ℕ) : ℤ) + (y + 1) := by ring
        have e4 : ((2 ^ k : ℕ) : ℤ) + y - 1 = ((2 ^ k : ℕ) : ℤ) + (y - 1) := by ring
        simp only [e3, e4, hc1, hc2, hc3, hc4, hc5, hc6]

lemma cone_sealing_right {k : ℕ} (hk : 1 ≤ k) :
    ∀ s : ℕ, s < 2 ^ k → ∀ x y : ℤ, 0 ≤ x → 0 ≤ x + y →
      ((((2 ^ k : ℕ) : ℤ) + x, y) ∈ onAfter (2 ^ k + s) ↔ (x, y) ∈ onAfter s) := by
  intro s hs x y hx hxy
  rw [← mem_onAfter_swap, cone_sealing_top hk s hs y x hx (by omega), mem_onAfter_swap]

lemma axis_x_mem_iff (t x : ℕ) : ((x : ℤ), (0 : ℤ)) ∈ onAfter t ↔ x ≤ t := by
  constructor
  · intro h
    have := hexNorm_le_of_mem h
    unfold hexNorm at this
    omega
  · intro hx
    have := (outer_shell_pascal x x le_rfl).mpr (by simp)
    exact onAfter_mono hx (by simpa using this)

lemma axis_y_mem_iff (t y : ℕ) : ((0 : ℤ), (y : ℤ)) ∈ onAfter t ↔ y ≤ t := by
  rw [← mem_onAfter_swap]
  exact axis_x_mem_iff t y

lemma boundary_ray_top {k : ℕ} (hk : 1 ≤ k) {s x : ℕ} (hs : s < 2 ^ k) :
    ((x : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + s) ↔ x ≤ s := by
  have := cone_sealing_top hk s hs (x : ℤ) 0 le_rfl (by omega)
  simpa only [add_zero, axis_x_mem_iff] using this

lemma boundary_ray_right {k : ℕ} (hk : 1 ≤ k) {s y : ℕ} (hs : s < 2 ^ k) :
    (((2 ^ k : ℕ) : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k + s) ↔ y ≤ s := by
  rw [← mem_onAfter_swap]
  exact boundary_ray_top hk hs

def M (k r : ℕ) : ℕ :=
  ((Finset.Ico r (2 ^ k)).filter
    (fun x : ℕ => ((x : ℤ), ((2 ^ k + r - 1 : ℕ) : ℤ) - (x : ℤ)) ∈ onAfter (2 ^ (k + 1) - 1))).card

lemma a_add_eq {k r : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrB : r ≤ 2 ^ k) :
    a (2 ^ k + r) =
      2 * ((Finset.range r).filter (fun x => rowSite r x ∈ onAfter (2 ^ k - 1))).card + M k r := by
  have hB : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hsg : sampleGeneration (2 ^ k + r) = 2 ^ (k + 1) :=
    sampleGeneration_of_bounds (by omega) (by rw [pow_succ]; omega)
  have ht : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by rw [pow_succ]; omega
  unfold a M
  rw [hsg]
  let P : ℕ → Prop := fun x => rowSite (2 ^ k + r) x ∈ onAfter (2 ^ (k + 1) - 1)
  have hrange : Finset.range (2 ^ k + r) =
      Finset.range r ∪ (Finset.Ico r (2 ^ k) ∪ Finset.Ico (2 ^ k) (2 ^ k + r)) := by
    ext x
    simp only [mem_range, mem_union, mem_Ico]
    omega
  have hd1 : Disjoint (Finset.range r) (Finset.Ico r (2 ^ k) ∪ Finset.Ico (2 ^ k) (2 ^ k + r)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [mem_range, mem_union, mem_Ico] at hx hy
    omega
  have hd2 : Disjoint (Finset.Ico r (2 ^ k)) (Finset.Ico (2 ^ k) (2 ^ k + r)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [mem_Ico] at hx hy
    omega
  classical
  change ((Finset.range (2 ^ k + r)).filter P).card = _
  rw [hrange, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
  have hleft : ((Finset.range r).filter P).card =
      ((Finset.range r).filter (fun x => rowSite r x ∈ onAfter (2 ^ k - 1))).card := by
    congr 1
    ext x
    simp only [mem_filter, mem_range, P]
    refine and_congr_right fun hx => ?_
    rw [ht]
    have hsite : rowSite (2 ^ k + r) x =
        ((x : ℤ), ((2 ^ k : ℕ) : ℤ) + ((r : ℤ) - 1 - (x : ℤ))) := by
      unfold rowSite
      exact Prod.ext rfl (by simp only [Nat.cast_add]; omega)
    rw [hsite, cone_sealing_top hk (2 ^ k - 1) (by omega) (x : ℤ) ((r : ℤ) - 1 - (x : ℤ))
      (by omega) (by omega)]
    rfl
  have hmid : ((Finset.Ico r (2 ^ k)).filter P).card =
      ((Finset.Ico r (2 ^ k)).filter
        (fun x : ℕ => ((x : ℤ), ((2 ^ k + r - 1 : ℕ) : ℤ) - (x : ℤ)) ∈ onAfter (2 ^ (k + 1) - 1))).card := by
    congr 1
    ext x
    simp only [mem_filter, mem_Ico, P]
    refine and_congr_right fun hx => ?_
    have hsite : rowSite (2 ^ k + r) x = ((x : ℤ), ((2 ^ k + r - 1 : ℕ) : ℤ) - (x : ℤ)) := by
      unfold rowSite
      exact Prod.ext rfl (by omega)
    rw [hsite]
  have hright : ((Finset.Ico (2 ^ k) (2 ^ k + r)).filter P).card =
      ((Finset.range r).filter (fun x => rowSite r x ∈ onAfter (2 ^ k - 1))).card := by
    refine Finset.card_bij (fun x _ => x - 2 ^ k) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_Ico, mem_range, P] at hx ⊢
      refine ⟨by omega, ?_⟩
      rcases hx with ⟨⟨hxlo, hxhi⟩, hmem⟩
      rw [ht] at hmem
      have hsite : rowSite (2 ^ k + r) x =
          (((2 ^ k : ℕ) : ℤ) + ((x - 2 ^ k : ℕ) : ℤ), (r : ℤ) - 1 - ((x - 2 ^ k : ℕ) : ℤ)) := by
        unfold rowSite
        exact Prod.ext (by omega) (by simp only [Nat.cast_add]; omega)
      rw [hsite, cone_sealing_right hk (2 ^ k - 1) (by omega)
        ((x - 2 ^ k : ℕ) : ℤ) ((r : ℤ) - 1 - ((x - 2 ^ k : ℕ) : ℤ)) (by omega) (by omega)] at hmem
      exact hmem
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [mem_filter, mem_Ico] at hx₁ hx₂
      omega
    · intro u hu
      simp only [mem_filter, mem_range] at hu
      refine ⟨2 ^ k + u, ?_, by omega⟩
      simp only [mem_filter, mem_Ico, P]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [ht]
      have hsite : rowSite (2 ^ k + r) (2 ^ k + u) =
          (((2 ^ k : ℕ) : ℤ) + (u : ℤ), (r : ℤ) - 1 - (u : ℤ)) := by
        unfold rowSite
        exact Prod.ext (by simp only [Nat.cast_add]) (by simp only [Nat.cast_add]; omega)
      rw [hsite, cone_sealing_right hk (2 ^ k - 1) (by omega)
        (u : ℤ) ((r : ℤ) - 1 - (u : ℤ)) (by omega) (by omega)]
      exact hu.2
  rw [hleft, hmid, hright]
  omega

lemma a_split {k r : ℕ} (hk : 1 ≤ k) (hlo : 2 ^ (k - 1) < r) (hhi : r ≤ 2 ^ k) :
    a (2 ^ k + r) = 2 * a r + M k r := by
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
  have hsg : sampleGeneration r = 2 ^ k := by
    have hhi' : r ≤ 2 ^ ((k - 1) + 1) := by rwa [Nat.sub_add_cancel hk]
    have := sampleGeneration_of_bounds hlo hhi'
    rwa [Nat.sub_add_cancel hk] at this
  rw [a_add_eq hk (by omega) hhi]
  unfold a
  rw [hsg]

lemma a_split_pow2 {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    a (2 ^ k + 2 ^ m) = 2 * 2 ^ m + M k (2 ^ m) := by
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hmB : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hmk
  rw [a_add_eq hk hm1 hmB]
  have hfilt : (Finset.range (2 ^ m)).filter
      (fun x => rowSite (2 ^ m) x ∈ onAfter (2 ^ k - 1)) = Finset.range (2 ^ m) := by
    rw [Finset.filter_eq_self]
    intro x hx
    rw [mem_range] at hx
    have hsite : rowSite (2 ^ m) x = ((x : ℤ), ((2 ^ m - 1 : ℕ) : ℤ) - (x : ℤ)) := by
      unfold rowSite; exact Prod.ext rfl (by omega)
    rw [hsite]
    exact onAfter_mono (by omega) (full_shell_pow2 m x hx)
  rw [hfilt, Finset.card_range]

/-! ### Part 3: Front delay, front Pascal mod 2, walls, and diagonal wave -/

lemma front_delay {k : ℕ} (hk : 1 ≤ k) :
    ∀ s : ℕ, s ≤ 2 ^ k →
      ∀ x y : ℕ, 0 < x → x < 2 ^ k → 0 < y → y < 2 ^ k →
        2 ^ k ≤ x + y → s < x → s < y →
        ((x : ℤ), (y : ℤ)) ∉ onAfter (2 ^ k + s) := by
  intro s
  induction s with
  | zero =>
    intro _ x y hx0 hxB hy0 hyB hsum _ _
    rcases eq_or_lt_of_le hsum with heq | hgt
    · have := noncorner_blocked hk hx0 hxB (2 ^ k + 0)
      intro hm
      apply this
      convert hm using 2
      omega
    · exact not_mem_of_lt_hexNorm (by unfold hexNorm; omega)
  | succ s ih =>
    intro hs x y hx0 hxB hy0 hyB hsum hxs hys
    have hsB : s < 2 ^ k := by omega
    have hih := ih (by omega)
    rcases eq_or_lt_of_le hsum with heq | hgt
    · have := noncorner_blocked hk hx0 hxB (2 ^ k + (s + 1))
      intro hm
      apply this
      convert hm using 2
      omega
    · have hoff : ((x : ℤ), (y : ℤ)) ∉ onAfter (2 ^ k + s) :=
        hih x y hx0 hxB hy0 hyB hsum (by omega) (by omega)
      rw [show 2 ^ k + (s + 1) = (2 ^ k + s) + 1 by omega, onAfter_succ, mem_next_iff,
        or_iff_right hoff, card_neighbors_inter_eq_sum]
      have hnb1 : ((x : ℤ) + 1, (y : ℤ)) ∉ onAfter (2 ^ k + s) := by
        by_cases hx1 : x + 1 = 2 ^ k
        · have := (boundary_ray_right hk hsB (y := y)).not.mpr (by omega)
          convert this using 3; omega
        · have := hih (x + 1) y (by omega) (by omega) hy0 hyB (by omega) (by omega) (by omega)
          convert this using 3; omega
      have hnb2 : ((x : ℤ) - 1, (y : ℤ)) ∉ onAfter (2 ^ k + s) := by
        have := hih (x - 1) y (by omega) (by omega) hy0 hyB (by omega) (by omega) (by omega)
        convert this using 3; omega
      have hnb3 : ((x : ℤ), (y : ℤ) + 1) ∉ onAfter (2 ^ k + s) := by
        by_cases hy1 : y + 1 = 2 ^ k
        · have := (boundary_ray_top hk hsB (x := x)).not.mpr (by omega)
          convert this using 3; omega
        · have := hih x (y + 1) hx0 hxB (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3; omega
      have hnb4 : ((x : ℤ), (y : ℤ) - 1) ∉ onAfter (2 ^ k + s) := by
        have := hih x (y - 1) hx0 hxB (by omega) (by omega) (by omega) (by omega) (by omega)
        convert this using 3; omega
      have hnb5 : ((x : ℤ) + 1, (y : ℤ) - 1) ∉ onAfter (2 ^ k + s) := by
        by_cases hx1 : x + 1 = 2 ^ k
        · have := (boundary_ray_right hk hsB (y := y - 1)).not.mpr (by omega)
          convert this using 3 <;> omega
        · have := hih (x + 1) (y - 1) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          convert this using 3 <;> omega
      have hnb6 : ((x : ℤ) - 1, (y : ℤ) + 1) ∉ onAfter (2 ^ k + s) := by
        by_cases hy1 : y + 1 = 2 ^ k
        · have := (boundary_ray_top hk hsB (x := x - 1)).not.mpr (by omega)
          convert this using 3 <;> omega
        · have := hih (x - 1) (y + 1) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          convert this using 3 <;> omega
      simp [hnb1, hnb2, hnb3, hnb4, hnb5, hnb6]

lemma front_pascal {k : ℕ} (hk : 1 ≤ k) :
    ∀ s : ℕ, 1 ≤ s → 2 * s ≤ 2 ^ k →
      ∀ y : ℕ, 2 ^ k - s < y → y ≤ 2 ^ k →
        (((s : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k + s) ↔ Odd ((s - 1).choose (2 ^ k - y))) := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _ hs y hy1 hy2
    by_cases hs0 : s = 0
    · subst hs0
      have hyB : y = 2 ^ k := by omega
      subst hyB
      have h1 : ((1 : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 1) :=
        (boundary_ray_top hk (by omega)).mpr le_rfl
      have h2 : Odd ((0 : ℕ).choose 0) := by simp
      simpa using iff_of_true h1 h2
    · by_cases hyB : y = 2 ^ k
      · subst hyB
        have h1 : (((s + 1 : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + (s + 1)) :=
          (boundary_ray_top hk (by omega)).mpr le_rfl
        have h2 : Odd (s.choose 0) := by simp
        simpa using iff_of_true h1 h2
      · have hs1 : 1 ≤ s := by omega
        have hih := ih hs1 (by omega)
        have hys : s + 1 < y := by omega
        have hy_lt : y < 2 ^ k := by omega
        have hsB : s < 2 ^ k := by omega
        have hoff : (((s + 1 : ℕ) : ℤ), (y : ℤ)) ∉ onAfter (2 ^ k + s) :=
          front_delay hk s (by omega) (s + 1) y (by omega) (by omega) (by omega) hy_lt
            (by omega) (by omega) (by omega)
        rw [show 2 ^ k + (s + 1) = (2 ^ k + s) + 1 by omega, onAfter_succ, mem_next_iff,
          or_iff_right hoff, card_neighbors_inter_eq_sum]
        have hnb1 : (((s + 1 : ℕ) : ℤ) + 1, (y : ℤ)) ∉ onAfter (2 ^ k + s) := by
          have := front_delay hk s (by omega) (s + 2) y (by omega) (by omega) (by omega) hy_lt
            (by omega) (by omega) (by omega)
          convert this using 3; omega
        have hnb3 : (((s + 1 : ℕ) : ℤ), (y : ℤ) + 1) ∉ onAfter (2 ^ k + s) := by
          by_cases hy1' : y + 1 = 2 ^ k
          · have := (boundary_ray_top hk hsB (x := s + 1)).not.mpr (by omega)
            convert this using 3; omega
          · have := front_delay hk s (by omega) (s + 1) (y + 1) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            convert this using 3; omega
        have hnb4 : (((s + 1 : ℕ) : ℤ), (y : ℤ) - 1) ∉ onAfter (2 ^ k + s) := by
          have := front_delay hk s (by omega) (s + 1) (y - 1) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3; omega
        have hnb5 : (((s + 1 : ℕ) : ℤ) + 1, (y : ℤ) - 1) ∉ onAfter (2 ^ k + s) := by
          have := front_delay hk s (by omega) (s + 2) (y - 1) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3 <;> omega
        simp only [hnb1, hnb3, hnb4, hnb5, ↓reduceIte, zero_add, add_zero]
        have hL : (((s + 1 : ℕ) : ℤ) - 1, (y : ℤ)) ∈ onAfter (2 ^ k + s) ↔
            Odd ((s - 1).choose (2 ^ k - y)) := by
          by_cases hyeq : y = 2 ^ k - s
          · have hno : (((s + 1 : ℕ) : ℤ) - 1, (y : ℤ)) ∉ onAfter (2 ^ k + s) := by
              have := noncorner_blocked hk (x := s) (by omega) (by omega) (2 ^ k + s)
              convert this using 3 <;> omega
            have hch : (s - 1).choose (2 ^ k - y) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [hch]
            exact iff_of_false hno (by simp)
          · have := hih y (by omega) hy2
            convert this using 3; omega
        have hU : (((s + 1 : ℕ) : ℤ) - 1, (y : ℤ) + 1) ∈ onAfter (2 ^ k + s) ↔
            Odd ((s - 1).choose (2 ^ k - (y + 1))) := by
          have := hih (y + 1) (by omega) (by omega)
          convert this using 3 <;> omega
        have hchoose : ((s + 1) - 1).choose (2 ^ k - y) =
            (s - 1).choose (2 ^ k - (y + 1)) + (s - 1).choose (2 ^ k - y) := by
          have h1 : (s + 1) - 1 = (s - 1) + 1 := by omega
          have h2 : 2 ^ k - y = (2 ^ k - (y + 1)) + 1 := by omega
          rw [h1, h2, Nat.choose_succ_succ]
        rw [hchoose, Nat.odd_add]
        by_cases ha : (((s + 1 : ℕ) : ℤ) - 1, (y : ℤ)) ∈ onAfter (2 ^ k + s) <;>
          by_cases hb : (((s + 1 : ℕ) : ℤ) - 1, (y : ℤ) + 1) ∈ onAfter (2 ^ k + s) <;>
          simp only [ha, hb, ↓reduceIte]
        · have h1 := hL.mp ha; have h2 := hU.mp hb
          simp [h2, Nat.not_even_iff_odd.mpr h1]
        · have h1 := hL.mp ha
          have h2 : ¬ Odd ((s - 1).choose (2 ^ k - (y + 1))) := fun h => hb (hU.mpr h)
          simp [h2, Nat.not_even_iff_odd.mpr h1]
        · have h1 : Even ((s - 1).choose (2 ^ k - y)) :=
            Nat.not_odd_iff_even.mp (fun h => ha (hL.mpr h))
          have h2 := hU.mp hb
          simp [h1, h2]
        · have h1 : Even ((s - 1).choose (2 ^ k - y)) :=
            Nat.not_odd_iff_even.mp (fun h => ha (hL.mpr h))
          have h2 : ¬ Odd ((s - 1).choose (2 ^ k - (y + 1))) := fun h => hb (hU.mpr h)
          simp [h1, h2]

lemma wall_left (m y : ℕ) (hy1 : 2 ^ m < y) (hy2 : y ≤ 2 ^ (m + 1)) :
    (((2 ^ m : ℕ) : ℤ), (y : ℤ)) ∈ onAfter (2 ^ (m + 1) + 2 ^ m) := by
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have h2m : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; omega
  rw [front_pascal (k := m + 1) (by omega) (2 ^ m) hm1 (by omega) y (by omega) hy2]
  exact odd_choose_pow2_sub_one m (2 ^ (m + 1) - y) (by omega)

lemma wall_bottom (m x : ℕ) (hx1 : 2 ^ m < x) (hx2 : x ≤ 2 ^ (m + 1)) :
    ((x : ℤ), ((2 ^ m : ℕ) : ℤ)) ∈ onAfter (2 ^ (m + 1) + 2 ^ m) := by
  rw [← mem_onAfter_swap]
  exact wall_left m x hx1 hx2

lemma mid_wave_aux {k : ℕ} (hk : 1 ≤ k) :
    ∀ v : ℕ, 2 ≤ v → 2 * v ≤ 2 ^ k + 1 →
      (((2 ^ k + 1 - v : ℕ) : ℤ), (v : ℤ)) ∈ onAfter (2 ^ k + v) := by
  intro v
  induction v with
  | zero => intro h; omega
  | succ v ih =>
    intro hv2 hvle
    have h2even : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨m, hm⟩ := h2even
    have hu_lt : 2 ^ k + 1 - (v + 1) < 2 ^ k := by omega
    have hv_lt : v + 1 < 2 ^ k := by omega
    have hvu : v + 1 < 2 ^ k + 1 - (v + 1) := by omega
    have hoff : (((2 ^ k + 1 - (v + 1) : ℕ) : ℤ), ((v + 1 : ℕ) : ℤ)) ∉ onAfter (2 ^ k + v) :=
      front_delay hk v (by omega) (2 ^ k + 1 - (v + 1)) (v + 1)
        (by omega) hu_lt (by omega) hv_lt (by omega) (by omega) (by omega)
    rw [show 2 ^ k + (v + 1) = (2 ^ k + v) + 1 by omega, onAfter_succ, mem_next_iff]
    right
    rw [card_neighbors_inter_eq_sum]
    have hnb1 : (((2 ^ k + 1 - (v + 1) : ℕ) : ℤ) + 1, ((v + 1 : ℕ) : ℤ)) ∉ onAfter (2 ^ k + v) := by
      by_cases hv1 : v = 1
      · subst hv1
        have := (boundary_ray_right hk (k := k) (s := 1) (by omega) (y := 2)).not.mpr (by omega)
        convert this using 3; omega
      · have := front_delay hk v (by omega) (2 ^ k + 1 - v) (v + 1)
          (by omega) (by omega) (by omega) hv_lt (by omega) (by omega) (by omega)
        convert this using 3; omega
    have hnb2 : (((2 ^ k + 1 - (v + 1) : ℕ) : ℤ) - 1, ((v + 1 : ℕ) : ℤ)) ∉ onAfter (2 ^ k + v) := by
      have := noncorner_blocked hk (x := 2 ^ k - (v + 1)) (by omega) (by omega) (2 ^ k + v)
      convert this using 3 <;> omega
    have hnb3 : (((2 ^ k + 1 - (v + 1) : ℕ) : ℤ), ((v + 1 : ℕ) : ℤ) + 1) ∉ onAfter (2 ^ k + v) := by
      have := front_delay hk v (by omega) (2 ^ k + 1 - (v + 1)) (v + 2)
        (by omega) hu_lt (by omega) (by omega) (by omega) (by omega) (by omega)
      convert this using 3; omega
    have hnb4 : (((2 ^ k + 1 - (v + 1) : ℕ) : ℤ), ((v + 1 : ℕ) : ℤ) - 1) ∉ onAfter (2 ^ k + v) := by
      have := noncorner_blocked hk (x := 2 ^ k + 1 - (v + 1)) (by omega) hu_lt (2 ^ k + v)
      convert this using 3; omega
    have hnb6 : (((2 ^ k + 1 - (v + 1) : ℕ) : ℤ) - 1, ((v + 1 : ℕ) : ℤ) + 1) ∉ onAfter (2 ^ k + v) := by
      have := front_delay hk v (by omega) (2 ^ k - (v + 1)) (v + 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      convert this using 3 <;> omega
    have hnb5 : (((2 ^ k + 1 - (v + 1) : ℕ) : ℤ) + 1, ((v + 1 : ℕ) : ℤ) - 1) ∈ onAfter (2 ^ k + v) := by
      by_cases hv1 : v = 1
      · subst hv1
        have := (boundary_ray_right hk (k := k) (by omega) (y := 1)).mpr le_rfl
        convert this using 2 <;> omega
      · have := ih (by omega) (by omega)
        convert this using 2 <;> omega
    simp only [hnb1, hnb2, hnb3, hnb4, hnb5, hnb6, ↓reduceIte]

lemma mid_wave {k : ℕ} (hk : 1 ≤ k) {s u v : ℕ} (hs : s < 2 ^ k)
    (hu1 : 1 ≤ u) (huB : u < 2 ^ k) (_hv1 : 1 ≤ v) (hvB : v < 2 ^ k) (hsum : u + v = 2 ^ k + 1) :
    ((u : ℤ), (v : ℤ)) ∈ onAfter (2 ^ k + s) ↔ min u v ≤ s := by
  constructor
  · intro hm
    by_contra! hlt
    exact front_delay hk s (by omega) u v (by omega) huB (by omega) hvB (by omega)
      (by omega) (by omega) hm
  · intro hle
    by_cases hvu : v ≤ u
    · have h1 := mid_wave_aux hk v (by omega) (by omega)
      have h2 := onAfter_mono (by omega : 2 ^ k + v ≤ 2 ^ k + s) h1
      convert h2 using 2; omega
    · have h1 := mid_wave_aux hk u (by omega) (by omega)
      have h2 := onAfter_mono (by omega : 2 ^ k + u ≤ 2 ^ k + s) h1
      rw [← mem_onAfter_swap]
      convert h2 using 2; omega

/-! ### Part 4: Sealed square Q_B, bottom-half sealing, M_shift, and odd contact formula -/

lemma Q_edge_blocked_left {m v : ℕ} (hm : 1 ≤ m) (hv1 : 1 ≤ v) (hvH : v < 2 ^ m) (t : ℕ) :
    (((2 ^ m + 1 : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∉ onAfter t := by
  have hB : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
  have hH2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hoff : (((2 ^ m + 1 : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∉ onAfter (2 ^ (m + 1) + 2 ^ m) :=
    front_delay (k := m + 1) (by omega) (2 ^ m) (by omega) (2 ^ m + 1) (2 ^ m + v)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases ht : t ≤ 2 ^ (m + 1) + 2 ^ m
  · exact fun h => hoff (onAfter_mono ht h)
  · apply blocked_forever hoff ?_ t (by omega)
    rw [card_neighbors_inter_eq_sum]
    have hnb2 : (((2 ^ m + 1 : ℕ) : ℤ) - 1, ((2 ^ m + v : ℕ) : ℤ)) ∈ onAfter (2 ^ (m + 1) + 2 ^ m) := by
      have := wall_left m (2 ^ m + v) (by omega) (by omega)
      convert this using 2; omega
    have hnb6 : (((2 ^ m + 1 : ℕ) : ℤ) - 1, ((2 ^ m + v : ℕ) : ℤ) + 1) ∈ onAfter (2 ^ (m + 1) + 2 ^ m) := by
      have := wall_left m (2 ^ m + v + 1) (by omega) (by omega)
      convert this using 2 <;> omega
    simp only [hnb2, hnb6, ↓reduceIte]
    omega

lemma Q_edge_blocked_bottom {m u : ℕ} (hm : 1 ≤ m) (hu1 : 1 ≤ u) (huH : u < 2 ^ m) (t : ℕ) :
    (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + 1 : ℕ) : ℤ)) ∉ onAfter t := by
  rw [← mem_onAfter_swap]
  exact Q_edge_blocked_left hm hu1 huH t

lemma Q_delay {m : ℕ} (hm : 1 ≤ m) :
    ∀ s : ℕ, s < 2 ^ m →
      ∀ u v : ℕ, 1 ≤ u → u < 2 ^ m → 1 ≤ v → v < 2 ^ m → max u v + s ≤ 2 ^ m →
        (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) := by
  have hB : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
  intro s
  induction s with
  | zero =>
    intro _ u v hu1 huH hv1 hvH _
    exact front_delay (k := m + 1) (by omega) (2 ^ m) (by omega) (2 ^ m + u) (2 ^ m + v)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | succ s ih =>
    intro hs u v hu1 huH hv1 hvH hmax
    by_cases hu : u = 1
    · subst hu; exact Q_edge_blocked_left hm hv1 hvH _
    · by_cases hv : v = 1
      · subst hv; exact Q_edge_blocked_bottom hm hu1 huH _
      · have hih := ih (by omega)
        have hoff : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) :=
          hih u v hu1 huH hv1 hvH (by omega)
        rw [show 2 ^ (m + 1) + 2 ^ m + (s + 1) = (2 ^ (m + 1) + 2 ^ m + s) + 1 by omega,
          onAfter_succ, mem_next_iff, or_iff_right hoff, card_neighbors_inter_eq_sum]
        have hnb : ∀ u' v' : ℕ, 1 ≤ u' → u' ≤ 2 ^ m → 1 ≤ v' → v' ≤ 2 ^ m →
            u' ≤ u + 1 → v' ≤ v + 1 →
            (((2 ^ m + u' : ℕ) : ℤ), ((2 ^ m + v' : ℕ) : ℤ)) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) := by
          intro u' v' hu'1 hu'H hv'1 hv'H hu'le hv'le
          by_cases hu'eq : u' = 2 ^ m
          · have hs0 : s = 0 := by omega
            have := (boundary_ray_right (k := m + 1) (by omega) (s := 2 ^ m + s) (by omega)
              (y := 2 ^ m + v')).not.mpr (by omega)
            rw [show 2 ^ (m + 1) + 2 ^ m + s = 2 ^ (m + 1) + (2 ^ m + s) by omega]
            convert this using 3; omega
          · by_cases hv'eq : v' = 2 ^ m
            · have hs0 : s = 0 := by omega
              have := (boundary_ray_top (k := m + 1) (by omega) (s := 2 ^ m + s) (by omega)
                (x := 2 ^ m + u')).not.mpr (by omega)
              rw [show 2 ^ (m + 1) + 2 ^ m + s = 2 ^ (m + 1) + (2 ^ m + s) by omega]
              convert this using 3; omega
            · exact hih u' v' hu'1 (by omega) hv'1 (by omega) (by omega)
        have hnb1 : (((2 ^ m + u : ℕ) : ℤ) + 1, ((2 ^ m + v : ℕ) : ℤ)) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) := by
          have := hnb (u + 1) v (by omega) (by omega) hv1 (by omega) (by omega) (by omega)
          convert this using 3; omega
        have hnb2 : (((2 ^ m + u : ℕ) : ℤ) - 1, ((2 ^ m + v : ℕ) : ℤ)) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) := by
          have := hnb (u - 1) v (by omega) (by omega) hv1 (by omega) (by omega) (by omega)
          convert this using 3; omega
        have hnb3 : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ) + 1) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) := by
          have := hnb u (v + 1) hu1 (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3; omega
        have hnb4 : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ) - 1) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) := by
          have := hnb u (v - 1) hu1 (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3; omega
        have hnb5 : (((2 ^ m + u : ℕ) : ℤ) + 1, ((2 ^ m + v : ℕ) : ℤ) - 1) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) := by
          have := hnb (u + 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3 <;> omega
        have hnb6 : (((2 ^ m + u : ℕ) : ℤ) - 1, ((2 ^ m + v : ℕ) : ℤ) + 1) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) := by
          have := hnb (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3 <;> omega
        simp only [hnb1, hnb2, hnb3, hnb4, hnb5, hnb6, ↓reduceIte]
        decide

lemma Q_bottom_sealing {m : ℕ} (hm : 1 ≤ m) :
    ∀ s : ℕ, s < 2 ^ m →
      ∀ u v : ℕ, 1 ≤ u → u < 2 ^ m → 1 ≤ v → v < 2 ^ m → 2 ^ m + 1 ≤ u + v →
        ((((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔
          ((u : ℤ), (v : ℤ)) ∈ onAfter (2 ^ m + s)) := by
  have hB : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
  intro s
  induction s with
  | zero =>
    intro _ u v hu1 huH hv1 hvH hsum
    have h1 : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + 0) :=
      front_delay (k := m + 1) (by omega) (2 ^ m) (by omega) (2 ^ m + u) (2 ^ m + v)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 : ((u : ℤ), (v : ℤ)) ∉ onAfter (2 ^ m + 0) :=
      front_delay hm 0 (by omega) u v (by omega) huH (by omega) hvH (by omega) (by omega) (by omega)
    exact iff_of_false h1 h2
  | succ s ih =>
    intro hs u v hu1 huH hv1 hvH hsum
    have hih := ih (by omega)
    by_cases hon : ((u : ℤ), (v : ℤ)) ∈ onAfter (2 ^ m + s)
    · have honB : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) :=
        (hih u v hu1 huH hv1 hvH hsum).mpr hon
      exact iff_of_true
        (onAfter_mono (by omega) honB)
        (onAfter_mono (by omega) hon)
    · have hoffB : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) :=
        fun h => hon ((hih u v hu1 huH hv1 hvH hsum).mp h)
      rw [show 2 ^ (m + 1) + 2 ^ m + (s + 1) = (2 ^ (m + 1) + 2 ^ m + s) + 1 by omega,
        show 2 ^ m + (s + 1) = (2 ^ m + s) + 1 by omega,
        onAfter_succ, onAfter_succ, mem_next_iff, mem_next_iff,
        or_iff_right hoffB, or_iff_right hon,
        card_neighbors_inter_eq_sum, card_neighbors_inter_eq_sum]
      have hnb : ∀ u' v' : ℕ, 1 ≤ u' → u' ≤ 2 ^ m → 1 ≤ v' → v' ≤ 2 ^ m →
          2 ^ m ≤ u' + v' → (u' + v' = 2 ^ m → u' ≤ u ∧ v' ≤ v ∧ u + v = 2 ^ m + 1) →
          ((((2 ^ m + u' : ℕ) : ℤ), ((2 ^ m + v' : ℕ) : ℤ)) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔
            ((u' : ℤ), (v' : ℤ)) ∈ onAfter (2 ^ m + s)) := by
        intro u' v' hu'1 hu'H hv'1 hv'H hsum' hlow
        by_cases hu'eq : u' = 2 ^ m
        · subst hu'eq
          have h1 := boundary_ray_right (k := m + 1) (by omega) (s := 2 ^ m + s) (by omega) (y := 2 ^ m + v')
          have h2 := boundary_ray_right hm (s := s) (by omega) (y := v')
          rw [show 2 ^ (m + 1) + 2 ^ m + s = 2 ^ (m + 1) + (2 ^ m + s) by omega]
          have h1' : (((2 ^ m + 2 ^ m : ℕ) : ℤ), ((2 ^ m + v' : ℕ) : ℤ)) ∈
              onAfter (2 ^ (m + 1) + (2 ^ m + s)) ↔ 2 ^ m + v' ≤ 2 ^ m + s := by
            convert h1 using 3; omega
          rw [h1', h2]
          omega
        · by_cases hv'eq : v' = 2 ^ m
          · subst hv'eq
            have h1 := boundary_ray_top (k := m + 1) (by omega) (s := 2 ^ m + s) (by omega) (x := 2 ^ m + u')
            have h2 := boundary_ray_top hm (s := s) (by omega) (x := u')
            rw [show 2 ^ (m + 1) + 2 ^ m + s = 2 ^ (m + 1) + (2 ^ m + s) by omega]
            have h1' : (((2 ^ m + u' : ℕ) : ℤ), ((2 ^ m + 2 ^ m : ℕ) : ℤ)) ∈
                onAfter (2 ^ (m + 1) + (2 ^ m + s)) ↔ 2 ^ m + u' ≤ 2 ^ m + s := by
              convert h1 using 3; omega
            rw [h1', h2]
            omega
          · by_cases hsum_eq : u' + v' = 2 ^ m
            · obtain ⟨hu'le, hv'le, huv1⟩ := hlow hsum_eq
              have hlt : s < min u v := by
                by_contra! hle
                exact hon ((mid_wave hm (by omega) hu1 huH hv1 hvH huv1).mpr hle)
              have h1 : (((2 ^ m + u' : ℕ) : ℤ), ((2 ^ m + v' : ℕ) : ℤ)) ∉ onAfter (2 ^ (m + 1) + 2 ^ m + s) :=
                Q_delay hm s (by omega) u' v' hu'1 (by omega) hv'1 (by omega) (by omega)
              have h2 : ((u' : ℤ), (v' : ℤ)) ∉ onAfter (2 ^ m + s) := by
                have := noncorner_blocked hm (x := u') (by omega) (by omega) (2 ^ m + s)
                convert this using 3; omega
              exact iff_of_false h1 h2
            · exact hih u' v' hu'1 (by omega) hv'1 (by omega) (by omega)
      have hc1 : (((2 ^ m + u : ℕ) : ℤ) + 1, ((2 ^ m + v : ℕ) : ℤ)) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔
          ((u : ℤ) + 1, (v : ℤ)) ∈ onAfter (2 ^ m + s) := by
        have := hnb (u + 1) v (by omega) (by omega) hv1 (by omega) (by omega) (by omega)
        convert this using 3 <;> omega
      have hc2 : (((2 ^ m + u : ℕ) : ℤ) - 1, ((2 ^ m + v : ℕ) : ℤ)) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔
          ((u : ℤ) - 1, (v : ℤ)) ∈ onAfter (2 ^ m + s) := by
        have := hnb (u - 1) v (by omega) (by omega) hv1 (by omega) (by omega) (by intro h; exact ⟨by omega, by omega, by omega⟩)
        convert this using 3 <;> omega
      have hc3 : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ) + 1) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔
          ((u : ℤ), (v : ℤ) + 1) ∈ onAfter (2 ^ m + s) := by
        have := hnb u (v + 1) hu1 (by omega) (by omega) (by omega) (by omega) (by omega)
        convert this using 3 <;> omega
      have hc4 : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ) - 1) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔
          ((u : ℤ), (v : ℤ) - 1) ∈ onAfter (2 ^ m + s) := by
        have := hnb u (v - 1) hu1 (by omega) (by omega) (by omega) (by omega) (by intro h; exact ⟨by omega, by omega, by omega⟩)
        convert this using 3 <;> omega
      have hc5 : (((2 ^ m + u : ℕ) : ℤ) + 1, ((2 ^ m + v : ℕ) : ℤ) - 1) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔
          ((u : ℤ) + 1, (v : ℤ) - 1) ∈ onAfter (2 ^ m + s) := by
        have := hnb (u + 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        convert this using 3 <;> omega
      have hc6 : (((2 ^ m + u : ℕ) : ℤ) - 1, ((2 ^ m + v : ℕ) : ℤ) + 1) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔
          ((u : ℤ) - 1, (v : ℤ) + 1) ∈ onAfter (2 ^ m + s) := by
        have := hnb (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        convert this using 3 <;> omega
      simp only [hc1, hc2, hc3, hc4, hc5, hc6]

lemma M_shift {m r' : ℕ} (hm : 1 ≤ m) (hr2 : 2 ≤ r') (hrH : r' ≤ 2 ^ m) :
    M (m + 1) (2 ^ m + r') = M m r' := by
  have hB : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
  have h2B : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; omega
  have htB : 2 ^ (m + 2) - 1 = 2 ^ (m + 1) + 2 ^ m + (2 ^ m - 1) := by omega
  have htH : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by omega
  unfold M
  refine Finset.card_bij (fun x _ => x - 2 ^ m) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_Ico] at hx ⊢
    rcases hx with ⟨⟨hlo, hhi⟩, hmem⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    let u := x - 2 ^ m
    let v := 2 ^ m + r' - 1 - u
    have hseal := Q_bottom_sealing hm (2 ^ m - 1) (by omega) u v
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← htB, ← htH] at hseal
    have hmem' : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∈ onAfter (2 ^ (m + 2) - 1) := by
      convert hmem using 2 <;> omega
    have hv := hseal.mp hmem'
    convert hv using 2; omega
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [mem_filter, mem_Ico] at hx₁ hx₂
    omega
  · intro u hu
    simp only [mem_filter, mem_Ico] at hu
    rcases hu with ⟨⟨hlo, hhi⟩, hmem⟩
    refine ⟨2 ^ m + u, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    let v := 2 ^ m + r' - 1 - u
    have hseal := Q_bottom_sealing hm (2 ^ m - 1) (by omega) u v
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← htB, ← htH] at hseal
    have hmem' : ((u : ℤ), (v : ℤ)) ∈ onAfter (2 ^ (m + 1) - 1) := by
      convert hmem using 2; omega
    have hv := hseal.mpr hmem'
    convert hv using 2; omega

lemma Q_wave {m s u v : ℕ} (hm : 1 ≤ m) (hs : s < 2 ^ m)
    (hu1 : 1 ≤ u) (huH : u < 2 ^ m) (hv1 : 1 ≤ v) (hvH : v < 2 ^ m) (hsum : u + v = 2 ^ m + 1) :
    (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∈ onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔
      min u v ≤ s := by
  rw [Q_bottom_sealing hm s hs u v hu1 huH hv1 hvH (by omega)]
  exact mid_wave hm hs hu1 huH hv1 hvH hsum

lemma Q_diag_alt {m : ℕ} (hm : 2 ≤ m) :
    ∀ u : ℕ, 1 ≤ u → u ≤ 2 ^ (m - 1) →
      (u < 2 ^ (m - 1) ∧ Even u →
        ∀ s : ℕ, s < 2 ^ m →
          ((((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + (2 ^ m - u) : ℕ) : ℤ)) ∈
            onAfter (2 ^ (m + 1) + 2 ^ m + s) ↔ u + 1 ≤ s)) ∧
      (Odd u ∨ u = 2 ^ (m - 1) →
        ∀ t : ℕ, (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + (2 ^ m - u) : ℕ) : ℤ)) ∉ onAfter t) := by
  have hH : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    omega
  have hhalf2 : 2 ≤ 2 ^ (m - 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hB : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu1 huhalf
    by_cases hu_one : u = 1
    · subst hu_one
      constructor
      · rintro ⟨_, hev⟩; exact absurd hev (by decide)
      · intro _ t
        exact Q_edge_blocked_left (by omega) (by omega) (by omega) t
    · by_cases hu_half : u = 2 ^ (m - 1)
      · subst hu_half
        constructor
        · rintro ⟨hlt, _⟩; omega
        · intro _ t
          have hoff : (((2 ^ m + 2 ^ (m - 1) : ℕ) : ℤ), ((2 ^ m + (2 ^ m - 2 ^ (m - 1)) : ℕ) : ℤ)) ∉
              onAfter (2 ^ (m + 1) + 2 ^ m + 2 ^ (m - 1)) :=
            Q_delay (by omega) (2 ^ (m - 1)) (by omega) (2 ^ (m - 1)) (2 ^ m - 2 ^ (m - 1))
              (by omega) (by omega) (by omega) (by omega) (by omega)
          by_cases ht : t ≤ 2 ^ (m + 1) + 2 ^ m + 2 ^ (m - 1)
          · exact fun h => hoff (onAfter_mono ht h)
          · apply blocked_forever hoff ?_ t (by omega)
            rw [card_neighbors_inter_eq_sum]
            have hnb1 : (((2 ^ m + 2 ^ (m - 1) : ℕ) : ℤ) + 1, ((2 ^ m + (2 ^ m - 2 ^ (m - 1)) : ℕ) : ℤ)) ∈
                onAfter (2 ^ (m + 1) + 2 ^ m + 2 ^ (m - 1)) := by
              have := (Q_wave (m := m) (by omega) (s := 2 ^ (m - 1)) (by omega)
                (u := 2 ^ (m - 1) + 1) (v := 2 ^ (m - 1))
                (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
              convert this using 2 <;> omega
            have hnb3 : (((2 ^ m + 2 ^ (m - 1) : ℕ) : ℤ), ((2 ^ m + (2 ^ m - 2 ^ (m - 1)) : ℕ) : ℤ) + 1) ∈
                onAfter (2 ^ (m + 1) + 2 ^ m + 2 ^ (m - 1)) := by
              have := (Q_wave (m := m) (by omega) (s := 2 ^ (m - 1)) (by omega)
                (u := 2 ^ (m - 1)) (v := 2 ^ (m - 1) + 1)
                (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
              convert this using 2; omega
            simp only [hnb1, hnb3, ↓reduceIte]
            omega
      · -- 2 <= u < 2 ^ (m - 1)
        let v := 2 ^ m - u
        have hlt_half : u < 2 ^ (m - 1) := by omega
        have hoff_u : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∉
            onAfter (2 ^ (m + 1) + 2 ^ m + u) :=
          Q_delay (by omega) u (by omega) u v (by omega) (by omega) (by omega) (by omega) (by omega)
        have hnb1 : (((2 ^ m + u : ℕ) : ℤ) + 1, ((2 ^ m + v : ℕ) : ℤ)) ∉
            onAfter (2 ^ (m + 1) + 2 ^ m + u) := by
          have := (Q_wave (m := m) (by omega) (s := u) (by omega)
            (u := u + 1) (v := v) (by omega) (by omega) (by omega) (by omega) (by omega)).not.mpr (by omega)
          convert this using 3; omega
        have hnb2 : (((2 ^ m + u : ℕ) : ℤ) - 1, ((2 ^ m + v : ℕ) : ℤ)) ∉
            onAfter (2 ^ (m + 1) + 2 ^ m + u) := by
          have := Q_delay (m := m) (by omega) u (by omega) (u - 1) v
            (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3; omega
        have hnb3 : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ) + 1) ∈
            onAfter (2 ^ (m + 1) + 2 ^ m + u) := by
          have := (Q_wave (m := m) (by omega) (s := u) (by omega)
            (u := u) (v := v + 1) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
          convert this using 2; omega
        have hnb4 : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ) - 1) ∉
            onAfter (2 ^ (m + 1) + 2 ^ m + u) := by
          have := Q_delay (m := m) (by omega) u (by omega) u (v - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3; omega
        have hnb5 : (((2 ^ m + u : ℕ) : ℤ) + 1, ((2 ^ m + v : ℕ) : ℤ) - 1) ∉
            onAfter (2 ^ (m + 1) + 2 ^ m + u) := by
          have := Q_delay (m := m) (by omega) u (by omega) (u + 1) (v - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          convert this using 3 <;> omega
        have hprev := ih (u - 1) (by omega) (by omega) (by omega)
        constructor
        · rintro ⟨_, hev⟩ s hs
          have hodd_prev : Odd (u - 1) := by
            obtain ⟨k, hk⟩ := hev
            exact ⟨k - 1, by omega⟩
          have hnb6 : (((2 ^ m + u : ℕ) : ℤ) - 1, ((2 ^ m + v : ℕ) : ℤ) + 1) ∉
              onAfter (2 ^ (m + 1) + 2 ^ m + u) := by
            have := hprev.2 (Or.inl hodd_prev) (2 ^ (m + 1) + 2 ^ m + u)
            convert this using 3 <;> omega
          constructor
          · intro hm_on
            by_contra! hlt
            have : s ≤ u := by omega
            exact hoff_u (onAfter_mono (by omega) hm_on)
          · intro hle
            have hon_u1 : (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∈
                onAfter (2 ^ (m + 1) + 2 ^ m + (u + 1)) := by
              rw [show 2 ^ (m + 1) + 2 ^ m + (u + 1) = (2 ^ (m + 1) + 2 ^ m + u) + 1 by omega,
                onAfter_succ, mem_next_iff]
              right
              rw [card_neighbors_inter_eq_sum]
              simp only [hnb1, hnb2, hnb3, hnb4, hnb5, hnb6, ↓reduceIte]
            exact onAfter_mono (by omega) hon_u1
        · rintro (hodd | heq) t
          · have hev_prev : Even (u - 1) := by
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k, by omega⟩
            have hnb6 : (((2 ^ m + u : ℕ) : ℤ) - 1, ((2 ^ m + v : ℕ) : ℤ) + 1) ∈
                onAfter (2 ^ (m + 1) + 2 ^ m + u) := by
              have := (hprev.1 ⟨by omega, hev_prev⟩ u (by omega)).mpr (by omega)
              convert this using 2 <;> omega
            by_cases ht : t ≤ 2 ^ (m + 1) + 2 ^ m + u
            · exact fun h => hoff_u (onAfter_mono ht h)
            · apply blocked_forever hoff_u ?_ t (by omega)
              rw [card_neighbors_inter_eq_sum]
              simp only [hnb3, hnb6, ↓reduceIte]
              omega
          · omega

lemma M_odd_contact (n : ℕ) (hn : 1 ≤ n) :
    M (n + 2) (2 ^ (n + 1) + 1) = 2 ^ n - 2 := by
  have h1 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hH : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  have hB : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; omega
  have h2B : 2 ^ (n + 3) = 2 ^ (n + 2) + 2 ^ (n + 2) := by rw [pow_succ]; omega
  have hhalf_eq : 2 ^ ((n + 1) - 1) = 2 ^ n := rfl
  have h2n1 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    omega
  have hmem_iff : ∀ u : ℕ, 1 ≤ u → u < 2 ^ (n + 1) →
      ((((2 ^ (n + 1) + u : ℕ) : ℤ), ((2 ^ (n + 1) + (2 ^ (n + 1) - u) : ℕ) : ℤ)) ∈
        onAfter (2 ^ (n + 3) - 1) ↔ Even u ∧ u ≠ 2 ^ n) := by
    intro u hu1 huH
    have ht : 2 ^ (n + 3) - 1 = 2 ^ (n + 2) + 2 ^ (n + 1) + (2 ^ (n + 1) - 1) := by omega
    rw [ht]
    by_cases hule : u ≤ 2 ^ n
    · have hq := Q_diag_alt (m := n + 1) (by omega) u hu1 (by rw [hhalf_eq]; exact hule)
      rw [hhalf_eq] at hq
      by_cases hcond : u < 2 ^ n ∧ Even u
      · have h1' := (hq.1 hcond (2 ^ (n + 1) - 1) (by omega)).mpr (by omega)
        exact iff_of_true h1' ⟨hcond.2, by omega⟩
      · have hor : Odd u ∨ u = 2 ^ n := by
          by_cases heq : u = 2 ^ n
          · exact Or.inr heq
          · exact Or.inl (Nat.not_even_iff_odd.mp fun hev => hcond ⟨by omega, hev⟩)
        have hno := hq.2 hor (2 ^ (n + 2) + 2 ^ (n + 1) + (2 ^ (n + 1) - 1))
        exact iff_of_false hno (fun ⟨hev, hne⟩ => hcond ⟨by omega, hev⟩)
    · let w := 2 ^ (n + 1) - u
      have hwle : w ≤ 2 ^ n := by omega
      have hq := Q_diag_alt (m := n + 1) (by omega) w (by omega) (by rw [hhalf_eq]; exact hwle)
      rw [hhalf_eq] at hq
      have hswap : (((2 ^ (n + 1) + u : ℕ) : ℤ), ((2 ^ (n + 1) + (2 ^ (n + 1) - u) : ℕ) : ℤ)) ∈
          onAfter (2 ^ (n + 2) + 2 ^ (n + 1) + (2 ^ (n + 1) - 1)) ↔
          (((2 ^ (n + 1) + w : ℕ) : ℤ), ((2 ^ (n + 1) + (2 ^ (n + 1) - w) : ℕ) : ℤ)) ∈
            onAfter (2 ^ (n + 2) + 2 ^ (n + 1) + (2 ^ (n + 1) - 1)) := by
        rw [← mem_onAfter_swap]
        have heq : 2 ^ (n + 1) - w = u := by omega
        rw [heq]
      rw [hswap]
      have hev_iff : Even w ↔ Even u := by
        constructor
        · rintro ⟨k, hk⟩; exact ⟨2 ^ n - k, by omega⟩
        · rintro ⟨k, hk⟩; exact ⟨2 ^ n - k, by omega⟩
      by_cases hevw : Even w
      · have h1' := (hq.1 ⟨by omega, hevw⟩ (2 ^ (n + 1) - 1) (by omega)).mpr (by omega)
        exact iff_of_true h1' ⟨hev_iff.mp hevw, by omega⟩
      · have hno := hq.2 (Or.inl (Nat.not_even_iff_odd.mp hevw)) (2 ^ (n + 2) + 2 ^ (n + 1) + (2 ^ (n + 1) - 1))
        exact iff_of_false hno (fun ⟨hev, _⟩ => hevw (hev_iff.mpr hev))
  unfold M
  have hbij : ((Finset.Ico (2 ^ (n + 1) + 1) (2 ^ (n + 2))).filter
      (fun x : ℕ => ((x : ℤ), ((2 ^ (n + 2) + (2 ^ (n + 1) + 1) - 1 : ℕ) : ℤ) - (x : ℤ)) ∈
        onAfter (2 ^ (n + 3) - 1))).card =
      ((Finset.Ico 1 (2 ^ n)).erase (2 ^ (n - 1))).card := by
    refine Finset.card_bij (fun x _ => (x - 2 ^ (n + 1)) / 2) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_Ico, mem_erase] at hx ⊢
      rcases hx with ⟨⟨hlo, hhi⟩, hmem⟩
      let u := x - 2 ^ (n + 1)
      have hmem' : (((2 ^ (n + 1) + u : ℕ) : ℤ), ((2 ^ (n + 1) + (2 ^ (n + 1) - u) : ℕ) : ℤ)) ∈
          onAfter (2 ^ (n + 3) - 1) := by
        convert hmem using 2 <;> omega
      obtain ⟨⟨k, hk⟩, hne⟩ := (hmem_iff u (by omega) (by omega)).mp hmem'
      refine ⟨by omega, by omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [mem_filter, mem_Ico] at hx₁ hx₂
      let u₁ := x₁ - 2 ^ (n + 1)
      let u₂ := x₂ - 2 ^ (n + 1)
      have hm1 : (((2 ^ (n + 1) + u₁ : ℕ) : ℤ), ((2 ^ (n + 1) + (2 ^ (n + 1) - u₁) : ℕ) : ℤ)) ∈
          onAfter (2 ^ (n + 3) - 1) := by
        convert hx₁.2 using 2 <;> omega
      have hm2 : (((2 ^ (n + 1) + u₂ : ℕ) : ℤ), ((2 ^ (n + 1) + (2 ^ (n + 1) - u₂) : ℕ) : ℤ)) ∈
          onAfter (2 ^ (n + 3) - 1) := by
        convert hx₂.2 using 2 <;> omega
      obtain ⟨⟨k₁, hk₁⟩, _⟩ := (hmem_iff u₁ (by omega) (by omega)).mp hm1
      obtain ⟨⟨k₂, hk₂⟩, _⟩ := (hmem_iff u₂ (by omega) (by omega)).mp hm2
      omega
    · intro j hj
      simp only [mem_erase, mem_Ico] at hj
      rcases hj with ⟨hj_ne, hj1, hjhi⟩
      refine ⟨2 ^ (n + 1) + 2 * j, ?_, by omega⟩
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hmem' := (hmem_iff (2 * j) (by omega) (by omega)).mpr ⟨⟨j, by omega⟩, by omega⟩
      convert hmem' using 2; omega
  rw [hbij, Finset.card_erase_of_mem (by simp only [mem_Ico]; omega), Nat.card_Ico]
  omega

lemma a_odd_contact (n : ℕ) (hn : 1 ≤ n) :
    a (3 * 2 ^ (n + 1) + 1) = 2 ^ n + 2 := by
  have h1 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hH : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  have hB : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; omega
  have heq : 3 * 2 ^ (n + 1) + 1 = 2 ^ (n + 2) + (2 ^ (n + 1) + 1) := by omega
  rw [heq, a_split (k := n + 2) (r := 2 ^ (n + 1) + 1) (by omega) (by simp) (by omega),
    a_pow2_add_one (n + 1) (by omega), M_odd_contact n hn]
  omega

/-! ### Part 5: Base cases a(28) = 22 and a(92) = 68, bitboard M(6, 28) = 24, and even contact formula -/

noncomputable def onAt (t : ℕ) : Finset Site :=
  Classical.choose (⟨onAfter t, rfl⟩ : ∃ s, s = onAfter t)

lemma onAt_eq (t : ℕ) : onAt t = onAfter t :=
  Classical.choose_spec (⟨onAfter t, rfl⟩ : ∃ s, s = onAfter t)

lemma onAt_succ (t : ℕ) : onAt (t + 1) = next (onAt t) := by
  rw [onAt_eq, onAt_eq]; rfl

lemma onAt_mono {s t : ℕ} (h : s ≤ t) : onAt s ⊆ onAt t := by
  rw [onAt_eq, onAt_eq]; exact onAfter_mono h

lemma mem_onAt_swap (t : ℕ) (x y : ℤ) : (y, x) ∈ onAt t ↔ (x, y) ∈ onAt t := by
  rw [onAt_eq]; exact mem_onAfter_swap t x y

lemma blocked_forever_onAt {p : Site} {t : ℕ}
    (hoff : p ∉ onAt t) (htwo : 2 ≤ (neighbors p ∩ onAt t).card) :
    ∀ u : ℕ, t ≤ u → p ∉ onAt u := by
  rw [onAt_eq] at hoff htwo
  intro u hu; rw [onAt_eq]
  exact blocked_forever hoff htwo u hu

lemma noncorner_blocked_onAt {k x : ℕ} (hk : 1 ≤ k) (hx0 : 0 < x) (hx : x < 2 ^ k) (t : ℕ) :
    ((x : ℤ), ((2 ^ k : ℕ) : ℤ) - (x : ℤ)) ∉ onAt t := by
  rw [onAt_eq]; exact noncorner_blocked hk hx0 hx t

lemma cone_sealing_top_onAt {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (hs : s < 2 ^ k)
    (x y : ℤ) (hy : 0 ≤ y) (hxy : 0 ≤ x + y) :
    (x, ((2 ^ k : ℕ) : ℤ) + y) ∈ onAt (2 ^ k + s) ↔ (x, y) ∈ onAt s := by
  rw [onAt_eq, onAt_eq]; exact cone_sealing_top hk s hs x y hy hxy

lemma boundary_ray_top_onAt {k : ℕ} (hk : 1 ≤ k) {s x : ℕ} (hs : s < 2 ^ k) :
    ((x : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAt (2 ^ k + s) ↔ x ≤ s := by
  rw [onAt_eq]; exact boundary_ray_top hk hs

lemma boundary_ray_right_onAt {k : ℕ} (hk : 1 ≤ k) {s y : ℕ} (hs : s < 2 ^ k) :
    (((2 ^ k : ℕ) : ℤ), (y : ℤ)) ∈ onAt (2 ^ k + s) ↔ y ≤ s := by
  rw [onAt_eq]; exact boundary_ray_right hk hs

lemma front_delay_onAt {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (hs : s ≤ 2 ^ k)
    (x y : ℕ) (hx0 : 0 < x) (hxB : x < 2 ^ k) (hy0 : 0 < y) (hyB : y < 2 ^ k)
    (hsum : 2 ^ k ≤ x + y) (hxs : s < x) (hys : s < y) :
    ((x : ℤ), (y : ℤ)) ∉ onAt (2 ^ k + s) := by
  rw [onAt_eq]; exact front_delay hk s hs x y hx0 hxB hy0 hyB hsum hxs hys

lemma wall_left_onAt (m y : ℕ) (hy1 : 2 ^ m < y) (hy2 : y ≤ 2 ^ (m + 1)) :
    (((2 ^ m : ℕ) : ℤ), (y : ℤ)) ∈ onAt (2 ^ (m + 1) + 2 ^ m) := by
  rw [onAt_eq]; exact wall_left m y hy1 hy2

lemma wall_bottom_onAt (m x : ℕ) (hx1 : 2 ^ m < x) (hx2 : x ≤ 2 ^ (m + 1)) :
    ((x : ℤ), ((2 ^ m : ℕ) : ℤ)) ∈ onAt (2 ^ (m + 1) + 2 ^ m) := by
  rw [onAt_eq]; exact wall_bottom m x hx1 hx2

lemma Q_edge_blocked_left_onAt {m v : ℕ} (hm : 1 ≤ m) (hv1 : 1 ≤ v) (hvH : v < 2 ^ m) (t : ℕ) :
    (((2 ^ m + 1 : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∉ onAt t := by
  rw [onAt_eq]; exact Q_edge_blocked_left hm hv1 hvH t

lemma Q_edge_blocked_bottom_onAt {m u : ℕ} (hm : 1 ≤ m) (hu1 : 1 ≤ u) (huH : u < 2 ^ m) (t : ℕ) :
    (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + 1 : ℕ) : ℤ)) ∉ onAt t := by
  rw [onAt_eq]; exact Q_edge_blocked_bottom hm hu1 huH t

lemma Q_bottom_sealing_onAt {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (hs : s < 2 ^ m)
    (u v : ℕ) (hu1 : 1 ≤ u) (huH : u < 2 ^ m) (hv1 : 1 ≤ v) (hvH : v < 2 ^ m)
    (hsum : 2 ^ m + 1 ≤ u + v) :
    (((2 ^ m + u : ℕ) : ℤ), ((2 ^ m + v : ℕ) : ℤ)) ∈ onAt (2 ^ (m + 1) + 2 ^ m + s) ↔
      ((u : ℤ), (v : ℤ)) ∈ onAt (2 ^ m + s) := by
  rw [onAt_eq, onAt_eq]; exact Q_bottom_sealing hm s hs u v hu1 huH hv1 hvH hsum

lemma M_eq_onAt (k r : ℕ) :
    M k r = ((Finset.Ico r (2 ^ k)).filter
      (fun x : ℕ => ((x : ℤ), ((2 ^ k + r - 1 : ℕ) : ℤ) - (x : ℤ)) ∈ onAt (2 ^ (k + 1) - 1))).card := by
  unfold M; simp only [onAt_eq]

lemma a_eq_onAt (n : ℕ) :
    a n = ((Finset.range n).filter
      (fun x => rowSite n x ∈ onAt (sampleGeneration n - 1))).card := by
  unfold a; simp only [onAt_eq]

lemma a_add_eq_onAt {k r : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrB : r ≤ 2 ^ k) :
    a (2 ^ k + r) =
      2 * ((Finset.range r).filter (fun x => rowSite r x ∈ onAt (2 ^ k - 1))).card + M k r := by
  simp only [onAt_eq]; exact a_add_eq hk hr1 hrB

lemma mem_onAt_cast {p q : Site} {s t : ℕ} (h : p ∈ onAt s) (hp : p = q) (ht : s = t) :
    q ∈ onAt t := hp ▸ ht ▸ h

lemma not_mem_onAt_cast {p q : Site} {s t : ℕ} (h : p ∉ onAt s) (hp : p = q) (ht : s = t) :
    q ∉ onAt t := hp ▸ ht ▸ h

lemma mem_onAt_iff_cast {p q : Site} {s t : ℕ} (hp : p = q) (ht : s = t) :
    p ∈ onAt s ↔ q ∈ onAt t := by rw [hp, ht]

lemma M_3_4 : M 3 4 = 2 := by
  rw [M_eq_onAt]
  have hfilt : (Finset.Ico 4 (2 ^ 3)).filter
      (fun x : ℕ => ((x : ℤ), ((2 ^ 3 + 4 - 1 : ℕ) : ℤ) - (x : ℤ)) ∈ onAt (2 ^ (3 + 1) - 1)) = {4, 7} := by
    ext x
    simp only [mem_filter, mem_Ico, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hmem⟩
      have hcases : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        have hno := Q_edge_blocked_left_onAt (m := 2) (v := 2) (by decide) (by decide) (by decide) 15
        exact hno (mem_onAt_cast hmem (by decide) (by decide))
      · exfalso
        have hno := Q_edge_blocked_bottom_onAt (m := 2) (u := 2) (by decide) (by decide) (by decide) 15
        exact hno (mem_onAt_cast hmem (by decide) (by decide))
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨by decide, ?_⟩
        have h1 := onAt_mono (by decide : 2 ^ 3 + 2 ^ 2 ≤ 2 ^ 4 - 1) (wall_left_onAt 2 7 (by decide) (by decide))
        exact mem_onAt_cast h1 (by decide) (by decide)
      · refine ⟨by decide, ?_⟩
        have h1 := onAt_mono (by decide : 2 ^ 3 + 2 ^ 2 ≤ 2 ^ 4 - 1) (wall_bottom_onAt 2 7 (by decide) (by decide))
        exact mem_onAt_cast h1 (by decide) (by decide)
  rw [hfilt, Finset.card_pair (by decide)]

lemma a_12 : a 12 = 10 := by
  have h := a_split_pow2 (k := 3) (m := 2) (by decide) (by decide)
  rw [show 2 ^ 3 + 2 ^ 2 = 12 by decide, show 2 * 2 ^ 2 = 8 by decide, show 2 ^ 2 = 4 by decide, M_3_4] at h
  exact h

lemma a_28 : a 28 = 22 := by
  have h := a_split (k := 4) (r := 12) (by decide) (by decide) (by decide)
  have hm : M 4 12 = 2 := by
    have hs := M_shift (m := 3) (r' := 4) (by decide) (by decide) (by decide)
    rw [show 3 + 1 = 4 by decide, show 2 ^ 3 + 4 = 12 by decide, M_3_4] at hs
    exact hs
  rw [show 2 ^ 4 + 12 = 28 by decide, a_12, hm] at h
  exact h

lemma row28_off_5 : ((5 : ℤ), (22 : ℤ)) ∉ onAt 63 := by
  have hoff : ((5 : ℤ), (22 : ℤ)) ∉ onAt 28 := by
    have hc := cone_sealing_top_onAt (k := 4) (by decide) 12 (by decide) 5 6 (by decide) (by decide)
    have hno := Q_edge_blocked_left_onAt (m := 2) (v := 2) (by decide) (by decide) (by decide) 12
    intro hm
    exact hno (mem_onAt_cast (hc.mp (mem_onAt_cast hm (by decide) (by decide))) (by decide) rfl)
  apply blocked_forever_onAt hoff ?_ 63 (by decide)
  rw [card_neighbors_inter_eq_sum]
  have h2 : ((5 : ℤ) - 1, (22 : ℤ)) ∈ onAt 28 := by
    have hc := cone_sealing_top_onAt (k := 4) (by decide) 12 (by decide) 4 6 (by decide) (by decide)
    have hw := wall_left_onAt 2 6 (by decide) (by decide)
    exact mem_onAt_cast (hc.mpr (mem_onAt_cast hw (by decide) (by decide))) (by decide) (by decide)
  have h6 : ((5 : ℤ) - 1, (22 : ℤ) + 1) ∈ onAt 28 := by
    have hc := cone_sealing_top_onAt (k := 4) (by decide) 12 (by decide) 4 7 (by decide) (by decide)
    have hw := wall_left_onAt 2 7 (by decide) (by decide)
    exact mem_onAt_cast (hc.mpr (mem_onAt_cast hw (by decide) (by decide))) (by decide) (by decide)
  simp only [h2, h6, ↓reduceIte]
  omega

lemma row28_off_6 : ((6 : ℤ), (21 : ℤ)) ∉ onAt 63 := by
  have hoff : ((6 : ℤ), (21 : ℤ)) ∉ onAt 28 := by
    have hc := cone_sealing_top_onAt (k := 4) (by decide) 12 (by decide) 6 5 (by decide) (by decide)
    have hno := Q_edge_blocked_bottom_onAt (m := 2) (u := 2) (by decide) (by decide) (by decide) 12
    intro hm
    exact hno (mem_onAt_cast (hc.mp (mem_onAt_cast hm (by decide) (by decide))) (by decide) rfl)
  apply blocked_forever_onAt hoff ?_ 63 (by decide)
  rw [card_neighbors_inter_eq_sum]
  have h4 : ((6 : ℤ), (21 : ℤ) - 1) ∈ onAt 28 := by
    have hc := cone_sealing_top_onAt (k := 4) (by decide) 12 (by decide) 6 4 (by decide) (by decide)
    have hw := wall_bottom_onAt 2 6 (by decide) (by decide)
    exact mem_onAt_cast (hc.mpr (mem_onAt_cast hw (by decide) (by decide))) (by decide) (by decide)
  have h5 : ((6 : ℤ) + 1, (21 : ℤ) - 1) ∈ onAt 28 := by
    have hc := cone_sealing_top_onAt (k := 4) (by decide) 12 (by decide) 7 4 (by decide) (by decide)
    have hw := wall_bottom_onAt 2 7 (by decide) (by decide)
    exact mem_onAt_cast (hc.mpr (mem_onAt_cast hw (by decide) (by decide))) (by decide) (by decide)
  simp only [h4, h5, ↓reduceIte]
  omega

lemma row28_off_13 : ((13 : ℤ), (14 : ℤ)) ∉ onAt 63 := by
  have hoff : ((13 : ℤ), (14 : ℤ)) ∉ onAt 28 := by
    have hq := Q_bottom_sealing_onAt (m := 3) (by decide) 4 (by decide) 5 6
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hno := Q_edge_blocked_left_onAt (m := 2) (v := 2) (by decide) (by decide) (by decide) 12
    intro hm
    exact hno (mem_onAt_cast (hq.mp (mem_onAt_cast hm (by decide) (by decide))) (by decide) (by decide))
  apply blocked_forever_onAt hoff ?_ 63 (by decide)
  rw [card_neighbors_inter_eq_sum]
  have h2 : ((13 : ℤ) - 1, (14 : ℤ)) ∈ onAt 28 := by
    have hq := Q_bottom_sealing_onAt (m := 3) (by decide) 4 (by decide) 4 6
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hw := wall_left_onAt 2 6 (by decide) (by decide)
    exact mem_onAt_cast (hq.mpr (mem_onAt_cast hw (by decide) (by decide))) (by decide) (by decide)
  have h6 : ((13 : ℤ) - 1, (14 : ℤ) + 1) ∈ onAt 28 := by
    have hq := Q_bottom_sealing_onAt (m := 3) (by decide) 4 (by decide) 4 7
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hw := wall_left_onAt 2 7 (by decide) (by decide)
    exact mem_onAt_cast (hq.mpr (mem_onAt_cast hw (by decide) (by decide))) (by decide) (by decide)
  simp only [h2, h6, ↓reduceIte]
  omega

lemma row28_at_63 :
    ((Finset.range 28).filter (fun x => rowSite 28 x ∈ onAt 63)).card = 22 := by
  have hlo : 22 ≤ ((Finset.range 28).filter (fun x => rowSite 28 x ∈ onAt 63)).card := by
    have h28 : ((Finset.range 28).filter (fun x => rowSite 28 x ∈ onAt 31)).card = 22 := by
      have hsg : sampleGeneration 28 = 32 :=
        sampleGeneration_of_bounds (k := 4) (by decide) (by decide)
      have ha := a_28
      rw [a_eq_onAt, hsg] at ha
      exact ha
    rw [← h28]
    apply Finset.card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, onAt_mono (by decide) hx.2⟩
  have hhi : ((Finset.range 28).filter (fun x => rowSite 28 x ∈ onAt 63)).card ≤ 22 := by
    let bad : Finset ℕ := {5, 6, 13, 14, 21, 22}
    have hsub : (Finset.range 28).filter (fun x => rowSite 28 x ∈ onAt 63) ⊆ Finset.range 28 \ bad := by
      intro x hx
      simp only [mem_filter, mem_sdiff] at hx ⊢
      refine ⟨hx.1, ?_⟩
      simp only [bad, mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact row28_off_5 (mem_onAt_cast hx.2 (by decide) rfl)
      · exact row28_off_6 (mem_onAt_cast hx.2 (by decide) rfl)
      · exact row28_off_13 (mem_onAt_cast hx.2 (by decide) rfl)
      · exact row28_off_13 ((mem_onAt_swap 63 14 13).mpr (mem_onAt_cast hx.2 (by decide) rfl))
      · exact row28_off_6 ((mem_onAt_swap 63 21 6).mpr (mem_onAt_cast hx.2 (by decide) rfl))
      · exact row28_off_5 ((mem_onAt_swap 63 22 5).mpr (mem_onAt_cast hx.2 (by decide) rfl))
    have hcard : (Finset.range 28 \ bad).card = 22 := by decide
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
  omega

-- Single-Nat bitboard engine (stride 34) for M 6 28 = 24
def exactlyOne (b0 b1 b2 b3 b4 b5 : ℕ) : ℕ :=
  let o1 := b0 ||| b1
  let o2 := o1 ||| b2
  let o3 := o2 ||| b3
  let o4 := o3 ||| b4
  let orAll := o4 ||| b5
  let two := (b0 &&& b1) ||| (o1 &&& b2) ||| (o2 &&& b3) ||| (o3 &&& b4) ||| (o4 &&& b5)
  orAll ^^^ two

def stepBitboard (mask g : ℕ) : ℕ :=
  g ||| (exactlyOne (g >>> 34) (g <<< 34) (g >>> 1) (g <<< 1) (g >>> 33) (g <<< 33) &&& mask)

def colBits (n : ℕ) : ℕ := (((1 <<< (34 * n)) - 1) / ((1 <<< 34) - 1)) <<< 34

def maskL : ℕ :=
  ((((1 <<< (34 * 30)) - 1) / ((1 <<< 34) - 1)) <<< 100) -
  ((((1 <<< (33 * 30)) - 1) / ((1 <<< 33) - 1)) <<< 99)

def wallLMask : ℕ := ((1 <<< 31) - 1) <<< (34 * 32 + 1)

def stateL : ℕ → ℕ
  | 0 => 1 <<< 32
  | s + 1 =>
    if s < 31 then
      stepBitboard maskL (stateL s) ||| (1 <<< (34 * (s + 1) + 32))
    else
      stepBitboard maskL (stateL s) ||| wallLMask

lemma stateL_succ_lt {s : ℕ} (hs : s < 31) :
    stateL (s + 1) = stepBitboard maskL (stateL s) ||| (1 <<< (34 * (s + 1) + 32)) := by
  simp only [stateL, if_pos hs]

lemma stateL_succ_ge {s : ℕ} (hs : ¬ s < 31) :
    stateL (s + 1) = stepBitboard maskL (stateL s) ||| wallLMask := by
  simp only [stateL, if_neg hs]

def maskQ : ℕ := (((1 <<< 31) - 1) <<< 1) * colBits 31
def initQ : ℕ := (((1 <<< 32) - 1) <<< 1) ||| colBits 32

def stateQ : ℕ → ℕ
  | 0 => initQ
  | s + 1 =>
    stepBitboard maskQ (stateQ s) ||| (1 <<< (34 * 32 + (s + 1))) ||| (1 <<< (34 * (s + 1) + 32))

lemma stateQ_succ (s : ℕ) :
    stateQ (s + 1) =
      stepBitboard maskQ (stateQ s) ||| (1 <<< (34 * 32 + (s + 1))) ||| (1 <<< (34 * (s + 1) + 32)) :=
  rfl

def countDiagL (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countDiagL g n + if g.testBit (34 * (28 + n) + (31 - n)) then 1 else 0

def countDiagQ (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countDiagQ g n + if g.testBit (34 * (1 + n) + (26 - n)) then 1 else 0

lemma maskL_spec_fin : ∀ r : Fin 34, ∀ c : Fin 34,
    maskL.testBit (34 * r.1 + c.1) = decide (1 ≤ r.1 ∧ r.1 ≤ 31 ∧ 1 ≤ c.1 ∧ c.1 ≤ 31 ∧ 33 ≤ r.1 + c.1) := by
  decide

lemma wallLMask_spec_fin : ∀ r : Fin 34, ∀ c : Fin 34,
    wallLMask.testBit (34 * r.1 + c.1) = decide (r.1 = 32 ∧ 1 ≤ c.1 ∧ c.1 ≤ 31) := by
  decide

lemma maskQ_spec_fin : ∀ r : Fin 34, ∀ c : Fin 34,
    maskQ.testBit (34 * r.1 + c.1) = decide (1 ≤ r.1 ∧ r.1 ≤ 31 ∧ 1 ≤ c.1 ∧ c.1 ≤ 31) := by
  decide

lemma initQ_spec_fin : ∀ r : Fin 34, ∀ c : Fin 34,
    initQ.testBit (34 * r.1 + c.1) = decide ((r.1 = 0 ∧ 1 ≤ c.1 ∧ c.1 ≤ 32) ∨ (c.1 = 0 ∧ 1 ≤ r.1 ∧ r.1 ≤ 32)) := by
  decide

lemma fixpoint_L : stepBitboard maskL (stateL 32) = stateL 32 := by decide
lemma count_L_val : countDiagL (stateL 32) 4 = 3 := by decide
lemma count_Q_val : countDiagQ (stateQ 31) 26 = 16 := by decide

lemma maskL_testBit {r c : ℕ} (hr : r ≤ 32) (hc : c ≤ 32) :
    maskL.testBit (34 * r + c) = true ↔ 1 ≤ r ∧ r ≤ 31 ∧ 1 ≤ c ∧ c ≤ 31 ∧ 33 ≤ r + c := by
  have := maskL_spec_fin ⟨r, by omega⟩ ⟨c, by omega⟩
  simpa using congrArg (· = true) this

lemma wallLMask_testBit {r c : ℕ} (hr : r ≤ 32) (hc : c ≤ 32) :
    wallLMask.testBit (34 * r + c) = true ↔ r = 32 ∧ 1 ≤ c ∧ c ≤ 31 := by
  have := wallLMask_spec_fin ⟨r, by omega⟩ ⟨c, by omega⟩
  simpa using congrArg (· = true) this

lemma maskQ_testBit {r c : ℕ} (hr : r ≤ 32) (hc : c ≤ 32) :
    maskQ.testBit (34 * r + c) = true ↔ 1 ≤ r ∧ r ≤ 31 ∧ 1 ≤ c ∧ c ≤ 31 := by
  have := maskQ_spec_fin ⟨r, by omega⟩ ⟨c, by omega⟩
  simpa using congrArg (· = true) this

lemma initQ_testBit {r c : ℕ} (hr : r ≤ 32) (hc : c ≤ 32) :
    initQ.testBit (34 * r + c) = true ↔ (r = 0 ∧ 1 ≤ c ∧ c ≤ 32) ∨ (c = 0 ∧ 1 ≤ r ∧ r ≤ 32) := by
  have := initQ_spec_fin ⟨r, by omega⟩ ⟨c, by omega⟩
  simpa using congrArg (· = true) this

lemma testBit_one_shiftLeft (k i : ℕ) : (1 <<< k).testBit i = true ↔ i = k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

lemma testBit_exactlyOne (b0 b1 b2 b3 b4 b5 i : ℕ) :
    (exactlyOne b0 b1 b2 b3 b4 b5).testBit i = true ↔
      (if b0.testBit i = true then 1 else 0) +
      (if b1.testBit i = true then 1 else 0) +
      (if b2.testBit i = true then 1 else 0) +
      (if b3.testBit i = true then 1 else 0) +
      (if b4.testBit i = true then 1 else 0) +
      (if b5.testBit i = true then 1 else 0) = 1 := by
  unfold exactlyOne
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
  cases b0.testBit i <;> cases b1.testBit i <;> cases b2.testBit i <;>
    cases b3.testBit i <;> cases b4.testBit i <;> cases b5.testBit i <;> decide

lemma testBit_stepBitboard (mask g r c : ℕ) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    (stepBitboard mask g).testBit (34 * r + c) = true ↔
      g.testBit (34 * r + c) = true ∨
      (mask.testBit (34 * r + c) = true ∧
        (if g.testBit (34 * (r + 1) + c) = true then 1 else 0) +
        (if g.testBit (34 * (r - 1) + c) = true then 1 else 0) +
        (if g.testBit (34 * r + (c + 1)) = true then 1 else 0) +
        (if g.testBit (34 * r + (c - 1)) = true then 1 else 0) +
        (if g.testBit (34 * (r + 1) + (c - 1)) = true then 1 else 0) +
        (if g.testBit (34 * (r - 1) + (c + 1)) = true then 1 else 0) = 1) := by
  unfold stepBitboard
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
  rw [testBit_exactlyOne]
  have h0 : (g >>> 34).testBit (34 * r + c) = g.testBit (34 * (r + 1) + c) := by
    rw [Nat.testBit_shiftRight]; congr 1; omega
  have h1 : (g <<< 34).testBit (34 * r + c) = g.testBit (34 * (r - 1) + c) := by
    rw [Nat.testBit_shiftLeft]
    simp only [show decide (34 ≤ 34 * r + c) = true by simp; omega, Bool.true_and]
    congr 1; omega
  have h2 : (g >>> 1).testBit (34 * r + c) = g.testBit (34 * r + (c + 1)) := by
    rw [Nat.testBit_shiftRight]; congr 1; omega
  have h3 : (g <<< 1).testBit (34 * r + c) = g.testBit (34 * r + (c - 1)) := by
    rw [Nat.testBit_shiftLeft]
    simp only [show decide (1 ≤ 34 * r + c) = true by simp; omega, Bool.true_and]
    congr 1; omega
  have h4 : (g >>> 33).testBit (34 * r + c) = g.testBit (34 * (r + 1) + (c - 1)) := by
    rw [Nat.testBit_shiftRight]; congr 1; omega
  have h5 : (g <<< 33).testBit (34 * r + c) = g.testBit (34 * (r - 1) + (c + 1)) := by
    rw [Nat.testBit_shiftLeft]
    simp only [show decide (33 ≤ 34 * r + c) = true by simp; omega, Bool.true_and]
    congr 1; omega
  rw [h0, h1, h2, h3, h4, h5, and_comm]

lemma stateL_equiv :
    ∀ s : ℕ, s ≤ 32 →
      ∀ r c : ℕ, 1 ≤ r → r ≤ 32 → 1 ≤ c → c ≤ 32 → 32 ≤ r + c → ¬ (r = 32 ∧ c = 32) →
        (((r : ℤ), ((32 + c : ℕ) : ℤ)) ∈ onAt (64 + s) ↔
          (stateL s).testBit (34 * r + c) = true) := by
  intro s
  induction s with
  | zero =>
    intro _ r c hr1 hr32 hc1 hc32 hsum hne
    have hbit : (stateL 0).testBit (34 * r + c) ≠ true := by
      rw [ne_eq, show stateL 0 = 1 <<< 32 from rfl, testBit_one_shiftLeft]
      omega
    have hoff : ((r : ℤ), ((32 + c : ℕ) : ℤ)) ∉ onAt (64 + 0) := by
      by_cases hc32' : c = 32
      · subst hc32'
        have := (boundary_ray_top_onAt (k := 6) (by decide) (s := 0) (by decide) (x := r)).not.mpr (by omega)
        exact not_mem_onAt_cast this (Prod.ext rfl (by norm_num)) (by decide)
      · by_cases hr32' : r = 32
        · subst hr32'
          exact not_mem_onAt_cast
            (front_delay_onAt (k := 6) (by decide) 0 (by decide) 32 (32 + c)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            rfl (by decide)
        · exact not_mem_onAt_cast
            (front_delay_onAt (k := 6) (by decide) 0 (by decide) r (32 + c)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            rfl (by decide)
    exact iff_of_false hoff hbit
  | succ s ih =>
    intro hs r c hr1 hr32 hc1 hc32 hsum hne
    have hih := ih (by omega)
    by_cases hdiag : r + c = 32
    · have hoff : ((r : ℤ), ((32 + c : ℕ) : ℤ)) ∉ onAt (64 + (s + 1)) :=
        not_mem_onAt_cast (noncorner_blocked_onAt (k := 6) (by decide) (x := r) (by omega) (by omega) (64 + (s + 1)))
          (Prod.ext rfl (by omega)) rfl
      have hbit : (stateL (s + 1)).testBit (34 * r + c) ≠ true := by
        have hprev : (stateL s).testBit (34 * r + c) ≠ true := by
          have := hih r c hr1 hr32 hc1 hc32 hsum hne
          have hno : ((r : ℤ), ((32 + c : ℕ) : ℤ)) ∉ onAt (64 + s) :=
            not_mem_onAt_cast (noncorner_blocked_onAt (k := 6) (by decide) (x := r) (by omega) (by omega) (64 + s))
              (Prod.ext rfl (by omega)) rfl
          exact fun h => hno (this.mpr h)
        have hmask : maskL.testBit (34 * r + c) ≠ true := by
          rw [ne_eq, maskL_testBit hr32 hc32]; omega
        by_cases hlt : s < 31
        · rw [stateL_succ_lt hlt]
          simp only [ne_eq, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
          rintro (hstep | heq)
          · rcases (testBit_stepBitboard maskL (stateL s) r c hr1 hc1).mp hstep with h1 | ⟨h2, _⟩
            · exact hprev h1
            · exact hmask h2
          · omega
        · rw [stateL_succ_ge hlt]
          simp only [ne_eq, Nat.testBit_or, Bool.or_eq_true]
          rintro (hstep | hw)
          · rcases (testBit_stepBitboard maskL (stateL s) r c hr1 hc1).mp hstep with h1 | ⟨h2, _⟩
            · exact hprev h1
            · exact hmask h2
          · rw [wallLMask_testBit hr32 hc32] at hw; omega
      exact iff_of_false hoff hbit
    · by_cases hc32' : c = 32
      · subst hc32'
        have hr31 : r ≤ 31 := by omega
        have hmask : maskL.testBit (34 * r + 32) ≠ true := by
          rw [ne_eq, maskL_testBit hr32 le_rfl]; omega
        have hprev_iff : (stateL s).testBit (34 * r + 32) = true ↔ r ≤ s := by
          rw [← hih r 32 hr1 hr32 hc1 le_rfl hsum hne]
          have := boundary_ray_top_onAt (k := 6) (by decide) (s := s) (by omega) (x := r)
          exact (mem_onAt_iff_cast (Prod.ext rfl (by norm_num)) (by omega)).trans this
        by_cases hlt : s < 31
        · have h1 := boundary_ray_top_onAt (k := 6) (by decide) (s := s + 1) (by omega) (x := r)
          have h1' : ((r : ℤ), ((32 + 32 : ℕ) : ℤ)) ∈ onAt (64 + (s + 1)) ↔ r ≤ s + 1 :=
            (mem_onAt_iff_cast (Prod.ext rfl (by norm_num)) (by omega)).trans h1
          rw [h1', stateL_succ_lt hlt]
          simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
          rw [testBit_stepBitboard maskL (stateL s) r 32 hr1 hc1]
          simp only [Bool.eq_false_iff.mpr hmask, Bool.false_eq_true, false_and, or_false, hprev_iff]
          omega
        · have hs31 : s = 31 := by omega
          have hon : ((r : ℤ), ((32 + 32 : ℕ) : ℤ)) ∈ onAt (64 + (s + 1)) := by
            have := (boundary_ray_top_onAt (k := 6) (by decide) (s := 31) (by decide) (x := r)).mpr (by omega)
            exact onAt_mono (by omega : 2 ^ 6 + 31 ≤ 64 + (s + 1))
              (mem_onAt_cast this (Prod.ext rfl (by norm_num)) rfl)
          have hbit : (stateL (s + 1)).testBit (34 * r + 32) = true := by
            rw [stateL_succ_ge hlt]
            simp only [Nat.testBit_or, Bool.or_eq_true]
            left
            rw [testBit_stepBitboard maskL (stateL s) r 32 hr1 hc1]
            left
            exact hprev_iff.mpr (by omega)
          exact iff_of_true hon hbit
      · by_cases hr32' : r = 32
        · subst hr32'
          have hc31 : c ≤ 31 := by omega
          have hmask : maskL.testBit (34 * 32 + c) ≠ true := by
            rw [ne_eq, maskL_testBit le_rfl hc32]; omega
          have hprev : (stateL s).testBit (34 * 32 + c) ≠ true := by
            have hno := not_mem_onAt_cast
              (front_delay_onAt (k := 6) (by decide) s (by omega) 32 (32 + c)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              rfl (by omega : 2 ^ 6 + s = 64 + s)
            intro hb
            exact hno ((hih 32 c hr1 le_rfl hc1 hc32 hsum hne).mpr hb)
          by_cases hlt : s < 31
          · have hno := not_mem_onAt_cast
              (front_delay_onAt (k := 6) (by decide) (s + 1) (by omega) 32 (32 + c)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              rfl (by omega : 2 ^ 6 + (s + 1) = 64 + (s + 1))
            have hbit : (stateL (s + 1)).testBit (34 * 32 + c) ≠ true := by
              rw [stateL_succ_lt hlt]
              simp only [ne_eq, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
              rintro (hstep | heq)
              · rcases (testBit_stepBitboard maskL (stateL s) 32 c hr1 hc1).mp hstep with h1 | ⟨h2, _⟩
                · exact hprev h1
                · exact hmask h2
              · omega
            exact iff_of_false hno hbit
          · have hs31 : s = 31 := by omega
            have hon : (((32 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) ∈ onAt (64 + (s + 1)) :=
              mem_onAt_cast (wall_left_onAt 5 (32 + c) (by omega) (by omega))
                (Prod.ext (by norm_num) rfl) (by omega)
            have hbit : (stateL (s + 1)).testBit (34 * 32 + c) = true := by
              rw [stateL_succ_ge hlt]
              simp only [Nat.testBit_or, Bool.or_eq_true]
              right
              exact (wallLMask_testBit le_rfl hc32).mpr ⟨rfl, hc1, hc31⟩
            exact iff_of_true hon hbit
        · -- Interior cell: 2 <= r <= 31, 2 <= c <= 31, 33 <= r + c
          have hmask : maskL.testBit (34 * r + c) = true :=
            (maskL_testBit hr32 hc32).mpr ⟨hr1, by omega, hc1, by omega, by omega⟩
          have hrhs : (stateL (s + 1)).testBit (34 * r + c) = true ↔
              (stepBitboard maskL (stateL s)).testBit (34 * r + c) = true := by
            by_cases hlt : s < 31
            · rw [stateL_succ_lt hlt]
              simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
              have hne' : 34 * r + c ≠ 34 * (s + 1) + 32 := by omega
              simp [hne']
            · rw [stateL_succ_ge hlt]
              simp only [Nat.testBit_or, Bool.or_eq_true]
              have hnw : wallLMask.testBit (34 * r + c) ≠ true := by
                rw [ne_eq, wallLMask_testBit hr32 hc32]; omega
              simp [hnw]
          rw [hrhs, testBit_stepBitboard maskL (stateL s) r c hr1 hc1,
            show 64 + (s + 1) = (64 + s) + 1 by omega, onAt_succ, mem_next_iff,
            card_neighbors_inter_eq_sum]
          have hself := hih r c hr1 hr32 hc1 hc32 hsum hne
          have h0 : ((r : ℤ) + 1, ((32 + c : ℕ) : ℤ)) ∈ onAt (64 + s) ↔
              (stateL s).testBit (34 * (r + 1) + c) = true :=
            (mem_onAt_iff_cast (Prod.ext (by omega) rfl) rfl).trans
              (hih (r + 1) c (by omega) (by omega) hc1 hc32 (by omega) (by omega))
          have h1 : ((r : ℤ) - 1, ((32 + c : ℕ) : ℤ)) ∈ onAt (64 + s) ↔
              (stateL s).testBit (34 * (r - 1) + c) = true := by
            rw [show (((r : ℤ) - 1, ((32 + c : ℕ) : ℤ)) : Site) = (((r - 1 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) from
              Prod.ext (by omega) rfl]
            exact hih (r - 1) c (by omega) (by omega) hc1 hc32 (by omega) (by omega)
          have h2 : ((r : ℤ), ((32 + c : ℕ) : ℤ) + 1) ∈ onAt (64 + s) ↔
              (stateL s).testBit (34 * r + (c + 1)) = true :=
            (mem_onAt_iff_cast (Prod.ext rfl (by omega)) rfl).trans
              (hih r (c + 1) hr1 hr32 (by omega) (by omega) (by omega) (by omega))
          have h3 : ((r : ℤ), ((32 + c : ℕ) : ℤ) - 1) ∈ onAt (64 + s) ↔
              (stateL s).testBit (34 * r + (c - 1)) = true := by
            rw [show (((r : ℤ), ((32 + c : ℕ) : ℤ) - 1) : Site) = ((r : ℤ), ((32 + (c - 1) : ℕ) : ℤ)) from
              Prod.ext rfl (by omega)]
            exact hih r (c - 1) hr1 hr32 (by omega) (by omega) (by omega) (by omega)
          have h4 : ((r : ℤ) + 1, ((32 + c : ℕ) : ℤ) - 1) ∈ onAt (64 + s) ↔
              (stateL s).testBit (34 * (r + 1) + (c - 1)) = true :=
            (mem_onAt_iff_cast (Prod.ext (by omega) (by omega)) rfl).trans
              (hih (r + 1) (c - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          have h5 : ((r : ℤ) - 1, ((32 + c : ℕ) : ℤ) + 1) ∈ onAt (64 + s) ↔
              (stateL s).testBit (34 * (r - 1) + (c + 1)) = true :=
            (mem_onAt_iff_cast (Prod.ext (by omega) (by omega)) rfl).trans
              (hih (r - 1) (c + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          simp only [hmask, true_and, hself, h0, h1, h2, h3, h4, h5]

lemma stateL_freeze :
    ∀ t : ℕ, 96 ≤ t →
      ∀ r c : ℕ, 1 ≤ r → r ≤ 32 → 1 ≤ c → c ≤ 32 → 32 ≤ r + c → ¬ (r = 32 ∧ c = 32) →
        (((r : ℤ), ((32 + c : ℕ) : ℤ)) ∈ onAt t ↔
          (stateL 32).testBit (34 * r + c) = true) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro ht r c hr1 hr32 hc1 hc32 hsum hne
    rcases eq_or_lt_of_le ht with heq | hlt
    · exact (mem_onAt_iff_cast rfl (by omega)).trans
        (stateL_equiv 32 le_rfl r c hr1 hr32 hc1 hc32 hsum hne)
    · have hih := ih (by omega)
      by_cases hdiag : r + c = 32
      · have hno : ((r : ℤ), ((32 + c : ℕ) : ℤ)) ∉ onAt (t + 1) :=
          not_mem_onAt_cast (noncorner_blocked_onAt (k := 6) (by decide) (x := r) (by omega) (by omega) (t + 1))
            (Prod.ext rfl (by omega)) rfl
        have hbit : (stateL 32).testBit (34 * r + c) ≠ true := by
          have := stateL_equiv 32 le_rfl r c hr1 hr32 hc1 hc32 hsum hne
          have hno96 : ((r : ℤ), ((32 + c : ℕ) : ℤ)) ∉ onAt (64 + 32) :=
            not_mem_onAt_cast (noncorner_blocked_onAt (k := 6) (by decide) (x := r) (by omega) (by omega) (64 + 32))
              (Prod.ext rfl (by omega)) rfl
          exact fun h => hno96 (this.mpr h)
        exact iff_of_false hno hbit
      · by_cases hc32' : c = 32
        · subst hc32'
          have h96 : ((r : ℤ), ((32 + 32 : ℕ) : ℤ)) ∈ onAt 96 := by
            have := (boundary_ray_top_onAt (k := 6) (by decide) (s := 31) (by decide) (x := r)).mpr (by omega)
            exact onAt_mono (by decide : 2 ^ 6 + 31 ≤ 96)
              (mem_onAt_cast this (Prod.ext rfl (by norm_num)) rfl)
          have hbit : (stateL 32).testBit (34 * r + 32) = true :=
            (stateL_equiv 32 le_rfl r 32 hr1 hr32 hc1 le_rfl hsum hne).mp
              (mem_onAt_cast h96 rfl (by decide))
          exact iff_of_true (onAt_mono (by omega) h96) hbit
        · by_cases hr32' : r = 32
          · subst hr32'
            have h96 : (((32 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) ∈ onAt 96 :=
              mem_onAt_cast (wall_left_onAt 5 (32 + c) (by omega) (by omega))
                (Prod.ext (by norm_num) rfl) (by decide)
            have hbit : (stateL 32).testBit (34 * 32 + c) = true :=
              (stateL_equiv 32 le_rfl 32 c hr1 le_rfl hc1 hc32 hsum hne).mp
                (mem_onAt_cast h96 rfl (by decide))
            exact iff_of_true (onAt_mono (by omega) h96) hbit
          · have hmask : maskL.testBit (34 * r + c) = true :=
              (maskL_testBit hr32 hc32).mpr ⟨hr1, by omega, hc1, by omega, by omega⟩
            rw [← fixpoint_L, testBit_stepBitboard maskL (stateL 32) r c hr1 hc1,
              onAt_succ, mem_next_iff, card_neighbors_inter_eq_sum]
            have hself := hih r c hr1 hr32 hc1 hc32 hsum hne
            have h0 : ((r : ℤ) + 1, ((32 + c : ℕ) : ℤ)) ∈ onAt t ↔
                (stateL 32).testBit (34 * (r + 1) + c) = true :=
              (mem_onAt_iff_cast (Prod.ext (by omega) rfl) rfl).trans
                (hih (r + 1) c (by omega) (by omega) hc1 hc32 (by omega) (by omega))
            have h1 : ((r : ℤ) - 1, ((32 + c : ℕ) : ℤ)) ∈ onAt t ↔
                (stateL 32).testBit (34 * (r - 1) + c) = true := by
              rw [show (((r : ℤ) - 1, ((32 + c : ℕ) : ℤ)) : Site) = (((r - 1 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) from
                Prod.ext (by omega) rfl]
              exact hih (r - 1) c (by omega) (by omega) hc1 hc32 (by omega) (by omega)
            have h2 : ((r : ℤ), ((32 + c : ℕ) : ℤ) + 1) ∈ onAt t ↔
                (stateL 32).testBit (34 * r + (c + 1)) = true :=
              (mem_onAt_iff_cast (Prod.ext rfl (by omega)) rfl).trans
                (hih r (c + 1) hr1 hr32 (by omega) (by omega) (by omega) (by omega))
            have h3 : ((r : ℤ), ((32 + c : ℕ) : ℤ) - 1) ∈ onAt t ↔
                (stateL 32).testBit (34 * r + (c - 1)) = true := by
              rw [show (((r : ℤ), ((32 + c : ℕ) : ℤ) - 1) : Site) = ((r : ℤ), ((32 + (c - 1) : ℕ) : ℤ)) from
                Prod.ext rfl (by omega)]
              exact hih r (c - 1) hr1 hr32 (by omega) (by omega) (by omega) (by omega)
            have h4 : ((r : ℤ) + 1, ((32 + c : ℕ) : ℤ) - 1) ∈ onAt t ↔
                (stateL 32).testBit (34 * (r + 1) + (c - 1)) = true :=
              (mem_onAt_iff_cast (Prod.ext (by omega) (by omega)) rfl).trans
                (hih (r + 1) (c - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            have h5 : ((r : ℤ) - 1, ((32 + c : ℕ) : ℤ) + 1) ∈ onAt t ↔
                (stateL 32).testBit (34 * (r - 1) + (c + 1)) = true :=
              (mem_onAt_iff_cast (Prod.ext (by omega) (by omega)) rfl).trans
                (hih (r - 1) (c + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            simp only [hmask, true_and, hself, h0, h1, h2, h3, h4, h5]

lemma stateQ_equiv :
    ∀ s : ℕ, s ≤ 31 →
      ∀ r c : ℕ, r ≤ 32 → c ≤ 32 → ¬ (r = 0 ∧ c = 0) → ¬ (r = 32 ∧ c = 32) →
        ((((32 + r : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) ∈ onAt (96 + s) ↔
          (stateQ s).testBit (34 * r + c) = true) := by
  intro s
  induction s with
  | zero =>
    intro _ r c hr32 hc32 hne0 hne32
    change _ ↔ initQ.testBit (34 * r + c) = true
    rw [initQ_testBit hr32 hc32]
    by_cases hr0 : r = 0
    · subst hr0
      have hon : (((32 + 0 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) ∈ onAt (96 + 0) :=
        mem_onAt_cast (wall_left_onAt 5 (32 + c) (by omega) (by omega))
          (Prod.ext (by norm_num) rfl) (by decide)
      exact iff_of_true hon (Or.inl ⟨rfl, by omega, hc32⟩)
    · by_cases hc0 : c = 0
      · subst hc0
        have hon : (((32 + r : ℕ) : ℤ), ((32 + 0 : ℕ) : ℤ)) ∈ onAt (96 + 0) :=
          mem_onAt_cast (wall_bottom_onAt 5 (32 + r) (by omega) (by omega))
            (Prod.ext rfl (by norm_num)) (by decide)
        exact iff_of_true hon (Or.inr ⟨rfl, by omega, hr32⟩)
      · have hno_rhs : ¬ ((r = 0 ∧ 1 ≤ c ∧ c ≤ 32) ∨ (c = 0 ∧ 1 ≤ r ∧ r ≤ 32)) := by omega
        have hoff : (((32 + r : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) ∉ onAt (96 + 0) := by
          by_cases hr32' : r = 32
          · subst hr32'
            have := (boundary_ray_right_onAt (k := 6) (by decide) (s := 32) (by decide) (y := 32 + c)).not.mpr (by omega)
            exact not_mem_onAt_cast this (Prod.ext (by norm_num) rfl) (by decide)
          · by_cases hc32' : c = 32
            · subst hc32'
              have := (boundary_ray_top_onAt (k := 6) (by decide) (s := 32) (by decide) (x := 32 + r)).not.mpr (by omega)
              exact not_mem_onAt_cast this (Prod.ext rfl (by norm_num)) (by decide)
            · exact not_mem_onAt_cast
                (front_delay_onAt (k := 6) (by decide) 32 (by decide) (32 + r) (32 + c)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                rfl (by decide)
        exact iff_of_false hoff hno_rhs
  | succ s ih =>
    intro hs r c hr32 hc32 hne0 hne32
    have hih := ih (by omega)
    by_cases hr0 : r = 0
    · subst hr0
      have hon : (((32 + 0 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) ∈ onAt (96 + (s + 1)) :=
        onAt_mono (by omega : 2 ^ 6 + 2 ^ 5 ≤ 96 + (s + 1))
          (mem_onAt_cast (wall_left_onAt 5 (32 + c) (by omega) (by omega)) (Prod.ext (by norm_num) rfl) rfl)
      have hprev : (stateQ s).testBit (34 * 0 + c) = true := by
        have hon0 : (((32 + 0 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) ∈ onAt (96 + s) :=
          onAt_mono (by omega : 2 ^ 6 + 2 ^ 5 ≤ 96 + s)
            (mem_onAt_cast (wall_left_onAt 5 (32 + c) (by omega) (by omega)) (Prod.ext (by norm_num) rfl) rfl)
        exact (hih 0 c (by decide) hc32 hne0 hne32).mp hon0
      have hbit : (stateQ (s + 1)).testBit (34 * 0 + c) = true := by
        rw [stateQ_succ]; unfold stepBitboard
        simp only [Nat.testBit_or, Bool.or_eq_true]
        exact Or.inl (Or.inl (Or.inl hprev))
      exact iff_of_true hon hbit
    · by_cases hc0 : c = 0
      · subst hc0
        have hon : (((32 + r : ℕ) : ℤ), ((32 + 0 : ℕ) : ℤ)) ∈ onAt (96 + (s + 1)) :=
          onAt_mono (by omega : 2 ^ 6 + 2 ^ 5 ≤ 96 + (s + 1))
            (mem_onAt_cast (wall_bottom_onAt 5 (32 + r) (by omega) (by omega)) (Prod.ext rfl (by norm_num)) rfl)
        have hprev : (stateQ s).testBit (34 * r + 0) = true := by
          have hon0 : (((32 + r : ℕ) : ℤ), ((32 + 0 : ℕ) : ℤ)) ∈ onAt (96 + s) :=
            onAt_mono (by omega : 2 ^ 6 + 2 ^ 5 ≤ 96 + s)
              (mem_onAt_cast (wall_bottom_onAt 5 (32 + r) (by omega) (by omega)) (Prod.ext rfl (by norm_num)) rfl)
          exact (hih r 0 hr32 (by decide) hne0 hne32).mp hon0
        have hbit : (stateQ (s + 1)).testBit (34 * r + 0) = true := by
          rw [stateQ_succ]; unfold stepBitboard
          simp only [Nat.testBit_or, Bool.or_eq_true]
          exact Or.inl (Or.inl (Or.inl hprev))
        exact iff_of_true hon hbit
      · by_cases hr32' : r = 32
        · subst hr32'
          have h1 := boundary_ray_right_onAt (k := 6) (by decide) (s := 32 + (s + 1)) (by omega) (y := 32 + c)
          have h1' : (((32 + 32 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) ∈ onAt (96 + (s + 1)) ↔ c ≤ s + 1 := by
            rw [show (((32 + 32 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) = (((2 ^ 6 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) from
              Prod.ext (by norm_num) rfl, show (96 + (s + 1) : ℕ) = 2 ^ 6 + (32 + (s + 1)) by omega, h1]
            omega
          have hprev_iff : (stateQ s).testBit (34 * 32 + c) = true ↔ c ≤ s := by
            rw [← hih 32 c le_rfl hc32 hne0 hne32]
            have h0 := boundary_ray_right_onAt (k := 6) (by decide) (s := 32 + s) (by omega) (y := 32 + c)
            rw [show (((32 + 32 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) = (((2 ^ 6 : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) from
              Prod.ext (by norm_num) rfl, show (96 + s : ℕ) = 2 ^ 6 + (32 + s) by omega, h0]
            omega
          have hmask : maskQ.testBit (34 * 32 + c) ≠ true := by
            rw [ne_eq, maskQ_testBit le_rfl hc32]; omega
          rw [h1', stateQ_succ]
          simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
          rw [testBit_stepBitboard maskQ (stateQ s) 32 c (by decide) (by omega)]
          have hne_top : 34 * 32 + c ≠ 34 * (s + 1) + 32 := by omega
          constructor
          · intro hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl (Or.inr rfl)
            · exact Or.inl (Or.inl (Or.inl (hprev_iff.mpr (by omega))))
          · rintro ((hstep | heq1) | heq2)
            · rcases hstep with hp | ⟨hm, _⟩
              · have := hprev_iff.mp hp; omega
              · exact absurd hm hmask
            · omega
            · exact absurd heq2 hne_top
        · by_cases hc32' : c = 32
          · subst hc32'
            have h1 := boundary_ray_top_onAt (k := 6) (by decide) (s := 32 + (s + 1)) (by omega) (x := 32 + r)
            have h1' : (((32 + r : ℕ) : ℤ), ((32 + 32 : ℕ) : ℤ)) ∈ onAt (96 + (s + 1)) ↔ r ≤ s + 1 := by
              rw [show (((32 + r : ℕ) : ℤ), ((32 + 32 : ℕ) : ℤ)) = (((32 + r : ℕ) : ℤ), ((2 ^ 6 : ℕ) : ℤ)) from
                Prod.ext rfl (by norm_num), show (96 + (s + 1) : ℕ) = 2 ^ 6 + (32 + (s + 1)) by omega, h1]
              omega
            have hprev_iff : (stateQ s).testBit (34 * r + 32) = true ↔ r ≤ s := by
              rw [← hih r 32 hr32 le_rfl hne0 hne32]
              have h0 := boundary_ray_top_onAt (k := 6) (by decide) (s := 32 + s) (by omega) (x := 32 + r)
              rw [show (((32 + r : ℕ) : ℤ), ((32 + 32 : ℕ) : ℤ)) = (((32 + r : ℕ) : ℤ), ((2 ^ 6 : ℕ) : ℤ)) from
                Prod.ext rfl (by norm_num), show (96 + s : ℕ) = 2 ^ 6 + (32 + s) by omega, h0]
              omega
            have hmask : maskQ.testBit (34 * r + 32) ≠ true := by
              rw [ne_eq, maskQ_testBit hr32 le_rfl]; omega
            rw [h1', stateQ_succ]
            simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
            rw [testBit_stepBitboard maskQ (stateQ s) r 32 (by omega) (by decide)]
            have hne_right : 34 * r + 32 ≠ 34 * 32 + (s + 1) := by omega
            constructor
            · intro hle
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact Or.inr rfl
              · exact Or.inl (Or.inl (Or.inl (hprev_iff.mpr (by omega))))
            · rintro ((hstep | heq1) | heq2)
              · rcases hstep with hp | ⟨hm, _⟩
                · have := hprev_iff.mp hp; omega
                · exact absurd hm hmask
              · exact absurd heq1 hne_right
              · omega
          · -- Interior cell: 1 <= r <= 31, 1 <= c <= 31
            have hr1 : 1 ≤ r := by omega
            have hc1 : 1 ≤ c := by omega
            have hmask : maskQ.testBit (34 * r + c) = true :=
              (maskQ_testBit hr32 hc32).mpr ⟨hr1, by omega, hc1, by omega⟩
            have hrhs : (stateQ (s + 1)).testBit (34 * r + c) = true ↔
                (stepBitboard maskQ (stateQ s)).testBit (34 * r + c) = true := by
              rw [stateQ_succ]
              simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
              have hne1 : 34 * r + c ≠ 34 * 32 + (s + 1) := by omega
              have hne2 : 34 * r + c ≠ 34 * (s + 1) + 32 := by omega
              simp [hne1, hne2]
            rw [hrhs, testBit_stepBitboard maskQ (stateQ s) r c hr1 hc1,
              show 96 + (s + 1) = (96 + s) + 1 by omega, onAt_succ, mem_next_iff,
              card_neighbors_inter_eq_sum]
            have hself := hih r c hr32 hc32 hne0 hne32
            have h0 : (((32 + r : ℕ) : ℤ) + 1, ((32 + c : ℕ) : ℤ)) ∈ onAt (96 + s) ↔
                (stateQ s).testBit (34 * (r + 1) + c) = true :=
              (mem_onAt_iff_cast (Prod.ext (by omega) rfl) rfl).trans
                (hih (r + 1) c (by omega) hc32 (by omega) (by omega))
            have h1 : (((32 + r : ℕ) : ℤ) - 1, ((32 + c : ℕ) : ℤ)) ∈ onAt (96 + s) ↔
                (stateQ s).testBit (34 * (r - 1) + c) = true := by
              rw [show ((((32 + r : ℕ) : ℤ) - 1, ((32 + c : ℕ) : ℤ)) : Site) =
                (((32 + (r - 1) : ℕ) : ℤ), ((32 + c : ℕ) : ℤ)) from Prod.ext (by omega) rfl]
              exact hih (r - 1) c (by omega) hc32 (by omega) (by omega)
            have h2 : (((32 + r : ℕ) : ℤ), ((32 + c : ℕ) : ℤ) + 1) ∈ onAt (96 + s) ↔
                (stateQ s).testBit (34 * r + (c + 1)) = true :=
              (mem_onAt_iff_cast (Prod.ext rfl (by omega)) rfl).trans
                (hih r (c + 1) hr32 (by omega) (by omega) (by omega))
            have h3 : (((32 + r : ℕ) : ℤ), ((32 + c : ℕ) : ℤ) - 1) ∈ onAt (96 + s) ↔
                (stateQ s).testBit (34 * r + (c - 1)) = true := by
              rw [show ((((32 + r : ℕ) : ℤ), ((32 + c : ℕ) : ℤ) - 1) : Site) =
                (((32 + r : ℕ) : ℤ), ((32 + (c - 1) : ℕ) : ℤ)) from Prod.ext rfl (by omega)]
              exact hih r (c - 1) hr32 (by omega) (by omega) (by omega)
            have h4 : (((32 + r : ℕ) : ℤ) + 1, ((32 + c : ℕ) : ℤ) - 1) ∈ onAt (96 + s) ↔
                (stateQ s).testBit (34 * (r + 1) + (c - 1)) = true :=
              (mem_onAt_iff_cast (Prod.ext (by omega) (by omega)) rfl).trans
                (hih (r + 1) (c - 1) (by omega) (by omega) (by omega) (by omega))
            have h5 : (((32 + r : ℕ) : ℤ) - 1, ((32 + c : ℕ) : ℤ) + 1) ∈ onAt (96 + s) ↔
                (stateQ s).testBit (34 * (r - 1) + (c + 1)) = true :=
              (mem_onAt_iff_cast (Prod.ext (by omega) (by omega)) rfl).trans
                (hih (r - 1) (c + 1) (by omega) (by omega) (by omega) (by omega))
            simp only [hmask, true_and, hself, h0, h1, h2, h3, h4, h5]

lemma card_filter_countDiagL (g : ℕ) :
    ∀ n : ℕ, ((Finset.range n).filter (fun i => g.testBit (34 * (28 + i) + (31 - i)) = true)).card =
      countDiagL g n := by
  intro n
  induction n with
  | zero => simp [countDiagL]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, countDiagL]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
    · rw [ih]; omega

lemma card_filter_countDiagQ (g : ℕ) :
    ∀ n : ℕ, ((Finset.range n).filter (fun i => g.testBit (34 * (1 + i) + (26 - i)) = true)).card =
      countDiagQ g n := by
  intro n
  induction n with
  | zero => simp [countDiagQ]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, countDiagQ]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
    · rw [ih]; omega

lemma M_6_28 : M 6 28 = 24 := by
  rw [M_eq_onAt]
  let P : ℕ → Prop := fun x =>
    ((x : ℤ), ((2 ^ 6 + 28 - 1 : ℕ) : ℤ) - (x : ℤ)) ∈ onAt (2 ^ (6 + 1) - 1)
  classical
  change ((Finset.Ico 28 (2 ^ 6)).filter P).card = 24
  have hpart : Finset.Ico 28 (2 ^ 6) =
      Finset.Ico 28 32 ∪ ({32} ∪ (Finset.Ico 33 59 ∪ ({59} ∪ Finset.Ico 60 64))) := by
    ext x
    simp only [mem_Ico, mem_union, mem_singleton]
    omega
  rw [hpart,
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (by decide)),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (by decide)),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (by decide)),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (by decide))]
  have hc1 : ((Finset.Ico 28 32).filter P).card = 3 := by
    have hbij : ((Finset.Ico 28 32).filter P).card =
        ((Finset.range 4).filter (fun i => (stateL 32).testBit (34 * (28 + i) + (31 - i)) = true)).card := by
      refine Finset.card_bij (fun x _ => x - 28) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_Ico, mem_range, P] at hx ⊢
        refine ⟨by omega, ?_⟩
        have hf := stateL_freeze 127 (by decide) x (59 - x)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hmem' : ((x : ℤ), ((32 + (59 - x) : ℕ) : ℤ)) ∈ onAt 127 :=
          mem_onAt_cast hx.2 (Prod.ext rfl (by omega)) (by decide)
        have hb := hf.mp hmem'
        rwa [show 34 * (28 + (x - 28)) + (31 - (x - 28)) = 34 * x + (59 - x) by omega]
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [mem_filter, mem_Ico] at hx₁ hx₂; omega
      · intro i hi
        simp only [mem_filter, mem_range] at hi
        refine ⟨28 + i, ?_, by omega⟩
        simp only [mem_filter, mem_Ico, P]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hf := stateL_freeze 127 (by decide) (28 + i) (31 - i)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hm := hf.mpr hi.2
        exact mem_onAt_cast hm (Prod.ext rfl (by omega)) (by decide)
    rw [hbij, card_filter_countDiagL, count_L_val]
  have hc2 : (({32} : Finset ℕ).filter P).card = 1 := by
    have h32 : P 32 := by
      have hw := onAt_mono (by decide : 2 ^ 6 + 2 ^ 5 ≤ 2 ^ 7 - 1) (wall_left_onAt 5 59 (by decide) (by decide))
      exact mem_onAt_cast hw (by decide) (by decide)
    simp only [Finset.filter_singleton, if_pos h32, Finset.card_singleton]
  have hc3 : ((Finset.Ico 33 59).filter P).card = 16 := by
    have hbij : ((Finset.Ico 33 59).filter P).card =
        ((Finset.range 26).filter (fun i => (stateQ 31).testBit (34 * (1 + i) + (26 - i)) = true)).card := by
      refine Finset.card_bij (fun x _ => x - 33) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_Ico, mem_range, P] at hx ⊢
        refine ⟨by omega, ?_⟩
        have hq := stateQ_equiv 31 le_rfl (x - 32) (59 - x)
          (by omega) (by omega) (by omega) (by omega)
        have hmem' : (((32 + (x - 32) : ℕ) : ℤ), ((32 + (59 - x) : ℕ) : ℤ)) ∈ onAt (96 + 31) :=
          mem_onAt_cast hx.2 (Prod.ext (by omega) (by omega)) (by decide)
        have hb := hq.mp hmem'
        rwa [show 34 * (1 + (x - 33)) + (26 - (x - 33)) = 34 * (x - 32) + (59 - x) by omega]
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [mem_filter, mem_Ico] at hx₁ hx₂; omega
      · intro i hi
        simp only [mem_filter, mem_range] at hi
        refine ⟨33 + i, ?_, by omega⟩
        simp only [mem_filter, mem_Ico, P]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hq := stateQ_equiv 31 le_rfl (1 + i) (26 - i)
          (by omega) (by omega) (by omega) (by omega)
        have hm := hq.mpr hi.2
        exact mem_onAt_cast hm (Prod.ext (by omega) (by omega)) (by decide)
    rw [hbij, card_filter_countDiagQ, count_Q_val]
  have hc4 : (({59} : Finset ℕ).filter P).card = 1 := by
    have h59 : P 59 := by
      have hw := onAt_mono (by decide : 2 ^ 6 + 2 ^ 5 ≤ 2 ^ 7 - 1) (wall_bottom_onAt 5 59 (by decide) (by decide))
      exact mem_onAt_cast hw (by decide) (by decide)
    simp only [Finset.filter_singleton, if_pos h59, Finset.card_singleton]
  have hc5 : ((Finset.Ico 60 64).filter P).card = 3 := by
    have hbij : ((Finset.Ico 60 64).filter P).card = ((Finset.Ico 28 32).filter P).card := by
      refine Finset.card_bij (fun x _ => 91 - x) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_Ico, P] at hx ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hsw := (mem_onAt_swap (2 ^ (6 + 1) - 1) (x : ℤ) (((2 ^ 6 + 28 - 1 : ℕ) : ℤ) - (x : ℤ))).mpr hx.2
        exact mem_onAt_cast hsw (Prod.ext (by omega) (by omega)) rfl
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [mem_filter, mem_Ico] at hx₁ hx₂; omega
      · intro y hy
        simp only [mem_filter, mem_Ico, P] at hy
        refine ⟨91 - y, ?_, by omega⟩
        simp only [mem_filter, mem_Ico, P]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hsw := (mem_onAt_swap (2 ^ (6 + 1) - 1) (y : ℤ) (((2 ^ 6 + 28 - 1 : ℕ) : ℤ) - (y : ℤ))).mpr hy.2
        exact mem_onAt_cast hsw (Prod.ext (by omega) (by omega)) rfl
    rw [hbij, hc1]
  rw [hc1, hc2, hc3, hc4, hc5]

lemma a_92 : a 92 = 68 := by
  have h := a_add_eq_onAt (k := 6) (r := 28) (by decide) (by decide) (by decide)
  rw [show 2 ^ 6 + 28 = 92 by decide, show 2 ^ 6 - 1 = 63 by decide, row28_at_63, M_6_28] at h
  exact h

lemma M_even_const : ∀ n : ℕ, 1 ≤ n → M (n + 5) (2 ^ (n + 5) - 36) = 24 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    by_cases hn0 : n = 0
    · subst hn0
      simpa using M_6_28
    · have hpow : 64 ≤ 2 ^ (n + 5) := by
        calc 64 = 2 ^ 6 := by decide
          _ ≤ 2 ^ (n + 5) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow2 : 2 ^ (n + 6) = 2 ^ (n + 5) + 2 ^ (n + 5) := by rw [pow_succ]; omega
      have heq : 2 ^ (n + 1 + 5) - 36 = 2 ^ (n + 5) + (2 ^ (n + 5) - 36) := by
        rw [show n + 1 + 5 = n + 6 by omega]; omega
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, heq,
        M_shift (m := n + 5) (r' := 2 ^ (n + 5) - 36) (by omega) (by omega) (by omega)]
      exact ih (by omega)

lemma a_even_contact : ∀ n : ℕ, 1 ≤ n → a (2 ^ (n + 5) - 36) = 23 * 2 ^ n - 24 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    by_cases hn0 : n = 0
    · subst hn0
      simpa using a_28
    · by_cases hn1 : n = 1
      · subst hn1
        simpa using a_92
      · have hn2 : 2 ≤ n := by omega
        have hpow4 : 64 ≤ 2 ^ (n + 4) := by
          calc 64 = 2 ^ 6 := by decide
            _ ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow5 : 2 ^ (n + 5) = 2 ^ (n + 4) + 2 ^ (n + 4) := by rw [pow_succ]; omega
        have hpow6 : 2 ^ (n + 6) = 2 ^ (n + 5) + 2 ^ (n + 5) := by rw [pow_succ]; omega
        have h2n : 4 ≤ 2 ^ n := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
        have heq : 2 ^ (n + 1 + 5) - 36 = 2 ^ (n + 5) + (2 ^ (n + 5) - 36) := by
          rw [show n + 1 + 5 = n + 6 by omega]; omega
        rw [heq, a_split (k := n + 5) (r := 2 ^ (n + 5) - 36) (by omega)
          (by rw [show n + 5 - 1 = n + 4 by omega]; omega) (by omega),
          ih (by omega), M_even_const n (by omega), pow_succ]
        omega

end A334164H1

theorem OMA.solution : OMA.R_oeis_a334164_R1.H1 := fun n hn =>
  ⟨A334164H1.a_pow2_add_one n hn, A334164H1.a_odd_contact n hn, A334164H1.a_even_contact n hn⟩
