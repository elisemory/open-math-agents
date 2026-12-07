import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R3

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R3.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R3
-- Credit: @elisemory

/-!
# Abel / kernel integrability for the log-gamma theta profile

For any `m : ℕ` and sequence `a : ℕ → ℂ` with `a 0 = 0` whose partial sums
`S n = ∑ k ∈ Finset.range (n + 1), a k` satisfy `Summable (fun n ↦ ‖S n‖ / (n + 1) ^ 2)`,
the theta series `x ↦ ∑' n, a n * W (n * x)` is integrable on `(0, 1]`, where
`W x = ∫ u : Fin m → ℝ, exp (-(x * exp (-∑ i, u i) + ∑ i, exp (u i)))`.

We prove:
1. Using the product envelope `∏ i, exp (2 * u i - exp (u i))`, `W` is continuous, nonnegative,
   antitone, and satisfies `W x ≤ C / x ^ 2` on `(0, ∞)`.
2. By Tonelli's theorem and the one-dimensional integral `∫ t, exp (t - exp t) = 1`, `W` has unit
   mass on `(0, ∞)`: `∫ x in Ioi 0, W x = 1`.
3. By change of variables, for `k ≥ 1`, `∫ x in Ioi 0, (W (k * x) - W ((k + 1) * x)) = 1 / (k * (k + 1)) ≤ 2 / (k + 1) ^ 2`.
4. By Abel summation and `S N * W (N * x) → 0`, for every `x > 0`,
   `∑' n, a n * W (n * x) = ∑' k, S k * (W (k * x) - W ((k + 1) * x))`.
5. Integrating term-by-term with Tonelli on `(0, 1]` yields finite integral and measurability.
-/

namespace WeakBSDAbelKernel

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

private lemma exp_jacobian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) :
    Integrable (fun t : ℝ ↦ Real.exp t • f (Real.exp t)) ↔ IntegrableOn f (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn f
  simpa only [image_univ, Real.range_exp, integrableOn_univ, abs_of_pos (Real.exp_pos _)] using h.symm

private lemma exp_neg_le_inv_sq {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  apply (le_div_iff₀ (pow_pos hy 2)).2
  rw [Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos y)).2
  have h := Real.pow_div_factorial_le_exp y hy.le 2
  norm_num [Nat.factorial] at h
  linarith only [h]

private noncomputable def inner (m : ℕ) (x : ℝ) (u : Fin m → ℝ) : ℝ :=
  Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

private noncomputable def W (m : ℕ) (x : ℝ) : ℝ :=
  ∫ u : Fin m → ℝ, inner m x u

private noncomputable def env (m : ℕ) (u : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, Real.exp (2 * u i - Real.exp (u i))

private lemma integrable_env (m : ℕ) : Integrable (env m) := by
  have hg : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      Real.GammaIntegral_convergent (s := 2) (by norm_num)
  have hf : Integrable (fun t : ℝ ↦ Real.exp (2 * t - Real.exp t)) := by
    refine ((exp_jacobian _).mpr hg).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, two_mul, sub_eq_add_neg, Real.exp_add]
    ring
  rw [volume_pi]
  exact Integrable.fintype_prod (fun _ ↦ hf)

private lemma inner_bound (m : ℕ) {x : ℝ} (hx : 0 < x) (u : Fin m → ℝ) :
    ‖inner m x u‖ ≤ (2 / x ^ 2) * env m u := by
  let S : ℝ := ∑ i, u i
  let T : ℝ := ∑ i, Real.exp (u i)
  have he : env m u = Real.exp (2 * S) * Real.exp (-T) := by
    dsimp only [env]
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_add_neg, Real.exp_add]
  have hy := exp_neg_le_inv_sq (y := x * Real.exp (-S)) (by positivity)
  change ‖Real.exp (-(x * Real.exp (-S) + T))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_add, Real.exp_add, he]
  calc
    Real.exp (-(x * Real.exp (-S))) * Real.exp (-T)
        ≤ (2 / (x * Real.exp (-S)) ^ 2) * Real.exp (-T) :=
      mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
    _ = (2 / x ^ 2) * (Real.exp (2 * S) * Real.exp (-T)) := by
      rw [Real.exp_neg, show Real.exp (2 * S) = Real.exp S ^ 2 by
        rw [two_mul, Real.exp_add, pow_two]]
      field_simp [hx.ne', (Real.exp_pos S).ne']

private lemma integrable_inner (m : ℕ) {x : ℝ} (hx : 0 < x) : Integrable (inner m x) := by
  have hcont : Continuous (inner m x) := by unfold inner; fun_prop
  exact ((integrable_env m).const_mul (2 / x ^ 2)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (inner_bound m hx))

private lemma W_nonneg (m : ℕ) (x : ℝ) : 0 ≤ W m x :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma W_le_bound (m : ℕ) {x : ℝ} (hx : 0 < x) :
    W m x ≤ (2 * ∫ u, env m u) / x ^ 2 := by
  have hM : Integrable (fun u ↦ (2 / x ^ 2) * env m u) := (integrable_env m).const_mul _
  calc
    W m x ≤ ∫ u, (2 / x ^ 2) * env m u :=
      integral_mono (integrable_inner m hx) hM fun u ↦ (le_abs_self _).trans (inner_bound m hx u)
    _ = (2 * ∫ u, env m u) / x ^ 2 := by
      rw [integral_const_mul]; ring

private lemma W_antitoneOn (m : ℕ) : AntitoneOn (W m) (Ioi 0) := by
  intro x hx y hy hxy
  refine integral_mono (integrable_inner m hy) (integrable_inner m hx) fun u ↦ ?_
  dsimp only [inner]
  apply Real.exp_le_exp.mpr
  have hpos : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
  linarith [mul_le_mul_of_nonneg_right hxy hpos.le]

private lemma continuousOn_W (m : ℕ) : ContinuousOn (W m) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  let δ : ℝ := x / 2
  have hδ : 0 < δ := half_pos hx'
  have hlt : δ < x := by dsimp [δ]; linarith
  have henv0 : ∀ u : Fin m → ℝ, 0 ≤ env m u :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have h : ContinuousOn (W m) (Ici δ) := by
    change ContinuousOn (fun y ↦ ∫ u, inner m y u) (Ici δ)
    apply continuousOn_of_dominated (bound := fun u ↦ (2 / δ ^ 2) * env m u)
    · exact fun y _ ↦ (by unfold inner; fun_prop : Continuous (inner m y)).aestronglyMeasurable
    · intro y hy
      refine Eventually.of_forall fun u ↦ (inner_bound m (hδ.trans_le hy) u).trans
        (mul_le_mul_of_nonneg_right ?_ (henv0 u))
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hδ.le hy 2)
    · exact (integrable_env m).const_mul _
    · refine Eventually.of_forall fun u ↦ Continuous.continuousOn ?_
      unfold inner
      fun_prop
  exact ((h x hlt.le).continuousAt (Ici_mem_nhds hlt)).continuousWithinAt

private lemma lintegral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * x))) = ENNReal.ofReal c⁻¹ := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hval : ∫ x in Ioi (0 : ℝ), Real.exp (-c * x) = c⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]
    simp [div_eq_mul_inv]
  have hcongr : ∀ x : ℝ, Real.exp (-(c * x)) = Real.exp (-c * x) := fun x ↦ by ring_nf
  simp_rw [hcongr]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hval]

private lemma integral_exp_sub_exp :
    ∫ t : ℝ, Real.exp (t - Real.exp t) = 1 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.exp (-Real.exp s))
      (Real.exp (t - Real.exp t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp s) (-Real.exp t) t :=
      (Real.hasDerivAt_exp t).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.exp s))
        (Real.exp (-Real.exp t) * (-Real.exp t)) t := h1.exp
    have heq : -(Real.exp (-Real.exp t) * (-Real.exp t)) = Real.exp (t - Real.exp t) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [← heq]
    exact h2.neg
  have hbot : Tendsto (fun s : ℝ ↦ -Real.exp (-Real.exp s)) atBot (𝓝 (-1)) := by
    have h1 : Tendsto (fun s : ℝ ↦ -Real.exp s) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.neg
    have h2 : Tendsto (fun s : ℝ ↦ -Real.exp (-Real.exp s)) atBot (𝓝 (-Real.exp 0)) :=
      ((Real.continuous_exp.tendsto 0).comp h1).neg
    simpa using h2
  have htop : Tendsto (fun s : ℝ ↦ -Real.exp (-Real.exp s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ -Real.exp s) atTop atBot :=
      tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
    have h2 : Tendsto (fun s : ℝ ↦ -Real.exp (-Real.exp s)) atTop (𝓝 (-0)) :=
      (Real.tendsto_exp_atBot.comp h1).neg
    simpa using h2
  have hint : Integrable (fun t : ℝ ↦ Real.exp (t - Real.exp t)) := by
    have hg : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    refine ((exp_jacobian _).mpr hg).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, sub_eq_add_neg, Real.exp_add]
  have h := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  linarith

private lemma lintegral_W_Ioi (m : ℕ) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (W m x) = 1 := by
  have hstep1 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (W m x) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u : Fin m → ℝ, ENNReal.ofReal (inner m x u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    exact ofReal_integral_eq_lintegral_ofReal (integrable_inner m hx)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [hstep1]
  have hmeas : AEMeasurable (Function.uncurry fun (x : ℝ) (u : Fin m → ℝ) ↦
      ENNReal.ofReal (inner m x u))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin m → ℝ))) := by
    have hcont : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ inner m p.1 p.2) := by
      unfold inner; fun_prop
    exact (ENNReal.continuous_ofReal.comp hcont).measurable.aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  have hinner : ∀ u : Fin m → ℝ,
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (inner m x u) =
        ENNReal.ofReal (∏ i : Fin m, Real.exp (u i - Real.exp (u i))) := by
    intro u
    let c : ℝ := Real.exp (-(∑ i, u i))
    let d : ℝ := Real.exp (-(∑ i, Real.exp (u i)))
    have hc : 0 < c := Real.exp_pos _
    have hfac : ∀ x : ℝ, ENNReal.ofReal (inner m x u) =
        ENNReal.ofReal d * ENNReal.ofReal (Real.exp (-(c * x))) := by
      intro x
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      dsimp only [inner, c, d]
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hfac]
    have hfm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(c * x)))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (-(c * x)))).measurable
    rw [lintegral_const_mul _ hfm]
    rw [lintegral_exp_neg_mul_Ioi hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    dsimp only [c, d]
    rw [← Real.exp_neg, neg_neg, ← Real.exp_add, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib]
    ring
  simp_rw [hinner]
  have hg : Integrable (fun t : ℝ ↦ Real.exp (t - Real.exp t)) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    refine ((exp_jacobian _).mpr h0).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, sub_eq_add_neg, Real.exp_add]
  have hprod_int : Integrable (fun u : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (u i - Real.exp (u i))) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ ↦ hg)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
    (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
  have hprod_val : ∫ u : Fin m → ℝ, ∏ i : Fin m, Real.exp (u i - Real.exp (u i)) = 1 := by
    rw [integral_fintype_prod_volume_eq_pow (ι := Fin m) (fun t : ℝ ↦ Real.exp (t - Real.exp t)),
      integral_exp_sub_exp, one_pow]
  rw [hprod_val, ENNReal.ofReal_one]

private lemma integrableOn_W_Ioi (m : ℕ) : IntegrableOn (W m) (Ioi 0) := by
  refine ⟨(continuousOn_W m).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ x in Ioi (0 : ℝ), ‖W m x‖ₑ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (W m x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.enorm_eq_ofReal (W_nonneg m x)]
  rw [hcongr, lintegral_W_Ioi m]
  exact ENNReal.one_lt_top

private lemma integral_W_Ioi (m : ℕ) : ∫ x in Ioi (0 : ℝ), W m x = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrableOn_W_Ioi m)
    (Eventually.of_forall fun _ ↦ W_nonneg m _)
  rw [lintegral_W_Ioi m, ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ W_nonneg m _) zero_le_one).mp h

private lemma integral_W_mul_Ioi (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ W m (c * x)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), W m (c * x) = c⁻¹ := by
  have himg : (fun x : ℝ ↦ c * x) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact mul_pos hc hx
    · intro hy; exact ⟨c⁻¹ * y, mul_pos (inv_pos.mpr hc) hy, by field_simp [hc.ne']⟩
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := fun x : ℝ ↦ c * x) (f' := fun _ ↦ c) measurableSet_Ioi
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)
    (mul_right_injective₀ hc.ne').injOn (W m)
  rw [himg] at h1
  have hint_smul : IntegrableOn (fun x : ℝ ↦ |c| • W m (c * x)) (Ioi 0) := h1.mp (integrableOn_W_Ioi m)
  have hint : IntegrableOn (fun x : ℝ ↦ W m (c * x)) (Ioi 0) := by
    have h2 : IntegrableOn (fun x : ℝ ↦ c⁻¹ * (|c| • W m (c * x))) (Ioi 0) :=
      hint_smul.const_mul c⁻¹
    refine h2.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, abs_of_pos hc]
    field_simp [hc.ne']
  refine ⟨hint, ?_⟩
  have hchg := integral_comp_mul_left_Ioi (W m) (0 : ℝ) hc
  rw [mul_zero, integral_W_Ioi m, smul_eq_mul, mul_one] at hchg
  exact hchg

private lemma lintegral_W_diff_Ioc_le (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x)) ≤
      ENNReal.ofReal (2 / ((k + 1 : ℝ) ^ 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hint1, hval1⟩ := integral_W_mul_Ioi m hk_pos
  obtain ⟨hint2, hval2⟩ := integral_W_mul_Ioi m hk1_pos
  have hsub_int : IntegrableOn (fun x : ℝ ↦ W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x)) (Ioi 0) :=
    hint1.sub hint2
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x) := by
    intro x hx
    have hx' : 0 < x := hx
    have hle : (k : ℝ) * x ≤ ((k + 1 : ℕ) : ℝ) * x := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact mul_le_mul_of_nonneg_right this hx'.le
    exact sub_nonneg.mpr (W_antitoneOn m (mul_pos hk_pos hx') (mul_pos hk1_pos hx') hle)
  have hsub_val : ∫ x in Ioi (0 : ℝ), (W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x)) =
      (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
    rw [integral_sub hint1 hint2, hval1, hval2]
  have hIoc_sub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun x hx ↦ hx.1
  calc
    ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x))
        ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x)) :=
      lintegral_mono_set hIoc_sub
    _ = ENNReal.ofReal (∫ x in Ioi (0 : ℝ), (W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsub_int
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnonneg))]
    _ = ENNReal.ofReal ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by rw [hsub_val]
    _ ≤ ENNReal.ofReal (2 / ((k + 1 : ℝ) ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      push_cast
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpos : (0 : ℝ) < (k : ℝ) * (k + 1 : ℝ) ^ 2 := by positivity
      rw [inv_sub_inv hk_pos.ne' (by linarith)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

private lemma abel_partial_sum (a g : ℕ → ℂ) (ha0 : a 0 = 0) :
    ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), a n * g n =
      (∑ k ∈ Finset.range (N + 1), a k) * g N +
      ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range (k + 1), a j) * (g k - g (k + 1)) := by
  intro N
  induction N with
  | zero => simp [ha0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k ↦ (∑ j ∈ Finset.range (k + 1), a j) * (g k - g (k + 1))),
      Finset.sum_range_succ a (N + 1)]
    ring

private lemma summable_norm_div_sq {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable (fun n : ℕ ↦ ‖∑ k ∈ Finset.range (n + 1), a k‖ / ((n + 1 : ℝ) ^ 2))) :
    Summable (fun n : ℕ ↦ ‖a n‖ / ((n : ℝ) ^ 2)) := by
  let S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k
  have hshift : Summable (fun n : ℕ ↦ ‖S (n - 1)‖ / ((n : ℝ) ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    simpa [S] using hS
  have hdom : Summable (fun n : ℕ ↦ 4 * (‖S n‖ / ((n + 1 : ℝ) ^ 2)) + ‖S (n - 1)‖ / ((n : ℝ) ^ 2)) :=
    (hS.mul_left 4).add hshift
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hdom
  rcases n with _ | n
  · simp [ha0]
  · have ha_eq : a (n + 1) = S (n + 1) - S n := by
      dsimp [S]
      rw [Finset.sum_range_succ]
      ring
    have htri : ‖a (n + 1)‖ ≤ ‖S (n + 1)‖ + ‖S n‖ := by
      rw [ha_eq]
      exact norm_sub_le _ _
    have h1 : ‖a (n + 1)‖ / (((n + 1 : ℕ) : ℝ) ^ 2) ≤
        ‖S (n + 1)‖ / (((n + 1 : ℕ) : ℝ) ^ 2) + ‖S n‖ / (((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri (by positivity)
    have h2 : ‖S (n + 1)‖ / (((n + 1 : ℕ) : ℝ) ^ 2) ≤
        4 * (‖S (n + 1)‖ / ((((n + 1 : ℕ) : ℝ) + 1) ^ 2)) := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (((n + 1 : ℕ) : ℝ) ^ 2) := by nlinarith
      nlinarith [norm_nonneg (S (n + 1))]
    have h3 : ‖a (n + 1)‖ / (((n + 1 : ℕ) : ℝ) ^ 2) ≤
        4 * (‖S (n + 1)‖ / ((((n + 1 : ℕ) : ℝ) + 1) ^ 2)) + ‖S n‖ / (((n + 1 : ℕ) : ℝ) ^ 2) := by
      linarith
    simpa [Nat.add_sub_cancel] using h3

private lemma tsum_abel_eq (m : ℕ) {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS : Summable (fun n : ℕ ↦ ‖∑ k ∈ Finset.range (n + 1), a k‖ / ((n + 1 : ℝ) ^ 2)))
    {x : ℝ} (hx : 0 < x) :
    let S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k
    (∑' n : ℕ, a n * (W m (n * x) : ℂ)) =
      ∑' k : ℕ, S k * (((W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ) := by
  intro S
  let C : ℝ := 2 * ∫ u, env m u
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hsum_a : Summable (fun n : ℕ ↦ a n * (W m (n * x) : ℂ)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (C / x ^ 2) * (‖a n‖ / ((n : ℝ) ^ 2)))
      ((summable_norm_div_sq ha0 hS).mul_left (C / x ^ 2)) (fun n ↦ ?_)
    rcases n with _ | n
    · simp only [ha0, zero_mul, norm_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, mul_zero, le_refl]
    · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hW0 : 0 ≤ W m (((n + 1 : ℕ) : ℝ) * x) := W_nonneg m _
      have hWb : W m (((n + 1 : ℕ) : ℝ) * x) ≤ C / (((n + 1 : ℕ) : ℝ) * x) ^ 2 :=
        W_le_bound m (mul_pos hn hx)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
      calc
        ‖a (n + 1)‖ * W m (((n + 1 : ℕ) : ℝ) * x)
            ≤ ‖a (n + 1)‖ * (C / (((n + 1 : ℕ) : ℝ) * x) ^ 2) :=
          mul_le_mul_of_nonneg_left hWb (norm_nonneg _)
        _ = (C / x ^ 2) * (‖a (n + 1)‖ / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
          field_simp [hx.ne', hn.ne']
  have hsum_d : Summable (fun k : ℕ ↦
      S k * (((W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ)) := by
    refine Summable.of_norm_bounded
      (g := fun k : ℕ ↦ (4 * C / x ^ 2) * (‖S k‖ / ((k + 1 : ℝ) ^ 2)))
      (hS.mul_left (4 * C / x ^ 2)) (fun k ↦ ?_)
    rcases k with _ | k
    · have hS0 : S 0 = 0 := by simp [S, ha0]
      simp only [hS0, zero_mul, norm_zero, zero_div, mul_zero, le_refl]
    · have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hle : ((k + 1 : ℕ) : ℝ) * x ≤ ((k + 2 : ℕ) : ℝ) * x := by
        have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
        exact mul_le_mul_of_nonneg_right this hx.le
      have hdiff0 : 0 ≤ W m (((k + 1 : ℕ) : ℝ) * x) - W m (((k + 2 : ℕ) : ℝ) * x) :=
        sub_nonneg.mpr (W_antitoneOn m (mul_pos hk hx) (mul_pos hk1 hx) hle)
      have hdiff_le : W m (((k + 1 : ℕ) : ℝ) * x) - W m (((k + 2 : ℕ) : ℝ) * x) ≤
          C / (((k + 1 : ℕ) : ℝ) * x) ^ 2 := by
        linarith [W_le_bound m (mul_pos hk hx), W_nonneg m (((k + 2 : ℕ) : ℝ) * x)]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff0]
      have hsq : ((((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 4 * (((k + 1 : ℕ) : ℝ) ^ 2) := by
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      calc
        ‖S (k + 1)‖ * (W m (((k + 1 : ℕ) : ℝ) * x) - W m (((k + 2 : ℕ) : ℝ) * x))
            ≤ ‖S (k + 1)‖ * (C / (((k + 1 : ℕ) : ℝ) * x) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)
        _ ≤ (4 * C / x ^ 2) * (‖S (k + 1)‖ / ((((k + 1 : ℕ) : ℝ) + 1) ^ 2)) := by
          have hpos1 : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) * x) ^ 2 := by positivity
          have hpos2 : (0 : ℝ) < x ^ 2 * ((((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by positivity
          rw [mul_div_assoc', ← mul_div_mul_comm, div_le_div_iff₀ hpos1 hpos2]
          have : ‖S (k + 1)‖ * C * (x ^ 2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
              4 * C * ‖S (k + 1)‖ * ((((k + 1 : ℕ) : ℝ) * x) ^ 2) := by
            have hCx : 0 ≤ C * ‖S (k + 1)‖ * x ^ 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_left hsq hCx
            linarith
          linarith
  have htail : Tendsto (fun N : ℕ ↦ S N * (W m (N * x) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun N : ℕ ↦ (4 * C / x ^ 2) * (‖S N‖ / ((N + 1 : ℝ) ^ 2)))
        atTop (𝓝 0) := by
      simpa using (hS.tendsto_atTop_zero).const_mul (4 * C / x ^ 2)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hzero
    rcases N with _ | N
    · have hS0 : S 0 = 0 := by simp [S, ha0]
      simp only [hS0, zero_mul, norm_zero, zero_div, mul_zero, le_refl]
    · have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hW0 : 0 ≤ W m (((N + 1 : ℕ) : ℝ) * x) := W_nonneg m _
      have hWb : W m (((N + 1 : ℕ) : ℝ) * x) ≤ C / (((N + 1 : ℕ) : ℝ) * x) ^ 2 :=
        W_le_bound m (mul_pos hN hx)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
      have hsq : ((((N + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 4 * (((N + 1 : ℕ) : ℝ) ^ 2) := by
        have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
        nlinarith
      calc
        ‖S (N + 1)‖ * W m (((N + 1 : ℕ) : ℝ) * x)
            ≤ ‖S (N + 1)‖ * (C / (((N + 1 : ℕ) : ℝ) * x) ^ 2) :=
          mul_le_mul_of_nonneg_left hWb (norm_nonneg _)
        _ ≤ (4 * C / x ^ 2) * (‖S (N + 1)‖ / ((((N + 1 : ℕ) : ℝ) + 1) ^ 2)) := by
          have hpos1 : (0 : ℝ) < (((N + 1 : ℕ) : ℝ) * x) ^ 2 := by positivity
          have hpos2 : (0 : ℝ) < x ^ 2 * ((((N + 1 : ℕ) : ℝ) + 1) ^ 2) := by positivity
          rw [mul_div_assoc', ← mul_div_mul_comm, div_le_div_iff₀ hpos1 hpos2]
          have : ‖S (N + 1)‖ * C * (x ^ 2 * (((N + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
              4 * C * ‖S (N + 1)‖ * ((((N + 1 : ℕ) : ℝ) * x) ^ 2) := by
            have hCx : 0 ≤ C * ‖S (N + 1)‖ * x ^ 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_left hsq hCx
            linarith
          linarith
  have hLHS : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), a n * (W m (n * x) : ℂ))
      atTop (𝓝 (∑' n : ℕ, a n * (W m (n * x) : ℂ))) :=
    (hsum_a.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hRHS : Tendsto (fun N : ℕ ↦
      S N * (W m (N * x) : ℂ) +
        ∑ k ∈ Finset.range N, S k * (((W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ))
      atTop (𝓝 (0 + ∑' k : ℕ, S k * (((W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ))) :=
    htail.add hsum_d.hasSum.tendsto_sum_nat
  rw [zero_add] at hRHS
  have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), a n * (W m (n * x) : ℂ)) =
      fun N : ℕ ↦ S N * (W m (N * x) : ℂ) +
        ∑ k ∈ Finset.range N, S k * (((W m (k * x) - W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ) := by
    ext N
    have h := abel_partial_sum a (fun n ↦ (W m (n * x) : ℂ)) ha0 N
    simpa [S, Complex.ofReal_sub] using h
  rw [heq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end WeakBSDAbelKernel

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R3.H2 := by
  open MeasureTheory Filter Set WeakBSDAbelKernel in
  intro m a ha0 hS W
  change IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (WeakBSDAbelKernel.W m (n * x) : ℂ)) (Ioc 0 1)
  let S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k
  have hmeas_term : ∀ n : ℕ,
      AEStronglyMeasurable (fun x : ℝ ↦ a n * (WeakBSDAbelKernel.W m (n * x) : ℂ))
        (volume.restrict (Ioc 0 1)) := by
    intro n
    rcases n with _ | n
    · simp only [ha0, zero_mul]
      exact aestronglyMeasurable_const
    · have hcont : ContinuousOn (fun x : ℝ ↦ a (n + 1) *
          (WeakBSDAbelKernel.W m (((n + 1 : ℕ) : ℝ) * x) : ℂ)) (Ioc 0 1) := by
        have hW : ContinuousOn (fun x : ℝ ↦ WeakBSDAbelKernel.W m (((n + 1 : ℕ) : ℝ) * x))
            (Ioc 0 1) := by
          refine (continuousOn_W m).comp (continuous_const.mul continuous_id).continuousOn ?_
          intro x hx
          exact mul_pos (by positivity) hx.1
        exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hW)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ∑' n : ℕ, a n * (WeakBSDAbelKernel.W m (n * x) : ℂ))
      (volume.restrict (Ioc 0 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_sum (Finset.range N) fun n _ ↦ hmeas_term n) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hx' : 0 < x := hx.1
    let C : ℝ := 2 * ∫ u, env m u
    have hsum_a : Summable (fun n : ℕ ↦ a n * (WeakBSDAbelKernel.W m (n * x) : ℂ)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (C / x ^ 2) * (‖a n‖ / ((n : ℝ) ^ 2)))
        ((summable_norm_div_sq ha0 hS).mul_left (C / x ^ 2)) (fun n ↦ ?_)
      rcases n with _ | n
      · simp only [ha0, zero_mul, norm_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, div_zero, mul_zero, le_refl]
      · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hW0 : 0 ≤ WeakBSDAbelKernel.W m (((n + 1 : ℕ) : ℝ) * x) := W_nonneg m _
        have hWb : WeakBSDAbelKernel.W m (((n + 1 : ℕ) : ℝ) * x) ≤
            C / (((n + 1 : ℕ) : ℝ) * x) ^ 2 := W_le_bound m (mul_pos hn hx')
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
        calc
          ‖a (n + 1)‖ * WeakBSDAbelKernel.W m (((n + 1 : ℕ) : ℝ) * x)
              ≤ ‖a (n + 1)‖ * (C / (((n + 1 : ℕ) : ℝ) * x) ^ 2) :=
            mul_le_mul_of_nonneg_left hWb (norm_nonneg _)
          _ = (C / x ^ 2) * (‖a (n + 1)‖ / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
            field_simp [hx'.ne', hn.ne']
    simpa only [Finset.sum_apply] using hsum_a.hasSum.tendsto_sum_nat
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hmeas_diff : ∀ k : ℕ,
      AEMeasurable (fun x : ℝ ↦
        ‖S k * (((WeakBSDAbelKernel.W m (k * x) -
          WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ)‖ₑ)
        (volume.restrict (Ioc 0 1)) := by
    intro k
    rcases k with _ | k
    · have hS0 : S 0 = 0 := by simp [S, ha0]
      simp only [hS0, zero_mul, enorm_zero]
      exact aemeasurable_const
    · have hW1 : ContinuousOn (fun x : ℝ ↦ WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x))
          (Ioc 0 1) := by
        refine (continuousOn_W m).comp (continuous_const.mul continuous_id).continuousOn ?_
        intro x hx; exact mul_pos (by positivity) hx.1
      have hW2 : ContinuousOn (fun x : ℝ ↦ WeakBSDAbelKernel.W m (((k + 2 : ℕ) : ℝ) * x))
          (Ioc 0 1) := by
        refine (continuousOn_W m).comp (continuous_const.mul continuous_id).continuousOn ?_
        intro x hx; exact mul_pos (by positivity) hx.1
      have hcont : ContinuousOn (fun x : ℝ ↦
          S (k + 1) * (((WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) -
            WeakBSDAbelKernel.W m (((k + 2 : ℕ) : ℝ) * x) : ℝ)) : ℂ)) (Ioc 0 1) :=
        continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hW1.sub hW2))
      exact (hcont.aestronglyMeasurable measurableSet_Ioc).enorm
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1,
      ‖∑' n : ℕ, a n * (WeakBSDAbelKernel.W m (n * x) : ℂ)‖ₑ ≤
        ∑' k : ℕ, ‖S k * (((WeakBSDAbelKernel.W m (k * x) -
          WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ)‖ₑ := by
    intro x hx
    rw [tsum_abel_eq m ha0 hS hx.1]
    exact enorm_tsum_le_tsum_enorm
  have hterm_le : ∀ k : ℕ,
      ∫⁻ x in Ioc (0 : ℝ) 1,
        ‖S k * (((WeakBSDAbelKernel.W m (k * x) -
          WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ)‖ₑ ≤
      ENNReal.ofReal (2 * (‖S k‖ / ((k + 1 : ℝ) ^ 2))) := by
    intro k
    rcases k with _ | k
    · have hS0 : S 0 = 0 := by simp [S, ha0]
      simp [hS0]
    · have hcongr : ∫⁻ x in Ioc (0 : ℝ) 1,
          ‖S (k + 1) * (((WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) -
            WeakBSDAbelKernel.W m (((k + 2 : ℕ) : ℝ) * x) : ℝ)) : ℂ)‖ₑ =
          ‖S (k + 1)‖ₑ * ∫⁻ x in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) -
              WeakBSDAbelKernel.W m (((k + 2 : ℕ) : ℝ) * x)) := by
        have h1 : ∀ x ∈ Ioc (0 : ℝ) 1,
            ‖S (k + 1) * (((WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) -
              WeakBSDAbelKernel.W m (((k + 2 : ℕ) : ℝ) * x) : ℝ)) : ℂ)‖ₑ =
            ‖S (k + 1)‖ₑ * ENNReal.ofReal (WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) -
              WeakBSDAbelKernel.W m (((k + 2 : ℕ) : ℝ) * x)) := by
          intro x hx
          have hx' : 0 < x := hx.1
          have hle : ((k + 1 : ℕ) : ℝ) * x ≤ ((k + 2 : ℕ) : ℝ) * x := by
            have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
            exact mul_le_mul_of_nonneg_right this hx'.le
          have hnonneg : 0 ≤ WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) -
              WeakBSDAbelKernel.W m (((k + 2 : ℕ) : ℝ) * x) :=
            sub_nonneg.mpr (W_antitoneOn m (mul_pos (by positivity) hx')
              (mul_pos (by positivity) hx') hle)
          rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hnonneg, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
        rw [setLIntegral_congr_fun measurableSet_Ioc h1,
          lintegral_const_mul'' _ (by
            have hW1 : ContinuousOn (fun x : ℝ ↦ WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x))
                (Ioc 0 1) := by
              refine (continuousOn_W m).comp (continuous_const.mul continuous_id).continuousOn ?_
              intro x hx; exact mul_pos (by positivity) hx.1
            have hW2 : ContinuousOn (fun x : ℝ ↦ WeakBSDAbelKernel.W m (((k + 2 : ℕ) : ℝ) * x))
                (Ioc 0 1) := by
              refine (continuousOn_W m).comp (continuous_const.mul continuous_id).continuousOn ?_
              intro x hx; exact mul_pos (by positivity) hx.1
            exact ((hW1.sub hW2).aestronglyMeasurable measurableSet_Ioc).aemeasurable.ennreal_ofReal)]
      rw [hcongr]
      have hbound := lintegral_W_diff_Ioc_le m (Nat.succ_pos k)
      calc
        ‖S (k + 1)‖ₑ * ∫⁻ x in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) -
              WeakBSDAbelKernel.W m (((k + 2 : ℕ) : ℝ) * x))
            ≤ ‖S (k + 1)‖ₑ * ENNReal.ofReal (2 / ((((k + 1 : ℕ) : ℝ) + 1) ^ 2)) :=
          mul_le_mul_right hbound _
        _ = ENNReal.ofReal (2 * (‖S (k + 1)‖ / ((((k + 1 : ℕ) : ℝ) + 1) ^ 2))) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          congr 1
          ring
  calc
    ∫⁻ x in Ioc (0 : ℝ) 1, ‖∑' n : ℕ, a n * (WeakBSDAbelKernel.W m (n * x) : ℂ)‖ₑ
        ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ∑' k : ℕ,
            ‖S k * (((WeakBSDAbelKernel.W m (k * x) -
              WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ)‖ₑ :=
      setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
    _ = ∑' k : ℕ, ∫⁻ x in Ioc (0 : ℝ) 1,
            ‖S k * (((WeakBSDAbelKernel.W m (k * x) -
              WeakBSDAbelKernel.W m (((k + 1 : ℕ) : ℝ) * x) : ℝ)) : ℂ)‖ₑ :=
      lintegral_tsum hmeas_diff
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (‖S k‖ / ((k + 1 : ℝ) ^ 2))) :=
      ENNReal.tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' k : ℕ, 2 * (‖S k‖ / ((k + 1 : ℝ) ^ 2))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hS.mul_left 2)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top
