module

public import GenericTypeI.AppE.SpectralAndMixed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Appendix E: closing `prop:spectral-collar` and `prop:mixed-kernel`

Formalizes `prop:spectral-collar` (`paper/generic-type-i.tex`, v1.0, lines 29166--29235,
`PropSpectralCollarStatement`), proves a formal counterexample to the quantifier-swapped
`PropMixedKernelStatement` (`GenericTypeI/Statements/Appendices.lean`, lines 1515--1537), and
unconditionally proves the faithfully repaired `PropMixedKernelStatementFixed` plus the conjugate
heat PDE and terminal weak convergence clauses of `prop:mixed-kernel`
(`paper/generic-type-i.tex`, v1.0, lines 29236--29320).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace GenericTypeI

open MeasureTheory Filter
open DifferentialGeometry.Analysis.Gaussian
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff RealInnerProductSpace

local instance closeSphereMeasurable : MeasurableSpace SpatialNeckSphere :=
  DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1

local instance closeSphereBorel : BorelSpace SpatialNeckSphere := ⟨rfl⟩

private lemma integrable_cast_measurableSpace {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : Integrable f μ) :
    Integrable f (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) := by
  cases hm
  exact hf

/-- The round-cylinder volume is the product of the sphere area measure and Lebesgue measure,
up to the measurable-space cast used in the statement layer. -/
lemma cylVolume_eq_prod :
    cylVolume =
      cast (congrArg (fun m : MeasurableSpace (SpatialNeckSphere × ℝ) =>
        @Measure (SpatialNeckSphere × ℝ) m)
        (BorelSpace.measurable_eq (α := SpatialNeckSphere × ℝ)))
      ((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
        (M := SpatialNeckSphere)
        (DifferentialGeometry.scaleMetric 2 two_pos_real
          (DifferentialGeometry.Geometry.roundMetric
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))).prod (volume : Measure ℝ)) := by
  let h : SmoothRiemannianMetric (𝓡 2) SpatialNeckSphere :=
    DifferentialGeometry.scaleMetric 2 two_pos_real
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hinner : ∀ (y : SpatialNeckSphere) (s : ℝ)
      (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner (y, s) (v, a) (w, c)
        = h.inner y v w + a * c := by
    intro y s v w a c
    exact DifferentialGeometry.Geometry.Metric.cylinderMetric_inner h (y, s) (v, a) (w, c)
  rw [cylVolume, appCylMetric_eq_roundCylinderMetric,
    DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_product_real_of_inner_eq
      (I := 𝓡 2) h _ hinner]

/-- The concrete bump is supported in the open interval `(1/4, 3/4)`, strictly inside the
collar `(0,1)`. -/
theorem collarEta_support' (t : ℝ) (ht : collarEta t ≠ 0) : 1 / 4 < t ∧ t < 3 / 4 := by
  have hφ : collarProfile (8 * (t - 1 / 2)) ≠ 0 := ht
  have hχ : collarBump (8 * (t - 1 / 2)) ≠ 0 := by
    intro h
    apply hφ
    unfold collarProfile
    rw [h, mul_zero]
  have hmem : 8 * (t - 1 / 2) ∈ Function.support collarBump := hχ
  rw [collarBump.support_eq] at hmem
  have hdist : |8 * (t - 1 / 2)| < 2 := by
    simpa [collarBump, Real.dist_eq] using hmem
  constructor
  · rcases lt_or_ge 0 (8 * (t - 1 / 2)) with h | h
    · rw [abs_of_nonneg (le_of_lt h)] at hdist
      linarith
    · rw [abs_of_nonpos h] at hdist
      linarith
  · rcases lt_or_ge 0 (8 * (t - 1 / 2)) with h | h
    · rw [abs_of_nonneg (le_of_lt h)] at hdist
      linarith
    · rw [abs_of_nonpos h] at hdist
      linarith

/-- The concrete bump vanishes outside `(1/4, 3/4)`. -/
theorem collarEta_eq_zero_of_not_support (y : ℝ)
    (hy : ¬ (1 / 4 < y ∧ y < 3 / 4)) : collarEta y = 0 := by
  by_contra h
  exact hy (collarEta_support' y h)

private lemma deriv_eq_zero_of_eventuallyEq_zero {f : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] 0) : deriv f x = 0 := by
  have hd : HasDerivAt f 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h
  simpa using hd.deriv

/-- The first derivative of the bump vanishes to the left of `1/4`. -/
theorem collarEta_deriv_eq_zero_of_lt_quarter (x : ℝ) (hx : x < 1 / 4) :
    deriv collarEta x = 0 := by
  apply deriv_eq_zero_of_eventuallyEq_zero
  filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
  have hy' : y < 1 / 4 := hy
  exact collarEta_eq_zero_of_not_support y (by
    intro h
    linarith)

/-- The first derivative of the bump vanishes to the right of `3/4`. -/
theorem collarEta_deriv_eq_zero_of_three_quarter_lt (x : ℝ) (hx : 3 / 4 < x) :
    deriv collarEta x = 0 := by
  apply deriv_eq_zero_of_eventuallyEq_zero
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  have hy' : 3 / 4 < y := hy
  exact collarEta_eq_zero_of_not_support y (by
    intro h
    linarith)

/-- The second derivative of the bump vanishes to the left of `1/4`. -/
theorem collarEta_second_deriv_eq_zero_of_lt_quarter (x : ℝ) (hx : x < 1 / 4) :
    deriv (deriv collarEta) x = 0 := by
  apply deriv_eq_zero_of_eventuallyEq_zero
  filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
  exact collarEta_deriv_eq_zero_of_lt_quarter y hy

/-- The second derivative of the bump vanishes to the right of `3/4`. -/
theorem collarEta_second_deriv_eq_zero_of_three_quarter_lt (x : ℝ) (hx : 3 / 4 < x) :
    deriv (deriv collarEta) x = 0 := by
  apply deriv_eq_zero_of_eventuallyEq_zero
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact collarEta_deriv_eq_zero_of_three_quarter_lt y hy

/-- The third derivative of the bump vanishes to the left of `1/4`. -/
theorem collarEta_third_deriv_eq_zero_of_lt_quarter (x : ℝ) (hx : x < 1 / 4) :
    deriv (deriv (deriv collarEta)) x = 0 := by
  apply deriv_eq_zero_of_eventuallyEq_zero
  filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
  exact collarEta_second_deriv_eq_zero_of_lt_quarter y hy

/-- The third derivative of the bump vanishes to the right of `3/4`. -/
theorem collarEta_third_deriv_eq_zero_of_three_quarter_lt (x : ℝ) (hx : 3 / 4 < x) :
    deriv (deriv (deriv collarEta)) x = 0 := by
  apply deriv_eq_zero_of_eventuallyEq_zero
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact collarEta_second_deriv_eq_zero_of_three_quarter_lt y hy

/-- A continuous function vanishing outside a compact interval has a global absolute bound. -/
lemma exists_abs_bound_of_continuous_of_zero_outside {a b : ℝ}
    {f : ℝ → ℝ} (hf : Continuous f) (hzero : ∀ x : ℝ, x < a ∨ b < x → f x = 0) :
    ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B := by
  have himage : IsCompact (f '' Set.Icc a b) := isCompact_Icc.image hf
  obtain ⟨B, hB⟩ := himage.isBounded.subset_closedBall 0
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc a b
  · have hmem : f x ∈ f '' Set.Icc a b := ⟨x, hx, rfl⟩
    have hdist := hB hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hdist
    exact hdist.trans (le_max_left _ _)
  · have hx' : x < a ∨ b < x := by
      rw [Set.mem_Icc] at hx
      by_cases hxa : x < a
      · exact Or.inl hxa
      · have hxa' : a ≤ x := le_of_not_gt hxa
        have hbx : b < x := by
          by_contra h
          exact hx ⟨hxa', le_of_not_gt h⟩
        exact Or.inr hbx
    rw [hzero x hx']
    simp

lemma collarEta_bound : ∃ B : ℝ, ∀ x : ℝ, |collarEta x| ≤ B := by
  apply exists_abs_bound_of_continuous_of_zero_outside (a := 1 / 4) (b := 3 / 4)
  · exact collarEta_contDiff.continuous
  · intro x hx
    exact collarEta_eq_zero_of_not_support x (by
      intro h
      rcases hx with hx | hx <;> linarith)

lemma collarEta_deriv_bound : ∃ B : ℝ, ∀ x : ℝ, |deriv collarEta x| ≤ B := by
  apply exists_abs_bound_of_continuous_of_zero_outside (a := 1 / 4) (b := 3 / 4)
  · exact collarEta_contDiff.continuous_deriv (by simp)
  · intro x hx
    rcases hx with hx | hx
    · exact collarEta_deriv_eq_zero_of_lt_quarter x hx
    · exact collarEta_deriv_eq_zero_of_three_quarter_lt x hx

lemma collarEta_second_deriv_bound :
    ∃ B : ℝ, ∀ x : ℝ, |deriv (deriv collarEta) x| ≤ B := by
  have hd : ContDiff ℝ ∞ (deriv collarEta) :=
    (contDiff_infty_iff_deriv.mp collarEta_contDiff).2
  apply exists_abs_bound_of_continuous_of_zero_outside (a := 1 / 4) (b := 3 / 4)
  · exact hd.continuous_deriv (by simp)
  · intro x hx
    rcases hx with hx | hx
    · exact collarEta_second_deriv_eq_zero_of_lt_quarter x hx
    · exact collarEta_second_deriv_eq_zero_of_three_quarter_lt x hx

lemma collarEta_third_deriv_bound :
    ∃ B : ℝ, ∀ x : ℝ, |deriv (deriv (deriv collarEta)) x| ≤ B := by
  have hd : ContDiff ℝ ∞ (deriv collarEta) :=
    (contDiff_infty_iff_deriv.mp collarEta_contDiff).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv collarEta)) :=
    (contDiff_infty_iff_deriv.mp hd).2
  apply exists_abs_bound_of_continuous_of_zero_outside (a := 1 / 4) (b := 3 / 4)
  · exact hdd.continuous_deriv (by simp)
  · intro x hx
    rcases hx with hx | hx
    · exact collarEta_third_deriv_eq_zero_of_lt_quarter x hx
    · exact collarEta_third_deriv_eq_zero_of_three_quarter_lt x hx

/-- The amplitude `a = e^{-δL²}` of the collar bump. -/
noncomputable def collarA (δ L : ℝ) : ℝ := Real.exp (-(δ * L ^ 2))

lemma collarA_pos (δ L : ℝ) : 0 < collarA δ L := Real.exp_pos _

/-- First derivative of the concrete collar function. -/
theorem deriv_collarU (δ L x : ℝ) :
    deriv (collarU δ L) x =
      1 + collarA δ L *
        (deriv collarEta (x - L) + deriv collarEta (-x - L)) := by
  have hη : Differentiable ℝ collarEta := collarEta_contDiff.differentiable (by simp)
  have h1 : HasDerivAt (fun y : ℝ => collarEta (y - L)) (deriv collarEta (x - L)) x := by
    have hinner : HasDerivAt (fun y : ℝ => y - L) 1 x :=
      (hasDerivAt_id x).sub_const L
    have h := (hη (x - L)).hasDerivAt.comp x hinner
    rw [mul_one] at h
    change HasDerivAt (fun y : ℝ => collarEta (y - L)) (deriv collarEta (x - L)) x at h
    exact h
  have h2 : HasDerivAt (fun y : ℝ => collarEta (-y - L)) (-deriv collarEta (-x - L)) x := by
    have hinner : HasDerivAt (fun y : ℝ => -y - L) (-1) x := by
      simpa using (hasDerivAt_id x).neg.sub_const L
    have h := (hη (-x - L)).hasDerivAt.comp x hinner
    rw [mul_neg_one] at h
    change HasDerivAt (fun y : ℝ => collarEta (-y - L)) (-deriv collarEta (-x - L)) x at h
    exact h
  have h3 : HasDerivAt (fun y : ℝ => collarEta (y - L) - collarEta (-y - L))
      (deriv collarEta (x - L) + deriv collarEta (-x - L)) x := by
    have h := h1.sub h2
    have hder : deriv collarEta (x - L) - -deriv collarEta (-x - L) =
        deriv collarEta (x - L) + deriv collarEta (-x - L) := by ring
    rw [hder] at h
    change HasDerivAt (fun y : ℝ => collarEta (y - L) - collarEta (-y - L))
      (deriv collarEta (x - L) + deriv collarEta (-x - L)) x at h
    exact h
  have h4 : HasDerivAt (fun y : ℝ =>
      Real.exp (-(δ * L ^ 2)) * (collarEta (y - L) - collarEta (-y - L)))
      (Real.exp (-(δ * L ^ 2)) *
        (deriv collarEta (x - L) + deriv collarEta (-x - L))) x :=
    h3.const_mul _
  have h5 : HasDerivAt (fun y : ℝ => y +
      Real.exp (-(δ * L ^ 2)) * (collarEta (y - L) - collarEta (-y - L)))
      (1 + Real.exp (-(δ * L ^ 2)) *
        (deriv collarEta (x - L) + deriv collarEta (-x - L))) x := by
    have h := (hasDerivAt_id x).add h4
    change HasDerivAt (fun y : ℝ => y +
      Real.exp (-(δ * L ^ 2)) * (collarEta (y - L) - collarEta (-y - L)))
      (1 + Real.exp (-(δ * L ^ 2)) *
        (deriv collarEta (x - L) + deriv collarEta (-x - L))) x at h
    exact h
  change deriv (fun y : ℝ => y + Real.exp (-(δ * L ^ 2)) *
    (collarEta (y - L) - collarEta (-y - L))) x = _
  exact h5.deriv

/-- Second derivative of the concrete collar function. -/
theorem deriv_deriv_collarU (δ L x : ℝ) :
    deriv (deriv (collarU δ L)) x =
      collarA δ L *
        (deriv (deriv collarEta) (x - L) - deriv (deriv collarEta) (-x - L)) := by
  have hη : Differentiable ℝ (deriv collarEta) :=
    (contDiff_infty_iff_deriv.mp collarEta_contDiff).2.differentiable (by simp)
  have h1 : HasDerivAt (fun y : ℝ => deriv collarEta (y - L))
      (deriv (deriv collarEta) (x - L)) x := by
    have hinner : HasDerivAt (fun y : ℝ => y - L) 1 x :=
      (hasDerivAt_id x).sub_const L
    have h := (hη (x - L)).hasDerivAt.comp x hinner
    rw [mul_one] at h
    change HasDerivAt (fun y : ℝ => deriv collarEta (y - L))
      (deriv (deriv collarEta) (x - L)) x at h
    exact h
  have h2 : HasDerivAt (fun y : ℝ => deriv collarEta (-y - L))
      (-deriv (deriv collarEta) (-x - L)) x := by
    have hinner : HasDerivAt (fun y : ℝ => -y - L) (-1) x := by
      simpa using (hasDerivAt_id x).neg.sub_const L
    have h := (hη (-x - L)).hasDerivAt.comp x hinner
    rw [mul_neg_one] at h
    change HasDerivAt (fun y : ℝ => deriv collarEta (-y - L))
      (-deriv (deriv collarEta) (-x - L)) x at h
    exact h
  have h3 : HasDerivAt (fun y : ℝ =>
      deriv collarEta (y - L) + deriv collarEta (-y - L))
      (deriv (deriv collarEta) (x - L) + -deriv (deriv collarEta) (-x - L)) x := by
    have h := h1.add h2
    change HasDerivAt (fun y : ℝ =>
      deriv collarEta (y - L) + deriv collarEta (-y - L))
      (deriv (deriv collarEta) (x - L) + -deriv (deriv collarEta) (-x - L)) x at h
    exact h
  have h4 : HasDerivAt (fun y : ℝ => Real.exp (-(δ * L ^ 2)) *
      (deriv collarEta (y - L) + deriv collarEta (-y - L)))
      (Real.exp (-(δ * L ^ 2)) *
        (deriv (deriv collarEta) (x - L) + -deriv (deriv collarEta) (-x - L))) x :=
    h3.const_mul _
  have h5 : HasDerivAt (fun y : ℝ => 1 + Real.exp (-(δ * L ^ 2)) *
      (deriv collarEta (y - L) + deriv collarEta (-y - L)))
      (0 + Real.exp (-(δ * L ^ 2)) *
        (deriv (deriv collarEta) (x - L) + -deriv (deriv collarEta) (-x - L))) x :=
    (hasDerivAt_const x 1).add h4
  have hderiv : deriv (collarU δ L) = fun y : ℝ => 1 + Real.exp (-(δ * L ^ 2)) *
      (deriv collarEta (y - L) + deriv collarEta (-y - L)) := by
    funext y
    exact deriv_collarU δ L y
  rw [hderiv]
  have hder : 0 + Real.exp (-(δ * L ^ 2)) *
      (deriv (deriv collarEta) (x - L) + -deriv (deriv collarEta) (-x - L)) =
      collarA δ L *
        (deriv (deriv collarEta) (x - L) - deriv (deriv collarEta) (-x - L)) := by
    unfold collarA
    ring
  rw [hder] at h5
  exact h5.deriv

/-- The collar amplitude tends to zero at infinity. -/
lemma tendsto_collarA_zero (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (collarA δ) atTop (𝓝 0) := by
  have h2 : Tendsto (fun L : ℝ => L ^ (2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hsq : Tendsto (fun L : ℝ => L ^ 2) atTop atTop := by
    convert h2 using 1
    ext L
    rw [Real.rpow_two]
  have hmul : Tendsto (fun L : ℝ => δ * L ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop hδ hsq
  have hneg : Tendsto (fun L : ℝ => -(δ * L ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  change Tendsto (fun L : ℝ => Real.exp (-(δ * L ^ 2))) atTop (𝓝 0)
  exact Real.tendsto_exp_atBot.comp hneg

/-- For every `0 < δ`, the derivative of the collar function is at least `1/2` for all
sufficiently large `L` and all `x`. -/
lemma eventually_deriv_collarU_ge_half (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L in atTop, ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv (collarU δ L) x := by
  obtain ⟨B, hB⟩ := collarEta_deriv_bound
  have hB0 : 0 ≤ B := (abs_nonneg (deriv collarEta 0)).trans (hB 0)
  have htend : Tendsto (fun L : ℝ => collarA δ L * (2 * B)) atTop (𝓝 0) := by
    simpa using (tendsto_collarA_zero δ hδ).mul_const (2 * B)
  have hsmall : ∀ᶠ L in atTop, collarA δ L * (2 * B) ≤ 1 / 2 :=
    htend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hsmall] with L hL x
  rw [deriv_collarU]
  have h1 : |deriv collarEta (x - L)| ≤ B := hB _
  have h2 : |deriv collarEta (-x - L)| ≤ B := hB _
  have hle : -(2 * B) ≤
      deriv collarEta (x - L) + deriv collarEta (-x - L) := by
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    linarith
  have ha : 0 ≤ collarA δ L := (collarA_pos δ L).le
  have hmul := mul_le_mul_of_nonneg_left hle ha
  nlinarith

/-- The correction `Q` in `f_L' = x/2 + a Q`, obtained by dividing the defining numerator of
`f_L'` by the collar derivative. -/
noncomputable def collarQ (δ L x : ℝ) : ℝ :=
  (deriv (deriv (collarU δ L)) x + collarU δ L x / 2 -
      x / 2 * deriv (collarU δ L) x) / deriv (collarU δ L) x

/-- The primitive of `Q`, used to write `f_L` without an integral of the quotient. -/
noncomputable def collarH (δ L x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, collarQ δ L s

/-- The unnormalized potential `x²/4 + H`; its derivative is `x/2 + Q`, which is the
paper's defining quotient `(u'' + u/2)/u'`. -/
noncomputable def collarF0 (δ L x : ℝ) : ℝ :=
  x ^ 2 / 4 + collarH δ L x

lemma collarQ_contDiff (δ L : ℝ) (hden : ∀ x : ℝ, deriv (collarU δ L) x ≠ 0) :
    ContDiff ℝ ∞ (collarQ δ L) := by
  have hu : ContDiff ℝ ∞ (collarU δ L) := collarU_contDiff δ L
  have hu1 : ContDiff ℝ ∞ (deriv (collarU δ L)) :=
    (contDiff_infty_iff_deriv.mp hu).2
  have hu2 : ContDiff ℝ ∞ (deriv (deriv (collarU δ L))) :=
    (contDiff_infty_iff_deriv.mp hu1).2
  have hx : ContDiff ℝ ∞ (fun x : ℝ => x / 2) := contDiff_id.div_const 2
  have hnum : ContDiff ℝ ∞ (fun x : ℝ =>
      deriv (deriv (collarU δ L)) x + collarU δ L x / 2 -
        x / 2 * deriv (collarU δ L) x) :=
    (hu2.add (hu.div_const 2)).sub (hx.mul hu1)
  exact hnum.div hu1 hden

lemma collarQ_contDiff_of_ge_half (δ L : ℝ)
    (h : ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv (collarU δ L) x) :
    ContDiff ℝ ∞ (collarQ δ L) := by
  apply collarQ_contDiff δ L
  intro x
  linarith [h x]

lemma continuous_collarQ_of_ge_half (δ L : ℝ)
    (h : ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv (collarU δ L) x) :
    Continuous (collarQ δ L) :=
  (collarQ_contDiff_of_ge_half δ L h).continuous

/-- The primitive `H` is smooth when `Q` is smooth. -/
lemma collarH_contDiff (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L)) :
    ContDiff ℝ ∞ (collarH δ L) := by
  have hcont : Continuous (collarQ δ L) := hQ.continuous
  have hdiff : Differentiable ℝ (collarH δ L) :=
    intervalIntegral.differentiable_integral_of_continuous hcont
  have hderiv : deriv (collarH δ L) = collarQ δ L := by
    funext x
    exact intervalIntegral.deriv_integral_right (hcont.intervalIntegrable 0 x)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  rw [contDiff_infty_iff_deriv]
  exact ⟨hdiff, by rw [hderiv]; exact hQ⟩

lemma collarF0_contDiff (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L)) :
    ContDiff ℝ ∞ (collarF0 δ L) := by
  have hquad : ContDiff ℝ ∞ (fun x : ℝ => x ^ 2 / 4) :=
    (contDiff_id.pow 2).div_const 4
  exact hquad.add (collarH_contDiff δ L hQ)

lemma deriv_collarF0 (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L)) (x : ℝ) :
    deriv (collarF0 δ L) x = x / 2 + collarQ δ L x := by
  have hcont : Continuous (collarQ δ L) := hQ.continuous
  have hquad : deriv (fun y : ℝ => y ^ 2 / 4) x = x / 2 := by
    simpa using deriv_affine_quadratic (0 : ℝ) x
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
    have hd : DifferentiableAt ℝ (fun y : ℝ => y ^ 2 / 4) x := by fun_prop
    have h := hd.hasDerivAt
    rwa [hquad] at h
  have h2 : HasDerivAt (collarH δ L) (collarQ δ L x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have h4 : HasDerivAt (fun y : ℝ => y ^ 2 / 4 + collarH δ L y)
      (x / 2 + collarQ δ L x) x := h1.add h2
  change deriv (fun y : ℝ => y ^ 2 / 4 + collarH δ L y) x = _
  exact h4.deriv

lemma deriv_collarF0_eq_quotient (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L)) (x : ℝ)
    (hden : deriv (collarU δ L) x ≠ 0) :
    deriv (collarF0 δ L) x =
      (deriv (deriv (collarU δ L)) x + collarU δ L x / 2) /
        deriv (collarU δ L) x := by
  rw [deriv_collarF0 δ L hQ x]
  unfold collarQ
  field_simp [hden]
  ring

/-- The defining eigenfunction identity in one dimension. -/
lemma collar_eigen_equation (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hden : ∀ x : ℝ, deriv (collarU δ L) x ≠ 0) (x : ℝ) :
    deriv (deriv (collarU δ L)) x -
        deriv (collarF0 δ L) x * deriv (collarU δ L) x =
      - collarU δ L x / 2 := by
  rw [deriv_collarF0_eq_quotient δ L hQ x (hden x)]
  exact model_collar_ode (collarU δ L) hden x

/-- The bracket multiplying the amplitude in `Q`. -/
noncomputable def collarQBracket (L x : ℝ) : ℝ :=
  deriv (deriv collarEta) (x - L) - deriv (deriv collarEta) (-x - L) +
    (1 / 2) * (collarEta (x - L) - collarEta (-x - L)) -
    (x / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L))

lemma collarQ_eq (δ L x : ℝ) :
    collarQ δ L x = collarA δ L * collarQBracket L x / deriv (collarU δ L) x := by
  unfold collarQ collarQBracket
  rw [deriv_deriv_collarU, deriv_collarU]
  unfold collarU collarA
  field_simp
  ring

lemma collarQBracket_eq_zero (L x : ℝ) (hL : 0 ≤ L)
    (hx : ¬ (L < |x| ∧ |x| < L + 1)) : collarQBracket L x = 0 := by
  have hcases : |x| ≤ L ∨ L + 1 ≤ |x| := by
    by_cases h : L < |x|
    · right
      by_contra hlt
      exact hx ⟨h, lt_of_not_ge hlt⟩
    · left
      exact le_of_not_gt h
  have h1 : x - L < 1 / 4 ∨ 3 / 4 < x - L := by
    rcases hcases with hle | hge
    · left
      have := (abs_le.mp hle).2
      linarith
    · rcases lt_or_ge 0 x with hx0 | hx0
      · right
        have hx' : L + 1 ≤ x := by
          rwa [abs_of_nonneg (le_of_lt hx0)] at hge
        linarith
      · left
        have hx' : L + 1 ≤ -x := by
          rwa [abs_of_nonpos hx0] at hge
        linarith
  have h2 : -x - L < 1 / 4 ∨ 3 / 4 < -x - L := by
    rcases hcases with hle | hge
    · left
      have := (abs_le.mp hle).1
      linarith
    · rcases lt_or_ge 0 x with hx0 | hx0
      · left
        have hx' : L + 1 ≤ x := by
          rwa [abs_of_nonneg (le_of_lt hx0)] at hge
        linarith
      · right
        have hx' : L + 1 ≤ -x := by
          rwa [abs_of_nonpos hx0] at hge
        linarith
  have hη1 : collarEta (x - L) = 0 := by
    rcases h1 with h1 | h1
    · exact collarEta_eq_zero_of_not_support _ (by intro h; linarith)
    · exact collarEta_eq_zero_of_not_support _ (by intro h; linarith)
  have hη2 : collarEta (-x - L) = 0 := by
    rcases h2 with h2 | h2
    · exact collarEta_eq_zero_of_not_support _ (by intro h; linarith)
    · exact collarEta_eq_zero_of_not_support _ (by intro h; linarith)
  have hd1 : deriv collarEta (x - L) = 0 := by
    rcases h1 with h1 | h1
    · exact collarEta_deriv_eq_zero_of_lt_quarter _ h1
    · exact collarEta_deriv_eq_zero_of_three_quarter_lt _ h1
  have hd2 : deriv collarEta (-x - L) = 0 := by
    rcases h2 with h2 | h2
    · exact collarEta_deriv_eq_zero_of_lt_quarter _ h2
    · exact collarEta_deriv_eq_zero_of_three_quarter_lt _ h2
  have hdd1 : deriv (deriv collarEta) (x - L) = 0 := by
    rcases h1 with h1 | h1
    · exact collarEta_second_deriv_eq_zero_of_lt_quarter _ h1
    · exact collarEta_second_deriv_eq_zero_of_three_quarter_lt _ h1
  have hdd2 : deriv (deriv collarEta) (-x - L) = 0 := by
    rcases h2 with h2 | h2
    · exact collarEta_second_deriv_eq_zero_of_lt_quarter _ h2
    · exact collarEta_second_deriv_eq_zero_of_three_quarter_lt _ h2
  unfold collarQBracket
  rw [hη1, hη2, hd1, hd2, hdd1, hdd2]
  ring

lemma collarQ_support (δ L : ℝ) (hL : 0 ≤ L)
    (x : ℝ) (hx : collarQ δ L x ≠ 0) : L < |x| ∧ |x| < L + 1 := by
  by_contra hnot
  apply hx
  rw [collarQ_eq δ L x, collarQBracket_eq_zero L x hL hnot]
  simp

lemma hasDerivAt_comp_sub_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (L x : ℝ) :
    HasDerivAt (fun y : ℝ => f (y - L)) (deriv f (x - L)) x := by
  have hinner : HasDerivAt (fun y : ℝ => y - L) 1 x :=
    (hasDerivAt_id x).sub_const L
  have h := (hf (x - L)).hasDerivAt.comp x hinner
  rw [mul_one] at h
  change HasDerivAt (fun y : ℝ => f (y - L)) (deriv f (x - L)) x at h
  exact h

lemma hasDerivAt_comp_neg_sub_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (L x : ℝ) :
    HasDerivAt (fun y : ℝ => f (-y - L)) (-deriv f (-x - L)) x := by
  have hinner : HasDerivAt (fun y : ℝ => -y - L) (-1) x := by
    simpa using (hasDerivAt_id x).neg.sub_const L
  have h := (hf (-x - L)).hasDerivAt.comp x hinner
  rw [mul_neg_one] at h
  change HasDerivAt (fun y : ℝ => f (-y - L)) (-deriv f (-x - L)) x at h
  exact h

/-- Derivative of the bracket in `Q`. -/
lemma deriv_collarQBracket (L x : ℝ) :
    deriv (collarQBracket L) x =
      deriv (deriv (deriv collarEta)) (x - L) +
        deriv (deriv (deriv collarEta)) (-x - L) -
        (x / 2) * (deriv (deriv collarEta) (x - L) -
          deriv (deriv collarEta) (-x - L)) := by
  have h0 : Differentiable ℝ collarEta := collarEta_contDiff.differentiable (by simp)
  have h1 : Differentiable ℝ (deriv collarEta) :=
    (contDiff_infty_iff_deriv.mp collarEta_contDiff).2.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv (deriv collarEta)) :=
    (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp collarEta_contDiff).2).2.differentiable (by simp)
  have hA := hasDerivAt_comp_sub_const (f := deriv (deriv collarEta)) h2 L x
  have hB := hasDerivAt_comp_neg_sub_const (f := deriv (deriv collarEta)) h2 L x
  have hC1 := hasDerivAt_comp_sub_const (f := collarEta) h0 L x
  have hC2 := hasDerivAt_comp_neg_sub_const (f := collarEta) h0 L x
  have hD1 := hasDerivAt_comp_sub_const (f := deriv collarEta) h1 L x
  have hD2 := hasDerivAt_comp_neg_sub_const (f := deriv collarEta) h1 L x
  have hAB : HasDerivAt (fun y : ℝ =>
      deriv (deriv collarEta) (y - L) - deriv (deriv collarEta) (-y - L))
      (deriv (deriv (deriv collarEta)) (x - L) +
        deriv (deriv (deriv collarEta)) (-x - L)) x := by
    have h := hA.sub hB
    have hder : deriv (deriv (deriv collarEta)) (x - L) -
        -deriv (deriv (deriv collarEta)) (-x - L) =
        deriv (deriv (deriv collarEta)) (x - L) +
          deriv (deriv (deriv collarEta)) (-x - L) := by ring
    rw [hder] at h
    change HasDerivAt (fun y : ℝ =>
      deriv (deriv collarEta) (y - L) - deriv (deriv collarEta) (-y - L))
      (deriv (deriv (deriv collarEta)) (x - L) +
        deriv (deriv (deriv collarEta)) (-x - L)) x at h
    exact h
  have hC : HasDerivAt (fun y : ℝ =>
      (1 / 2) * (collarEta (y - L) - collarEta (-y - L)))
      ((1 / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L))) x := by
    have h := hC1.sub hC2
    have hder : deriv collarEta (x - L) - -deriv collarEta (-x - L) =
        deriv collarEta (x - L) + deriv collarEta (-x - L) := by ring
    rw [hder] at h
    change HasDerivAt (fun y : ℝ => collarEta (y - L) - collarEta (-y - L))
      (deriv collarEta (x - L) + deriv collarEta (-x - L)) x at h
    exact h.const_mul (1 / 2)
  have hD : HasDerivAt (fun y : ℝ =>
      (y / 2) * (deriv collarEta (y - L) + deriv collarEta (-y - L)))
      ((1 / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L)) +
        (x / 2) * (deriv (deriv collarEta) (x - L) -
          deriv (deriv collarEta) (-x - L))) x := by
    have hsum : HasDerivAt (fun y : ℝ =>
        deriv collarEta (y - L) + deriv collarEta (-y - L))
        (deriv (deriv collarEta) (x - L) + -deriv (deriv collarEta) (-x - L)) x := by
      have h := hD1.add hD2
      change HasDerivAt (fun y : ℝ =>
        deriv collarEta (y - L) + deriv collarEta (-y - L))
        (deriv (deriv collarEta) (x - L) + -deriv (deriv collarEta) (-x - L)) x at h
      exact h
    have hx : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
      have hd : DifferentiableAt ℝ (fun y : ℝ => y / 2) x := by fun_prop
      have h := hd.hasDerivAt
      convert h using 1
      simp
    have h := hx.mul hsum
    have hder : (1 / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L)) +
        (x / 2) * (deriv (deriv collarEta) (x - L) +
          -deriv (deriv collarEta) (-x - L)) =
        (1 / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L)) +
          (x / 2) * (deriv (deriv collarEta) (x - L) -
            deriv (deriv collarEta) (-x - L)) := by ring
    rw [hder] at h
    change HasDerivAt (fun y : ℝ =>
      (y / 2) * (deriv collarEta (y - L) + deriv collarEta (-y - L)))
      ((1 / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L)) +
        (x / 2) * (deriv (deriv collarEta) (x - L) -
          deriv (deriv collarEta) (-x - L))) x at h
    exact h
  have hN : HasDerivAt (fun y : ℝ =>
      deriv (deriv collarEta) (y - L) - deriv (deriv collarEta) (-y - L) +
        (1 / 2) * (collarEta (y - L) - collarEta (-y - L)) -
        (y / 2) * (deriv collarEta (y - L) + deriv collarEta (-y - L)))
      (deriv (deriv (deriv collarEta)) (x - L) +
        deriv (deriv (deriv collarEta)) (-x - L) -
        (x / 2) * (deriv (deriv collarEta) (x - L) -
          deriv (deriv collarEta) (-x - L))) x := by
    have h := (hAB.add hC).sub hD
    have hder : deriv (deriv (deriv collarEta)) (x - L) +
        deriv (deriv (deriv collarEta)) (-x - L) +
        (1 / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L)) -
        ((1 / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L)) +
          (x / 2) * (deriv (deriv collarEta) (x - L) -
            deriv (deriv collarEta) (-x - L))) =
        deriv (deriv (deriv collarEta)) (x - L) +
          deriv (deriv (deriv collarEta)) (-x - L) -
          (x / 2) * (deriv (deriv collarEta) (x - L) -
            deriv (deriv collarEta) (-x - L)) := by ring
    rw [hder] at h
    change HasDerivAt (fun y : ℝ =>
      deriv (deriv collarEta) (y - L) - deriv (deriv collarEta) (-y - L) +
        (1 / 2) * (collarEta (y - L) - collarEta (-y - L)) -
        (y / 2) * (deriv collarEta (y - L) + deriv collarEta (-y - L)))
      (deriv (deriv (deriv collarEta)) (x - L) +
        deriv (deriv (deriv collarEta)) (-x - L) -
        (x / 2) * (deriv (deriv collarEta) (x - L) -
          deriv (deriv collarEta) (-x - L))) x at h
    exact h
  change deriv (fun y : ℝ =>
      deriv (deriv collarEta) (y - L) - deriv (deriv collarEta) (-y - L) +
        (1 / 2) * (collarEta (y - L) - collarEta (-y - L)) -
        (y / 2) * (deriv collarEta (y - L) + deriv collarEta (-y - L))) x = _
  exact hN.deriv

lemma abs_sub_le_abs_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc |a - b| = |a + -b| := by ring_nf
    _ ≤ |a| + |-b| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_neg]

lemma collarQBracket_abs_le {B0 B1 B2 : ℝ}
    (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (h1 : ∀ t : ℝ, |deriv collarEta t| ≤ B1)
    (h2 : ∀ t : ℝ, |deriv (deriv collarEta) t| ≤ B2)
    (L x : ℝ) (hL : 0 ≤ L) (hx : |x| ≤ L + 1) :
    |collarQBracket L x| ≤ 2 * B2 + B0 + (L + 1) * B1 := by
  have h0a := h0 (x - L)
  have h0b := h0 (-x - L)
  have h1a := h1 (x - L)
  have h1b := h1 (-x - L)
  have h2a := h2 (x - L)
  have h2b := h2 (-x - L)
  have hA : |deriv (deriv collarEta) (x - L) -
      deriv (deriv collarEta) (-x - L)| ≤ B2 + B2 :=
    (abs_sub_le_abs_add _ _).trans (by linarith)
  have hB : |(1 / 2 : ℝ) * (collarEta (x - L) - collarEta (-x - L))| ≤ B0 := by
    rw [abs_mul]
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hhalf]
    have h := abs_sub_le_abs_add (collarEta (x - L)) (collarEta (-x - L))
    nlinarith
  have hC : |(x / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L))| ≤
      (L + 1) * B1 := by
    rw [abs_mul]
    have hx2 : |x / 2| ≤ (L + 1) / 2 := by
      rw [abs_div]
      norm_num
      linarith
    have hsum : |deriv collarEta (x - L) + deriv collarEta (-x - L)| ≤ B1 + B1 :=
      (abs_add_le _ _).trans (by linarith)
    have hx2nonneg : 0 ≤ |x / 2| := abs_nonneg _
    have hsum_nonneg : 0 ≤ |deriv collarEta (x - L) + deriv collarEta (-x - L)| :=
      abs_nonneg _
    have hup : 0 ≤ (L + 1) / 2 := by positivity
    have := mul_le_mul hx2 hsum hsum_nonneg hup
    nlinarith
  have htot : |deriv (deriv collarEta) (x - L) -
        deriv (deriv collarEta) (-x - L) +
        (1 / 2) * (collarEta (x - L) - collarEta (-x - L)) -
        (x / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L))| ≤
      (B2 + B2) + B0 + (L + 1) * B1 := by
    have h1' : |deriv (deriv collarEta) (x - L) -
          deriv (deriv collarEta) (-x - L) +
          (1 / 2) * (collarEta (x - L) - collarEta (-x - L)) -
          (x / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L))| ≤
        |deriv (deriv collarEta) (x - L) -
            deriv (deriv collarEta) (-x - L) +
            (1 / 2) * (collarEta (x - L) - collarEta (-x - L))| +
          |(x / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L))| := by
      simpa only [abs_neg, sub_eq_add_neg] using
        abs_add_le (deriv (deriv collarEta) (x - L) -
            deriv (deriv collarEta) (-x - L) +
            (1 / 2) * (collarEta (x - L) - collarEta (-x - L)))
          (-((x / 2) * (deriv collarEta (x - L) + deriv collarEta (-x - L))))
    have h2' : |deriv (deriv collarEta) (x - L) -
          deriv (deriv collarEta) (-x - L) +
          (1 / 2) * (collarEta (x - L) - collarEta (-x - L))| ≤
        (B2 + B2) + B0 := by
      have h := abs_add_le (deriv (deriv collarEta) (x - L) -
          deriv (deriv collarEta) (-x - L))
        ((1 / 2) * (collarEta (x - L) - collarEta (-x - L)))
      linarith
    linarith
  unfold collarQBracket
  linarith

/-- Second derivative of the unnormalized potential, in terms of the collar function. -/
lemma deriv_deriv_collarF0_eq (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hden : ∀ x : ℝ, deriv (collarU δ L) x ≠ 0) (x : ℝ) :
    deriv (deriv (collarF0 δ L)) x =
      1 / 2 +
        (deriv (deriv (deriv (collarU δ L))) x * deriv (collarU δ L) x -
          (deriv (deriv (collarU δ L)) x) ^ 2 -
          (collarU δ L x / 2) * deriv (deriv (collarU δ L)) x) /
        (deriv (collarU δ L) x) ^ 2 := by
  have hu : ContDiff ℝ ∞ (collarU δ L) := collarU_contDiff δ L
  have hu1 : ContDiff ℝ ∞ (deriv (collarU δ L)) :=
    (contDiff_infty_iff_deriv.mp hu).2
  have hu2 : ContDiff ℝ ∞ (deriv (deriv (collarU δ L))) :=
    (contDiff_infty_iff_deriv.mp hu1).2
  have hfun : deriv (collarF0 δ L) = fun y : ℝ =>
      (deriv (deriv (collarU δ L)) y + collarU δ L y / 2) /
        deriv (collarU δ L) y := by
    funext y
    exact deriv_collarF0_eq_quotient δ L hQ y (hden y)
  rw [hfun]
  have hnum : HasDerivAt (fun y : ℝ =>
      deriv (deriv (collarU δ L)) y + collarU δ L y / 2)
      (deriv (deriv (deriv (collarU δ L))) x + deriv (collarU δ L) x / 2) x := by
    have h2 : HasDerivAt (deriv (deriv (collarU δ L)))
        (deriv (deriv (deriv (collarU δ L))) x) x :=
      (hu2.differentiable (by simp) x).hasDerivAt
    have h0 : HasDerivAt (collarU δ L) (deriv (collarU δ L) x) x :=
      (hu.differentiable (by simp) x).hasDerivAt
    have h := h2.add (h0.div_const 2)
    change HasDerivAt (fun y : ℝ =>
      deriv (deriv (collarU δ L)) y + collarU δ L y / 2)
      (deriv (deriv (deriv (collarU δ L))) x + deriv (collarU δ L) x / 2) x at h
    exact h
  have hdenat : HasDerivAt (fun y : ℝ => deriv (collarU δ L) y)
      (deriv (deriv (collarU δ L)) x) x :=
    (hu1.differentiable (by simp) x).hasDerivAt
  have hq := hnum.div hdenat (hden x)
  change deriv ((fun y : ℝ => deriv (deriv (collarU δ L)) y + collarU δ L y / 2) /
    fun y : ℝ => deriv (collarU δ L) y) x = _
  rw [hq.deriv]
  field_simp [hden x]
  ring

/-- Third derivative of the concrete collar function. -/
theorem deriv_deriv_deriv_collarU (δ L x : ℝ) :
    deriv (deriv (deriv (collarU δ L))) x =
      collarA δ L *
        (deriv (deriv (deriv collarEta)) (x - L) +
          deriv (deriv (deriv collarEta)) (-x - L)) := by
  have h2 : Differentiable ℝ (deriv (deriv collarEta)) :=
    (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp collarEta_contDiff).2).2.differentiable (by simp)
  have h1 : HasDerivAt (fun y : ℝ => deriv (deriv collarEta) (y - L))
      (deriv (deriv (deriv collarEta)) (x - L)) x :=
    hasDerivAt_comp_sub_const h2 L x
  have h2' : HasDerivAt (fun y : ℝ => deriv (deriv collarEta) (-y - L))
      (-deriv (deriv (deriv collarEta)) (-x - L)) x :=
    hasDerivAt_comp_neg_sub_const h2 L x
  have h3 : HasDerivAt (fun y : ℝ =>
      deriv (deriv collarEta) (y - L) - deriv (deriv collarEta) (-y - L))
      (deriv (deriv (deriv collarEta)) (x - L) +
        deriv (deriv (deriv collarEta)) (-x - L)) x := by
    have h := h1.sub h2'
    have hder : deriv (deriv (deriv collarEta)) (x - L) -
        -deriv (deriv (deriv collarEta)) (-x - L) =
        deriv (deriv (deriv collarEta)) (x - L) +
          deriv (deriv (deriv collarEta)) (-x - L) := by ring
    rw [hder] at h
    change HasDerivAt (fun y : ℝ =>
      deriv (deriv collarEta) (y - L) - deriv (deriv collarEta) (-y - L))
      (deriv (deriv (deriv collarEta)) (x - L) +
        deriv (deriv (deriv collarEta)) (-x - L)) x at h
    exact h
  have h4 : HasDerivAt (fun y : ℝ => collarA δ L *
      (deriv (deriv collarEta) (y - L) - deriv (deriv collarEta) (-y - L)))
      (collarA δ L * (deriv (deriv (deriv collarEta)) (x - L) +
        deriv (deriv (deriv collarEta)) (-x - L))) x :=
    h3.const_mul _
  have hfun : deriv (deriv (collarU δ L)) = fun y : ℝ => collarA δ L *
      (deriv (deriv collarEta) (y - L) - deriv (deriv collarEta) (-y - L)) := by
    funext y
    exact deriv_deriv_collarU δ L y
  rw [hfun]
  exact h4.deriv

lemma collarU_deriv_abs_le {B1 : ℝ} (h1 : ∀ t : ℝ, |deriv collarEta t| ≤ B1)
    (δ L x : ℝ) :
    |deriv (collarU δ L) x| ≤ 1 + collarA δ L * (B1 + B1) := by
  rw [deriv_collarU]
  have hsum : |deriv collarEta (x - L) + deriv collarEta (-x - L)| ≤ B1 + B1 :=
    (abs_add_le _ _).trans (by linarith [h1 (x - L), h1 (-x - L)])
  have ha : 0 ≤ collarA δ L := (collarA_pos δ L).le
  calc
    |1 + collarA δ L * (deriv collarEta (x - L) + deriv collarEta (-x - L))| ≤
        1 + |collarA δ L * (deriv collarEta (x - L) + deriv collarEta (-x - L))| := by
      simpa using abs_add_le (1 : ℝ)
        (collarA δ L * (deriv collarEta (x - L) + deriv collarEta (-x - L)))
    _ = 1 + collarA δ L * |deriv collarEta (x - L) + deriv collarEta (-x - L)| := by
      rw [abs_mul, abs_of_nonneg ha]
    _ ≤ 1 + collarA δ L * (B1 + B1) := by
      have := mul_le_mul_of_nonneg_left hsum ha
      linarith

lemma collarU_second_abs_le {B2 : ℝ}
    (h2 : ∀ t : ℝ, |deriv (deriv collarEta) t| ≤ B2) (δ L x : ℝ) :
    |deriv (deriv (collarU δ L)) x| ≤ collarA δ L * (B2 + B2) := by
  have hbr : |deriv (deriv collarEta) (x - L) -
      deriv (deriv collarEta) (-x - L)| ≤ B2 + B2 :=
    (abs_sub_le_abs_add _ _).trans (by linarith [h2 (x - L), h2 (-x - L)])
  have ha : 0 ≤ collarA δ L := (collarA_pos δ L).le
  calc
    |deriv (deriv (collarU δ L)) x| =
        collarA δ L * |deriv (deriv collarEta) (x - L) -
          deriv (deriv collarEta) (-x - L)| := by
      rw [deriv_deriv_collarU, abs_mul, abs_of_nonneg ha]
    _ ≤ collarA δ L * (B2 + B2) := mul_le_mul_of_nonneg_left hbr ha

lemma collarU_third_abs_le {B3 : ℝ}
    (h3 : ∀ t : ℝ, |deriv (deriv (deriv collarEta)) t| ≤ B3) (δ L x : ℝ) :
    |deriv (deriv (deriv (collarU δ L))) x| ≤ collarA δ L * (B3 + B3) := by
  have hbr : |deriv (deriv (deriv collarEta)) (x - L) +
      deriv (deriv (deriv collarEta)) (-x - L)| ≤ B3 + B3 :=
    (abs_add_le _ _).trans (by linarith [h3 (x - L), h3 (-x - L)])
  have ha : 0 ≤ collarA δ L := (collarA_pos δ L).le
  calc
    |deriv (deriv (deriv (collarU δ L))) x| =
        collarA δ L * |deriv (deriv (deriv collarEta)) (x - L) +
          deriv (deriv (deriv collarEta)) (-x - L)| := by
      rw [deriv_deriv_deriv_collarU, abs_mul, abs_of_nonneg ha]
    _ ≤ collarA δ L * (B3 + B3) := mul_le_mul_of_nonneg_left hbr ha

lemma collarEta_deriv_support (t : ℝ) (ht : deriv collarEta t ≠ 0) :
    1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
  constructor
  · by_contra h
    exact ht (collarEta_deriv_eq_zero_of_lt_quarter t (by linarith))
  · by_contra h
    exact ht (collarEta_deriv_eq_zero_of_three_quarter_lt t (by linarith))

lemma collarEta_second_deriv_support (t : ℝ) (ht : deriv (deriv collarEta) t ≠ 0) :
    1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
  constructor
  · by_contra h
    exact ht (collarEta_second_deriv_eq_zero_of_lt_quarter t (by linarith))
  · by_contra h
    exact ht (collarEta_second_deriv_eq_zero_of_three_quarter_lt t (by linarith))

/-- Away from the collar the bracket, hence `Q`, vanishes. -/
lemma collarQBracket_eq_zero_of_not_collar (L x : ℝ) (hL : 0 ≤ L)
    (hx : |x| ≤ L ∨ L + 1 ≤ |x|) : collarQBracket L x = 0 := by
  apply collarQBracket_eq_zero L x hL
  intro h
  rcases hx with hx | hx
  · linarith [h.1]
  · linarith [h.2]

lemma collarQ_eq_zero_of_not_collar (δ L x : ℝ) (hL : 0 ≤ L)
    (hx : |x| ≤ L ∨ L + 1 ≤ |x|) : collarQ δ L x = 0 := by
  rw [collarQ_eq]
  rw [collarQBracket_eq_zero_of_not_collar L x hL hx]
  simp

/-- The sharp support of `Q`: it is contained in the closed collar
`[L + 1/4, L + 3/4]` in absolute value. -/
lemma collarQ_support_sharp (δ L : ℝ) (hL : 0 ≤ L)
    (x : ℝ) (hx : collarQ δ L x ≠ 0) :
    L + 1 / 4 ≤ |x| ∧ |x| ≤ L + 3 / 4 := by
  have hbracket : collarQBracket L x ≠ 0 := by
    intro h
    apply hx
    rw [collarQ_eq, h]
    simp
  have hsome : deriv (deriv collarEta) (x - L) ≠ 0 ∨
      deriv (deriv collarEta) (-x - L) ≠ 0 ∨
      collarEta (x - L) ≠ 0 ∨ collarEta (-x - L) ≠ 0 ∨
      deriv collarEta (x - L) ≠ 0 ∨ deriv collarEta (-x - L) ≠ 0 := by
    by_contra h
    simp only [not_or, not_ne_iff] at h
    apply hbracket
    unfold collarQBracket
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
    ring
  have hcase : (1 / 4 ≤ x - L ∧ x - L ≤ 3 / 4) ∨
      (1 / 4 ≤ -x - L ∧ -x - L ≤ 3 / 4) := by
    rcases hsome with h | h | h | h | h | h
    · exact Or.inl (collarEta_second_deriv_support _ h)
    · exact Or.inr (collarEta_second_deriv_support _ h)
    · exact Or.inl ⟨(collarEta_support' _ h).1.le, (collarEta_support' _ h).2.le⟩
    · exact Or.inr ⟨(collarEta_support' _ h).1.le, (collarEta_support' _ h).2.le⟩
    · exact Or.inl (collarEta_deriv_support _ h)
    · exact Or.inr (collarEta_deriv_support _ h)
  rcases hcase with h | h
  · have hxpos : 0 ≤ x := by linarith [h.1]
    rw [abs_of_nonneg hxpos]
    constructor <;> linarith
  · have hxneg : x ≤ 0 := by linarith [h.1]
    rw [abs_of_nonpos hxneg]
    constructor <;> linarith

lemma collarQ_eq_zero_of_not_sharp (δ L x : ℝ) (hL : 0 ≤ L)
    (hx : |x| < L + 1 / 4 ∨ L + 3 / 4 < |x|) : collarQ δ L x = 0 := by
  by_contra h
  have hsupp := collarQ_support_sharp δ L hL x h
  rcases hx with hx | hx <;> linarith [hsupp.1, hsupp.2]

lemma collarQ_deriv_eq_zero_of_not_sharp (δ L x : ℝ) (hL : 0 ≤ L)
    (hx : |x| < L + 1 / 4 ∨ L + 3 / 4 < |x|) : deriv (collarQ δ L) x = 0 := by
  apply deriv_eq_zero_of_eventuallyEq_zero
  have hmem : ∀ᶠ y : ℝ in 𝓝 x,
      (|y| < L + 1 / 4 ∨ L + 3 / 4 < |y|) := by
    rcases hx with hx | hx
    · have hε : 0 < (L + 1 / 4 - |x|) / 2 := by linarith
      filter_upwards [Metric.ball_mem_nhds x hε] with y hy
      have hy' : |y - x| < (L + 1 / 4 - |x|) / 2 := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        exact hy
      left
      have : |y| ≤ |x| + |y - x| := by
        calc |y| = |x + (y - x)| := by ring_nf
          _ ≤ |x| + |y - x| := abs_add_le _ _
      linarith
    · have hε : 0 < (|x| - (L + 3 / 4)) / 2 := by linarith
      filter_upwards [Metric.ball_mem_nhds x hε] with y hy
      have hy' : |y - x| < (|x| - (L + 3 / 4)) / 2 := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        exact hy
      right
      have hxy : |x| ≤ |y| + |x - y| := by
        calc |x| = |y + (x - y)| := by ring_nf
          _ ≤ |y| + |x - y| := abs_add_le _ _
      have hsub : |x - y| = |y - x| := abs_sub_comm x y
      rw [hsub] at hxy
      linarith
  filter_upwards [hmem] with y hy
  exact collarQ_eq_zero_of_not_sharp δ L y hL hy

/-- Pointwise bound for the soliton defect on the collar region `|x| ≤ L + 1`. -/
lemma abs_half_sub_half_add_div_sq_le (N D : ℝ) (hD : (1 / 2 : ℝ) ≤ D) :
    |1 / 2 - (1 / 2 + N / D ^ 2)| ≤ 4 * |N| := by
  have hDpos : 0 < D := by linarith
  have hEq : 1 / 2 - (1 / 2 + N / D ^ 2) = -N / D ^ 2 := by ring
  rw [hEq]
  have hEq2 : -N / D ^ 2 = -(N / D ^ 2) := by ring
  rw [hEq2, abs_neg, abs_div]
  have hDsq : |D ^ 2| = D ^ 2 := abs_of_nonneg (sq_nonneg D)
  rw [hDsq, div_le_iff₀ (by positivity : 0 < D ^ 2)]
  have hDsq' : (1 / 4 : ℝ) ≤ D ^ 2 := by nlinarith
  nlinarith [abs_nonneg N]

/-- Pointwise bound for the soliton defect on the collar region `|x| ≤ L + 1`. -/
lemma collarDefect_abs_le_of_collar {B0 B1 B2 B3 : ℝ}
    (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (h1 : ∀ t : ℝ, |deriv collarEta t| ≤ B1)
    (h2 : ∀ t : ℝ, |deriv (deriv collarEta) t| ≤ B2)
    (h3 : ∀ t : ℝ, |deriv (deriv (deriv collarEta)) t| ≤ B3)
    (δ L : ℝ) (hL : 0 ≤ L) (ha1 : collarA δ L ≤ 1)
    (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hden : ∀ x : ℝ, deriv (collarU δ L) x ≠ 0)
    (hD : ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv (collarU δ L) x)
    (x : ℝ) (hx : |x| ≤ L + 1) :
    |1 / 2 - deriv (deriv (collarF0 δ L)) x| ≤
      4 * (3 * (|B0| + |B1| + |B2| + |B3| + 1) +
        10 * (|B0| + |B1| + |B2| + |B3| + 1) ^ 2) *
        (1 + L) * collarA δ L := by
  let M : ℝ := |B0| + |B1| + |B2| + |B3| + 1
  have hM0 : 0 ≤ M := by
    dsimp [M]
    positivity
  have hB0M : B0 ≤ M := by
    have h : |B0| ≤ M := by
      dsimp [M]
      have h1' : 0 ≤ |B1| := abs_nonneg B1
      have h2' : 0 ≤ |B2| := abs_nonneg B2
      have h3' : 0 ≤ |B3| := abs_nonneg B3
      linarith
    linarith [le_abs_self B0]
  have hB1M : B1 ≤ M := by
    have h : |B1| ≤ M := by
      dsimp [M]
      have h0' : 0 ≤ |B0| := abs_nonneg B0
      have h2' : 0 ≤ |B2| := abs_nonneg B2
      have h3' : 0 ≤ |B3| := abs_nonneg B3
      linarith
    linarith [le_abs_self B1]
  have hB2M : B2 ≤ M := by
    have h : |B2| ≤ M := by
      dsimp [M]
      have h0' : 0 ≤ |B0| := abs_nonneg B0
      have h1' : 0 ≤ |B1| := abs_nonneg B1
      have h3' : 0 ≤ |B3| := abs_nonneg B3
      linarith
    linarith [le_abs_self B2]
  have hB3M : B3 ≤ M := by
    have h : |B3| ≤ M := by
      dsimp [M]
      have h0' : 0 ≤ |B0| := abs_nonneg B0
      have h1' : 0 ≤ |B1| := abs_nonneg B1
      have h2' : 0 ≤ |B2| := abs_nonneg B2
      linarith
    linarith [le_abs_self B3]
  have ha0 : 0 ≤ collarA δ L := (collarA_pos δ L).le
  have hu1 : |deriv (collarU δ L) x| ≤ 1 + 2 * M := by
    have h := collarU_deriv_abs_le h1 δ L x
    nlinarith
  have hu2 : |deriv (deriv (collarU δ L)) x| ≤ collarA δ L * (2 * M) := by
    have h := collarU_second_abs_le h2 δ L x
    nlinarith
  have hu3 : |deriv (deriv (deriv (collarU δ L))) x| ≤ collarA δ L * (2 * M) := by
    have h := collarU_third_abs_le h3 δ L x
    nlinarith
  have hu : |collarU δ L x| ≤ (L + 1) + 2 * M := by
    have hηa : |collarEta (x - L)| ≤ B0 := h0 _
    have hηb : |collarEta (-x - L)| ≤ B0 := h0 _
    have hsub : |collarEta (x - L) - collarEta (-x - L)| ≤ B0 + B0 :=
      (abs_sub_le_abs_add _ _).trans (by linarith)
    have hu_eq : collarU δ L x = x + collarA δ L *
        (collarEta (x - L) - collarEta (-x - L)) := rfl
    rw [hu_eq]
    have hx' : |x| ≤ L + 1 := hx
    calc
      |x + collarA δ L * (collarEta (x - L) - collarEta (-x - L))| ≤
          |x| + |collarA δ L * (collarEta (x - L) - collarEta (-x - L))| :=
        abs_add_le _ _
      _ = |x| + collarA δ L * |collarEta (x - L) - collarEta (-x - L)| := by
        rw [abs_mul, abs_of_nonneg ha0]
      _ ≤ (L + 1) + 2 * M := by
        have hm := mul_le_mul_of_nonneg_left hsub ha0
        nlinarith
  have hterm1 : |deriv (deriv (deriv (collarU δ L))) x *
      deriv (collarU δ L) x| ≤
      (collarA δ L * (2 * M)) * (1 + 2 * M) := by
    rw [abs_mul]
    exact mul_le_mul hu3 hu1 (abs_nonneg _) (by positivity)
  have hterm2 : |(deriv (deriv (collarU δ L)) x) ^ 2| ≤
      (collarA δ L * (2 * M)) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hu2 2
  have hterm3 : |(collarU δ L x / 2) * deriv (deriv (collarU δ L)) x| ≤
      (((L + 1) + 2 * M) / 2) * (collarA δ L * (2 * M)) := by
    rw [abs_mul]
    have hhalf : |collarU δ L x / 2| ≤ ((L + 1) + 2 * M) / 2 := by
      rw [abs_div]
      norm_num
      nlinarith
    exact mul_le_mul hhalf hu2 (abs_nonneg _) (by positivity)
  set N : ℝ := deriv (deriv (deriv (collarU δ L))) x * deriv (collarU δ L) x -
    (deriv (deriv (collarU δ L)) x) ^ 2 -
    (collarU δ L x / 2) * deriv (deriv (collarU δ L)) x with hNdef
  have hN : |N| ≤ (collarA δ L * (2 * M)) * (1 + 2 * M) +
      (collarA δ L * (2 * M)) ^ 2 +
      (((L + 1) + 2 * M) / 2) * (collarA δ L * (2 * M)) := by
    have hab : |deriv (deriv (deriv (collarU δ L))) x * deriv (collarU δ L) x -
        (deriv (deriv (collarU δ L)) x) ^ 2|
        ≤ (collarA δ L * (2 * M)) * (1 + 2 * M) +
          (collarA δ L * (2 * M)) ^ 2 := by
      have := abs_sub_le_abs_add
        (deriv (deriv (deriv (collarU δ L))) x * deriv (collarU δ L) x)
        ((deriv (deriv (collarU δ L)) x) ^ 2)
      linarith
    have hN' : N = (deriv (deriv (deriv (collarU δ L))) x *
        deriv (collarU δ L) x - (deriv (deriv (collarU δ L)) x) ^ 2) -
        (collarU δ L x / 2) * deriv (deriv (collarU δ L)) x := by
      rw [hNdef]
    rw [hN']
    have := abs_sub_le_abs_add
      (deriv (deriv (deriv (collarU δ L))) x * deriv (collarU δ L) x -
        (deriv (deriv (collarU δ L)) x) ^ 2)
      ((collarU δ L x / 2) * deriv (deriv (collarU δ L)) x)
    linarith
  have hNbound : |N| ≤ collarA δ L * (3 * M + 10 * M ^ 2) * (1 + L) := by
    have ha1' : collarA δ L ≤ 1 := ha1
    have hL0 : 0 ≤ L := hL
    have hexp : (collarA δ L * (2 * M)) * (1 + 2 * M) +
        (collarA δ L * (2 * M)) ^ 2 +
        (((L + 1) + 2 * M) / 2) * (collarA δ L * (2 * M)) =
        collarA δ L * (2 * M * (1 + 2 * M) + collarA δ L * (4 * M ^ 2) +
          ((L + 1) + 2 * M) * M) := by ring
    rw [hexp] at hN
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    have hinner : 2 * M * (1 + 2 * M) + collarA δ L * (4 * M ^ 2) +
        ((L + 1) + 2 * M) * M ≤ (3 * M + 10 * M ^ 2) * (1 + L) := by
      have h1' : 2 * M * (1 + 2 * M) = 2 * M + 4 * M ^ 2 := by ring
      have h2' : ((L + 1) + 2 * M) * M = (L + 1) * M + 2 * M ^ 2 := by ring
      rw [h1', h2']
      nlinarith [mul_nonneg hM0 hL]
    calc
      |N| ≤ collarA δ L * (2 * M * (1 + 2 * M) + collarA δ L * (4 * M ^ 2) +
          ((L + 1) + 2 * M) * M) := hN
      _ ≤ collarA δ L * ((3 * M + 10 * M ^ 2) * (1 + L)) := by
        exact mul_le_mul_of_nonneg_left hinner ha0
      _ = collarA δ L * (3 * M + 10 * M ^ 2) * (1 + L) := by ring
  rw [deriv_deriv_collarF0_eq δ L hQ hden x]
  have hratio := abs_half_sub_half_add_div_sq_le N (deriv (collarU δ L) x) (hD x)
  have hfinal : |1 / 2 - (1 / 2 + N / (deriv (collarU δ L) x) ^ 2)| ≤ 4 * |N| :=
    hratio
  have hrewrite : 4 * (3 * M + 10 * M ^ 2) =
      4 * (3 * (|B0| + |B1| + |B2| + |B3| + 1) +
        10 * (|B0| + |B1| + |B2| + |B3| + 1) ^ 2) := by
    rfl
  calc
    |1 / 2 - (1 / 2 + N / (deriv (collarU δ L) x) ^ 2)| ≤ 4 * |N| := hfinal
    _ ≤ 4 * (collarA δ L * (3 * M + 10 * M ^ 2) * (1 + L)) := by
      linarith [hNbound]
    _ = 4 * (3 * M + 10 * M ^ 2) * (1 + L) * collarA δ L := by ring
    _ = 4 * (3 * (|B0| + |B1| + |B2| + |B3| + 1) +
        10 * (|B0| + |B1| + |B2| + |B3| + 1) ^ 2) * (1 + L) * collarA δ L := by
      rw [hrewrite]

lemma collarQ_abs_le {B0 B1 B2 : ℝ}
    (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (h1 : ∀ t : ℝ, |deriv collarEta t| ≤ B1)
    (h2 : ∀ t : ℝ, |deriv (deriv collarEta) t| ≤ B2)
    (δ L : ℝ) (hL : 0 ≤ L) (x : ℝ)
    (hD : (1 / 2 : ℝ) ≤ deriv (collarU δ L) x) :
    |collarQ δ L x| ≤ 2 * collarA δ L * (2 * B2 + B0 + (L + 1) * B1) := by
  have hB0 : 0 ≤ B0 := (abs_nonneg (collarEta 0)).trans (h0 0)
  have hB1 : 0 ≤ B1 := (abs_nonneg (deriv collarEta 0)).trans (h1 0)
  have hB2 : 0 ≤ B2 :=
    (abs_nonneg (deriv (deriv collarEta) 0)).trans (h2 0)
  have hinner : 0 ≤ 2 * B2 + B0 + (L + 1) * B1 := by nlinarith
  have hC : 0 ≤ 2 * collarA δ L * (2 * B2 + B0 + (L + 1) * B1) := by
    have ha : 0 ≤ collarA δ L := (collarA_pos δ L).le
    nlinarith [mul_nonneg ha hinner]
  by_cases hx : collarQ δ L x = 0
  · rw [hx]
    simpa using hC
  · have hsupp := collarQ_support δ L hL x hx
    have hxle : |x| ≤ L + 1 := le_of_lt hsupp.2
    have hbr := collarQBracket_abs_le h0 h1 h2 L x hL hxle
    have hDpos : 0 < deriv (collarU δ L) x := by linarith
    have ha0 : 0 ≤ collarA δ L := (collarA_pos δ L).le
    rw [collarQ_eq]
    rw [abs_div, abs_mul, abs_of_nonneg ha0]
    have hDabs : |deriv (collarU δ L) x| = deriv (collarU δ L) x :=
      abs_of_pos hDpos
    rw [hDabs]
    have hdiv : collarA δ L * |collarQBracket L x| / deriv (collarU δ L) x ≤
        collarA δ L * (2 * B2 + B0 + (L + 1) * B1) / (1 / 2) := by
      apply div_le_div₀
      · positivity
      · exact mul_le_mul_of_nonneg_left hbr ha0
      · norm_num
      · exact hD
    calc
      collarA δ L * |collarQBracket L x| / deriv (collarU δ L) x ≤
          collarA δ L * (2 * B2 + B0 + (L + 1) * B1) / (1 / 2) := hdiv
      _ = 2 * collarA δ L * (2 * B2 + B0 + (L + 1) * B1) := by ring

lemma collarQ_integrable (δ L : ℝ) (hL : 0 ≤ L) (hQ : ContDiff ℝ ∞ (collarQ δ L)) :
    Integrable (collarQ δ L) := by
  apply hQ.continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (-L - 3 / 4) (-L - 1 / 4) ∪ Set.Icc (L + 1 / 4) (L + 3 / 4))
  · exact isCompact_Icc.union isCompact_Icc
  · intro x hx
    have hx' : collarQ δ L x ≠ 0 := by simpa [Function.mem_support] using hx
    have hsupp := collarQ_support_sharp δ L hL x hx'
    rcases le_or_gt 0 x with hx0 | hx0
    · right
      rw [abs_of_nonneg hx0] at hsupp
      exact ⟨by linarith [hsupp.1], by linarith [hsupp.2]⟩
    · left
      rw [abs_of_nonpos (le_of_lt hx0)] at hsupp
      exact ⟨by linarith [hsupp.2], by linarith [hsupp.1]⟩

lemma volume_collar_eq_one (L : ℝ) (hL : 0 ≤ L) :
    (volume : Measure ℝ) (Set.Icc (-L - 3 / 4) (-L - 1 / 4) ∪
      Set.Icc (L + 1 / 4) (L + 3 / 4)) = 1 := by
  have hdisj : Disjoint (Set.Icc (-L - 3 / 4) (-L - 1 / 4))
      (Set.Icc (L + 1 / 4) (L + 3 / 4)) := by
    apply Set.disjoint_left.2
    intro x hx1 hx2
    rw [Set.mem_Icc] at hx1 hx2
    linarith
  rw [measure_union hdisj measurableSet_Icc]
  · rw [Real.volume_Icc, Real.volume_Icc]
    have h1 : (-L - 1 / 4) - (-L - 3 / 4) = 1 / 2 := by ring
    have h2 : (L + 3 / 4) - (L + 1 / 4) = 1 / 2 := by ring
    rw [h1, h2]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

lemma integral_abs_collarQ_le {B0 B1 B2 : ℝ}
    (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (h1 : ∀ t : ℝ, |deriv collarEta t| ≤ B1)
    (h2 : ∀ t : ℝ, |deriv (deriv collarEta) t| ≤ B2)
    (δ L : ℝ) (hL : 0 ≤ L) (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hD : ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv (collarU δ L) x) :
    ∫ x, |collarQ δ L x| ≤
      2 * collarA δ L * (2 * B2 + B0 + (L + 1) * B1) := by
  let K : Set ℝ := Set.Icc (-L - 3 / 4) (-L - 1 / 4) ∪
    Set.Icc (L + 1 / 4) (L + 3 / 4)
  have hKmeas : MeasurableSet K := measurableSet_Icc.union measurableSet_Icc
  have hKvol : (volume : Measure ℝ) K = 1 := volume_collar_eq_one L hL
  have hQint : Integrable (collarQ δ L) := collarQ_integrable δ L hL hQ
  have hconst : Integrable (fun x : ℝ => 2 * collarA δ L *
      (2 * B2 + B0 + (L + 1) * B1) * K.indicator (fun _ => (1 : ℝ)) x) := by
    have hOn : IntegrableOn (fun _ : ℝ => 2 * collarA δ L *
        (2 * B2 + B0 + (L + 1) * B1)) K volume :=
      integrableOn_const (μ := volume) (s := K) (by rw [hKvol]; norm_num)
    have h := hOn.integrable_indicator hKmeas
    refine h.congr (Eventually.of_forall ?_)
    intro x
    change K.indicator (fun _ : ℝ => 2 * collarA δ L *
        (2 * B2 + B0 + (L + 1) * B1)) x =
      2 * collarA δ L * (2 * B2 + B0 + (L + 1) * B1) *
        K.indicator (fun _ => (1 : ℝ)) x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hmono : ∫ x, |collarQ δ L x| ≤ ∫ x, 2 * collarA δ L *
      (2 * B2 + B0 + (L + 1) * B1) * K.indicator (fun _ => (1 : ℝ)) x := by
    apply integral_mono hQint.abs hconst
    intro x
    change |collarQ δ L x| ≤ 2 * collarA δ L *
      (2 * B2 + B0 + (L + 1) * B1) * K.indicator (fun _ => (1 : ℝ)) x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, mul_one]
      exact collarQ_abs_le h0 h1 h2 δ L hL x (hD x)
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have hzero : collarQ δ L x = 0 := by
        by_contra h
        exact hx (by
          have hsupp := collarQ_support_sharp δ L hL x h
          rcases le_or_gt 0 x with hx0 | hx0
          · right
            rw [abs_of_nonneg hx0] at hsupp
            exact ⟨by linarith [hsupp.1], by linarith [hsupp.2]⟩
          · left
            rw [abs_of_nonpos (le_of_lt hx0)] at hsupp
            exact ⟨by linarith [hsupp.2], by linarith [hsupp.1]⟩)
      rw [hzero]
      simp
  calc
    ∫ x, |collarQ δ L x| ≤ ∫ x, 2 * collarA δ L *
        (2 * B2 + B0 + (L + 1) * B1) * K.indicator (fun _ => (1 : ℝ)) x := hmono
    _ = 2 * collarA δ L * (2 * B2 + B0 + (L + 1) * B1) * (Measure.real volume K) := by
      rw [integral_const_mul]
      rw [integral_indicator_const (μ := volume) (e := (1 : ℝ)) hKmeas]
      simp
    _ = 2 * collarA δ L * (2 * B2 + B0 + (L + 1) * B1) := by
      have hreal : Measure.real volume K = 1 := by
        rw [Measure.real_def, hKvol]
        simp
      rw [hreal]
      ring

lemma collarH_abs_le {Cq : ℝ} (δ L : ℝ) (hQint : Integrable (collarQ δ L))
    (hInt : ∫ x, |collarQ δ L x| ≤ Cq) (x : ℝ) :
    |collarH δ L x| ≤ Cq := by
  rcases le_or_gt 0 x with hx | hx
  · have h := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := collarQ δ L) hx
    have hset : ∫ y in (0 : ℝ)..x, |collarQ δ L y| =
        ∫ y in Set.Ioc (0 : ℝ) x, |collarQ δ L y| := by
      rw [intervalIntegral.integral_of_le (μ := volume) hx]
    rw [hset] at h
    have hle : ∫ y in Set.Ioc (0 : ℝ) x, |collarQ δ L y| ≤
        ∫ y, |collarQ δ L y| :=
      setIntegral_le_integral hQint.abs (Eventually.of_forall fun _ => abs_nonneg _)
    exact h.trans (hle.trans hInt)
  · have hx' : x ≤ 0 := le_of_lt hx
    have h := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := collarQ δ L) hx'
    have hsym : ∫ y in (0 : ℝ)..x, collarQ δ L y =
        -∫ y in x..0, collarQ δ L y :=
      intervalIntegral.integral_symm (μ := volume) (f := collarQ δ L) x (0 : ℝ)
    have hset : ∫ y in x..(0 : ℝ), |collarQ δ L y| =
        ∫ y in Set.Ioc x (0 : ℝ), |collarQ δ L y| := by
      rw [intervalIntegral.integral_of_le (μ := volume) hx']
    rw [hset] at h
    have hle : ∫ y in Set.Ioc x (0 : ℝ), |collarQ δ L y| ≤
        ∫ y, |collarQ δ L y| :=
      setIntegral_le_integral hQint.abs (Eventually.of_forall fun _ => abs_nonneg _)
    rw [collarH, hsym, abs_neg]
    exact h.trans (hle.trans hInt)

lemma integrable_axial_of_integrable {g : ℝ → ℝ} (hg : Integrable g (volume : Measure ℝ)) :
    Integrable (fun q : AppCyl => g q.2) cylVolume := by
  let h : SmoothRiemannianMetric (𝓡 2) SpatialNeckSphere :=
    DifferentialGeometry.scaleMetric 2 two_pos_real
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hfin : IsFiniteMeasure
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
        (M := SpatialNeckSphere) h) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  have hg' : Integrable (fun q : SpatialNeckSphere × ℝ => g q.2)
      ((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
        (M := SpatialNeckSphere) h).prod (volume : Measure ℝ)) :=
    @Integrable.comp_snd SpatialNeckSphere ℝ ℝ _ _ _ _ _ _ hg _ hfin
  rw [cylVolume_eq_prod]
  exact integrable_cast_measurableSpace
    (BorelSpace.measurable_eq (α := SpatialNeckSphere × ℝ)) _ hg'


noncomputable def collarZ (δ L : ℝ) : ℝ :=
  ∫ q : AppCyl, Real.exp (-(collarF0 δ L q.2)) ∂cylVolume

noncomputable def collarC (δ L : ℝ) : ℝ :=
  Real.log ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ δ L)

noncomputable def collarF (δ L x : ℝ) : ℝ :=
  collarF0 δ L x + collarC δ L

noncomputable def collarZ0 : ℝ :=
  ∫ q : AppCyl, Real.exp (-(q.2 ^ 2 / 4)) ∂cylVolume

lemma collarZ0_eq_real : collarZ0 = 8 * Real.pi * ∫ x : ℝ, Real.exp (-(x ^ 2 / 4)) := by
  unfold collarZ0
  set F : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 4)) with hF
  change (∫ q : AppCyl, F q.2 ∂cylVolume) = _
  rw [appCyl_integral_axial F]

lemma collarZ0_eq : collarZ0 = 2 * (4 * Real.pi) ^ (3 / 2 : ℝ) := by
  rw [collarZ0_eq_real, integral_exp_neg_quarter_sq]
  have hpow : (4 * Real.pi) ^ (3 / 2 : ℝ) = 8 * Real.pi * Real.sqrt Real.pi := by
    have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    rw [Real.rpow_add hpos, Real.rpow_one]
    rw [show (4 * Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (4 * Real.pi) by
      rw [Real.sqrt_eq_rpow]]
    rw [show Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi by
      rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by norm_num]
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2)]
      rw [show Real.sqrt ((2 : ℝ) ^ 2) = 2 by
        rw [Real.sqrt_sq_eq_abs]
        norm_num]]
    ring_nf
  rw [hpow]
  ring_nf

lemma collarZ0_pos : 0 < collarZ0 := by
  rw [collarZ0_eq]
  have h : (0 : ℝ) < (4 * Real.pi) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  positivity

lemma collarZ_eq (δ L : ℝ) :
    collarZ δ L = 8 * Real.pi * ∫ x : ℝ, Real.exp (-(collarF0 δ L x)) := by
  unfold collarZ
  set F : ℝ → ℝ := fun x => Real.exp (-(collarF0 δ L x)) with hF
  change (∫ q : AppCyl, F q.2 ∂cylVolume) = _
  rw [appCyl_integral_axial F]

lemma continuous_collarH (δ L : ℝ) (hQcont : Continuous (collarQ δ L)) :
    Continuous (collarH δ L) :=
  (intervalIntegral.differentiable_integral_of_continuous hQcont).continuous

lemma continuous_collarF0 (δ L : ℝ) (hQcont : Continuous (collarQ δ L)) :
    Continuous (fun x : ℝ => collarF0 δ L x) := by
  unfold collarF0
  exact ((continuous_id.pow 2).div_const 4).add (continuous_collarH δ L hQcont)

lemma integrable_exp_neg_collarF0_real (δ L : ℝ) {Cq : ℝ}
    (hQcont : Continuous (collarQ δ L))
    (hCq : ∀ x : ℝ, |collarH δ L x| ≤ Cq) :
    Integrable (fun x : ℝ => Real.exp (-(collarF0 δ L x))) volume := by
  have hbase : Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 4))) volume := by
    convert integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num) using 1
    ext x
    ring_nf
  have hcont : Continuous (fun x : ℝ => Real.exp (-(collarF0 δ L x))) :=
    Real.continuous_exp.comp (continuous_collarF0 δ L hQcont).neg
  refine Integrable.mono' (hbase.const_mul (Real.exp Cq)) hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hx := abs_le.mp (hCq x)
  have hsplit : Real.exp (-(collarF0 δ L x)) =
      Real.exp (-(x ^ 2 / 4)) * Real.exp (-(collarH δ L x)) := by
    rw [collarF0, ← Real.exp_add]
    ring_nf
  rw [hsplit]
  have hexp : Real.exp (-(collarH δ L x)) ≤ Real.exp Cq :=
    Real.exp_le_exp.mpr (by linarith [hx.1, hx.2])
  calc
    Real.exp (-(x ^ 2 / 4)) * Real.exp (-(collarH δ L x)) ≤
        Real.exp (-(x ^ 2 / 4)) * Real.exp Cq :=
      mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ = Real.exp Cq * Real.exp (-(x ^ 2 / 4)) := by ring

lemma collarZ_bounds (δ L : ℝ) {Cq : ℝ}
    (hQcont : Continuous (collarQ δ L))
    (hCq : ∀ x : ℝ, |collarH δ L x| ≤ Cq) :
    Real.exp (-Cq) * collarZ0 ≤ collarZ δ L ∧
      collarZ δ L ≤ Real.exp Cq * collarZ0 := by
  have hbase : Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 4))) volume := by
    convert integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num) using 1
    ext x
    ring_nf
  have hF0int : Integrable (fun x : ℝ => Real.exp (-(collarF0 δ L x))) volume :=
    integrable_exp_neg_collarF0_real δ L hQcont hCq
  have hlow : ∀ x : ℝ, Real.exp (-Cq) * Real.exp (-(x ^ 2 / 4)) ≤
      Real.exp (-(collarF0 δ L x)) := by
    intro x
    have hx := abs_le.mp (hCq x)
    have hsplit : Real.exp (-(collarF0 δ L x)) =
        Real.exp (-(x ^ 2 / 4)) * Real.exp (-(collarH δ L x)) := by
      rw [collarF0, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have hexp : Real.exp (-Cq) ≤ Real.exp (-(collarH δ L x)) :=
      Real.exp_le_exp.mpr (by linarith [hx.1, hx.2])
    calc
      Real.exp (-Cq) * Real.exp (-(x ^ 2 / 4)) ≤
          Real.exp (-(collarH δ L x)) * Real.exp (-(x ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp (-(x ^ 2 / 4)) * Real.exp (-(collarH δ L x)) := by ring
  have hhigh : ∀ x : ℝ, Real.exp (-(collarF0 δ L x)) ≤
      Real.exp Cq * Real.exp (-(x ^ 2 / 4)) := by
    intro x
    have hx := abs_le.mp (hCq x)
    have hsplit : Real.exp (-(collarF0 δ L x)) =
        Real.exp (-(x ^ 2 / 4)) * Real.exp (-(collarH δ L x)) := by
      rw [collarF0, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have hexp : Real.exp (-(collarH δ L x)) ≤ Real.exp Cq :=
      Real.exp_le_exp.mpr (by linarith [hx.1, hx.2])
    calc
      Real.exp (-(x ^ 2 / 4)) * Real.exp (-(collarH δ L x)) ≤
          Real.exp (-(x ^ 2 / 4)) * Real.exp Cq :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = Real.exp Cq * Real.exp (-(x ^ 2 / 4)) := by ring
  constructor
  · calc
      Real.exp (-Cq) * collarZ0 =
          Real.exp (-Cq) * (8 * Real.pi * ∫ x : ℝ, Real.exp (-(x ^ 2 / 4))) := by
        rw [collarZ0_eq_real]
      _ = 8 * Real.pi * ∫ x : ℝ, Real.exp (-Cq) * Real.exp (-(x ^ 2 / 4)) := by
        rw [integral_const_mul]
        ring_nf
      _ ≤ 8 * Real.pi * ∫ x : ℝ, Real.exp (-(collarF0 δ L x)) := by
        have hmono := integral_mono (hbase.const_mul _) hF0int hlow
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = collarZ δ L := by rw [collarZ_eq]
  · calc
      collarZ δ L = 8 * Real.pi * ∫ x : ℝ, Real.exp (-(collarF0 δ L x)) :=
        collarZ_eq δ L
      _ ≤ 8 * Real.pi * ∫ x : ℝ, Real.exp Cq * Real.exp (-(x ^ 2 / 4)) := by
        have hmono := integral_mono hF0int (hbase.const_mul _) hhigh
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Real.exp Cq * collarZ0 := by
        rw [collarZ0_eq_real, integral_const_mul]
        ring_nf

lemma collarZ_pos (δ L : ℝ) {Cq : ℝ}
    (hQcont : Continuous (collarQ δ L))
    (hCq : ∀ x : ℝ, |collarH δ L x| ≤ Cq) : 0 < collarZ δ L := by
  have hb := (collarZ_bounds δ L hQcont hCq).1
  have hleft : 0 < Real.exp (-Cq) * collarZ0 :=
    mul_pos (Real.exp_pos _) collarZ0_pos
  exact hleft.trans_le hb

lemma collarC_bounds (δ L : ℝ) {Cq : ℝ}
    (hQcont : Continuous (collarQ δ L))
    (hCq : ∀ x : ℝ, |collarH δ L x| ≤ Cq) :
    |collarC δ L - Real.log 2| ≤ Cq := by
  have hZb := collarZ_bounds δ L hQcont hCq
  have hApos : 0 < (4 * Real.pi) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hAZ0 : (4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ0 = 2 := by
    rw [collarZ0_eq]
    have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
    rw [show (-(3 : ℝ) / 2) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg h4.le]
    field_simp
  have hZpos : 0 < collarZ δ L := collarZ_pos δ L hQcont hCq
  have hlow : (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (Real.exp (-Cq) * collarZ0) ≤
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ δ L :=
    mul_le_mul_of_nonneg_left hZb.1 hApos.le
  have hhigh : (4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ δ L ≤
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (Real.exp Cq * collarZ0) :=
    mul_le_mul_of_nonneg_left hZb.2 hApos.le
  have hlow2 : Real.exp (-Cq) * 2 ≤
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ δ L := by
    calc
      Real.exp (-Cq) * 2 =
          Real.exp (-Cq) * ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ0) := by
        rw [hAZ0]
      _ = (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (Real.exp (-Cq) * collarZ0) := by ring
      _ ≤ _ := hlow
  have hhigh2 : (4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ δ L ≤
      Real.exp Cq * 2 := by
    calc
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ δ L ≤
          (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (Real.exp Cq * collarZ0) := hhigh
      _ = Real.exp Cq * 2 := by
        calc
          (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (Real.exp Cq * collarZ0) =
              Real.exp Cq * ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ0) := by ring
          _ = Real.exp Cq * 2 := by rw [hAZ0]
  have hposlow : 0 < Real.exp (-Cq) * 2 := by positivity
  have hloglow := Real.log_le_log hposlow hlow2
  have hloghigh := Real.log_le_log (mul_pos hApos hZpos) hhigh2
  rw [Real.log_mul (Real.exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_exp] at hloglow
  rw [Real.log_mul (Real.exp_ne_zero Cq) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_exp] at hloghigh
  change |Real.log ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ δ L) - Real.log 2| ≤ Cq
  rw [abs_le]
  constructor <;> linarith

lemma collarF_mass (δ L : ℝ) {Cq : ℝ}
    (hQcont : Continuous (collarQ δ L))
    (hCq : ∀ x : ℝ, |collarH δ L x| ≤ Cq) :
    ∫ q : AppCyl, cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q
      ∂cylVolume = 1 := by
  have hApos : 0 < (4 * Real.pi) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hZpos : 0 < collarZ δ L := collarZ_pos δ L hQcont hCq
  have hAZpos : 0 < (4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ δ L :=
    mul_pos hApos hZpos
  have hc : Real.exp (-(collarC δ L)) =
      ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * collarZ δ L)⁻¹ := by
    rw [collarC, Real.exp_neg, Real.exp_log hAZpos]
  calc
    ∫ q : AppCyl, cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q
        ∂cylVolume =
        ∫ q : AppCyl, (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-(collarC δ L)) * Real.exp (-(collarF0 δ L q.2)) ∂cylVolume := by
      apply integral_congr_ae
      filter_upwards with q
      simp only [cylWeightedDensity, collarF]
      rw [show -(collarF0 δ L q.2 + collarC δ L) =
        -collarC δ L + -collarF0 δ L q.2 by ring, Real.exp_add]
      ring
    _ = (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarC δ L)) *
        collarZ δ L := by
      rw [integral_const_mul]
      rfl
    _ = 1 := by
      rw [hc]
      field_simp [hAZpos.ne']

lemma collarQBracket_odd (L : ℝ) : Function.Odd (collarQBracket L) := by
  intro x
  unfold collarQBracket
  ring_nf

lemma deriv_collarU_even (δ L : ℝ) : Function.Even (deriv (collarU δ L)) := by
  intro x
  rw [deriv_collarU, deriv_collarU]
  ring_nf

lemma collarQ_odd (δ L : ℝ) : Function.Odd (collarQ δ L) := by
  intro x
  rw [collarQ_eq, collarQ_eq]
  have hb := collarQBracket_odd L x
  have hd := deriv_collarU_even δ L x
  rw [hb, hd]
  ring_nf

lemma collarH_even (δ L : ℝ) : Function.Even (collarH δ L) := by
  intro x
  unfold collarH
  have hcomp := intervalIntegral.integral_comp_neg
    (f := collarQ δ L) (a := (0 : ℝ)) (b := x)
  have h1 : ∫ y in (0 : ℝ)..x, collarQ δ L (-y) = -∫ y in (0 : ℝ)..x, collarQ δ L y := by
    rw [show (fun y : ℝ => collarQ δ L (-y)) = fun y : ℝ => -collarQ δ L y from
      funext (collarQ_odd δ L)]
    rw [intervalIntegral.integral_neg]
  rw [h1] at hcomp
  have hsym : ∫ y in (0 : ℝ)..(-x), collarQ δ L y =
      -∫ y in (-x)..0, collarQ δ L y :=
    intervalIntegral.integral_symm (μ := volume) (f := collarQ δ L) (-x) (0 : ℝ)
  have hcomp' : ∫ y in (-x)..(0 : ℝ), collarQ δ L y =
      -∫ y in (0 : ℝ)..x, collarQ δ L y := by
    simpa using hcomp.symm
  rw [hsym, hcomp']
  ring

lemma collarF0_even (δ L : ℝ) : Function.Even (collarF0 δ L) := by
  intro x
  unfold collarF0
  rw [collarH_even δ L x]
  ring

lemma collarF_even (δ L : ℝ) : Function.Even (collarF δ L) := by
  intro x
  unfold collarF
  rw [collarF0_even δ L x]

lemma collarF_exp_upper (δ L : ℝ) {Cq : ℝ}
    (hC : |collarC δ L - Real.log 2| ≤ Cq)
    (hH : ∀ x : ℝ, |collarH δ L x| ≤ Cq) (x : ℝ) :
    Real.exp (-(collarF δ L x)) ≤ Real.exp (2 * Cq) * Real.exp (-(x ^ 2 / 4)) := by
  have hc := abs_le.mp hC
  have hx := abs_le.mp (hH x)
  have hHle : -collarH δ L x ≤ Cq := by linarith [hx.1]
  have hCle : -collarC δ L ≤ -Real.log 2 + Cq := by linarith [hc.1]
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : -(collarF δ L x) ≤ -(x ^ 2 / 4) + 2 * Cq := by
    unfold collarF collarF0
    ring_nf
    linarith
  calc
    Real.exp (-(collarF δ L x)) ≤ Real.exp (-(x ^ 2 / 4) + 2 * Cq) :=
      Real.exp_le_exp.mpr hle
    _ = Real.exp (2 * Cq) * Real.exp (-(x ^ 2 / 4)) := by
      rw [Real.exp_add]
      ring

lemma collarF_exp_lower (δ L : ℝ) {Cq : ℝ}
    (hC : |collarC δ L - Real.log 2| ≤ Cq)
    (hH : ∀ x : ℝ, |collarH δ L x| ≤ Cq) (hCq1 : Cq ≤ 1) (x : ℝ) :
    ((1 / 2) * Real.exp (-2 : ℝ)) * Real.exp (-(x ^ 2 / 4)) ≤
      Real.exp (-(collarF δ L x)) := by
  have hc := abs_le.mp hC
  have hx := abs_le.mp (hH x)
  have hge : -(x ^ 2 / 4) - 2 * Cq - Real.log 2 ≤ -(collarF δ L x) := by
    unfold collarF collarF0
    linarith
  have hexp : Real.exp (-(x ^ 2 / 4) - 2 * Cq - Real.log 2) ≤
      Real.exp (-(collarF δ L x)) := Real.exp_le_exp.mpr hge
  have hsplit : Real.exp (-(x ^ 2 / 4) - 2 * Cq - Real.log 2) =
      Real.exp (-(x ^ 2 / 4)) * Real.exp (-2 * Cq) * Real.exp (-Real.log 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hlog2 : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hexpCq : Real.exp (-2 : ℝ) ≤ Real.exp (-2 * Cq) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hlow : (1 / 2 : ℝ) * Real.exp (-2 : ℝ) ≤
      Real.exp (-2 * Cq) * Real.exp (-Real.log 2) := by
    rw [hlog2]
    nlinarith [Real.exp_pos (-2 : ℝ)]
  calc
    ((1 / 2) * Real.exp (-2 : ℝ)) * Real.exp (-(x ^ 2 / 4)) ≤
        (Real.exp (-2 * Cq) * Real.exp (-Real.log 2)) *
          Real.exp (-(x ^ 2 / 4)) := by
      exact mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le
    _ = Real.exp (-(x ^ 2 / 4) - 2 * Cq - Real.log 2) := by
      rw [hsplit]
      ring
    _ ≤ Real.exp (-(collarF δ L x)) := hexp

lemma deriv_deriv_collarF0_eq_half_add_Q (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (x : ℝ) :
    deriv (deriv (collarF0 δ L)) x = 1 / 2 + deriv (collarQ δ L) x := by
  have hfun : deriv (collarF0 δ L) = fun y : ℝ => y / 2 + collarQ δ L y := by
    funext y
    exact deriv_collarF0 δ L hQ y
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
    have hd : DifferentiableAt ℝ (fun y : ℝ => y / 2) x := by fun_prop
    have h := hd.hasDerivAt
    convert h using 1
    simp
  have h2 : HasDerivAt (collarQ δ L) (deriv (collarQ δ L) x) x :=
    (hQ.differentiable (by simp) x).hasDerivAt
  have h := h1.add h2
  change deriv (fun y : ℝ => y / 2 + collarQ δ L y) x = _
  exact h.deriv

lemma collarDefect_abs_le_global {B0 B1 B2 B3 : ℝ}
    (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (h1 : ∀ t : ℝ, |deriv collarEta t| ≤ B1)
    (h2 : ∀ t : ℝ, |deriv (deriv collarEta) t| ≤ B2)
    (h3 : ∀ t : ℝ, |deriv (deriv (deriv collarEta)) t| ≤ B3)
    (δ L : ℝ) (hL : 0 ≤ L) (ha1 : collarA δ L ≤ 1)
    (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hden : ∀ x : ℝ, deriv (collarU δ L) x ≠ 0)
    (hD : ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv (collarU δ L) x) (x : ℝ) :
    |1 / 2 - deriv (deriv (collarF0 δ L)) x| ≤
      4 * (3 * (|B0| + |B1| + |B2| + |B3| + 1) +
        10 * (|B0| + |B1| + |B2| + |B3| + 1) ^ 2) *
        (1 + L) * collarA δ L := by
  by_cases hx : |x| ≤ L + 1
  · exact collarDefect_abs_le_of_collar h0 h1 h2 h3 δ L hL ha1 hQ hden hD x hx
  · have hx' : L + 3 / 4 < |x| := by linarith
    rw [deriv_deriv_collarF0_eq_half_add_Q δ L hQ x,
      collarQ_deriv_eq_zero_of_not_sharp δ L x hL (Or.inr hx')]
    norm_num
    have ha : 0 < collarA δ L := collarA_pos δ L
    positivity

lemma collarU_second_eq_zero_of_not_sharp (δ L x : ℝ) (hL : 0 ≤ L)
    (hx : |x| < L + 1 / 4 ∨ L + 3 / 4 < |x|) :
    deriv (deriv (collarU δ L)) x = 0 := by
  have h1 : x - L < 1 / 4 ∨ 3 / 4 < x - L := by
    rcases lt_or_ge 0 x with hx0 | hx0
    · rw [abs_of_nonneg (le_of_lt hx0)] at hx
      rcases hx with hx | hx
      · left; linarith
      · right; linarith
    · left; linarith
  have h2 : -x - L < 1 / 4 ∨ 3 / 4 < -x - L := by
    rcases lt_or_ge 0 x with hx0 | hx0
    · left; linarith
    · rw [abs_of_nonpos hx0] at hx
      rcases hx with hx | hx
      · left; linarith
      · right; linarith
  rw [deriv_deriv_collarU]
  have hz1 : deriv (deriv collarEta) (x - L) = 0 := by
    rcases h1 with h1 | h1
    · exact collarEta_second_deriv_eq_zero_of_lt_quarter _ h1
    · exact collarEta_second_deriv_eq_zero_of_three_quarter_lt _ h1
  have hz2 : deriv (deriv collarEta) (-x - L) = 0 := by
    rcases h2 with h2 | h2
    · exact collarEta_second_deriv_eq_zero_of_lt_quarter _ h2
    · exact collarEta_second_deriv_eq_zero_of_three_quarter_lt _ h2
  rw [hz1, hz2]
  ring

abbrev collarSet (L : ℝ) : Set ℝ :=
  Set.Icc (-L - 3 / 4) (-L - 1 / 4) ∪ Set.Icc (L + 1 / 4) (L + 3 / 4)

lemma integral_indicator_collar_cyl (L : ℝ) (hL : 0 ≤ L) :
    ∫ q : AppCyl, (collarSet L).indicator (fun _ => (1 : ℝ)) q.2 ∂cylVolume =
      8 * Real.pi := by
  have h := appCyl_integral_axial
    (fun x : ℝ => (collarSet L).indicator (fun _ => (1 : ℝ)) x)
  rw [h]
  have hInt : ∫ x : ℝ, (collarSet L).indicator (fun _ => (1 : ℝ)) x = 1 := by
    rw [integral_indicator_const (μ := volume) (e := (1 : ℝ))
      (measurableSet_Icc.union measurableSet_Icc)]
    rw [smul_eq_mul, mul_one, Measure.real_def, volume_collar_eq_one L hL]
    norm_num
  rw [hInt]
  ring

lemma collar_energy_pointwise_in {B0 B1 B2 B3 C0 M : ℝ}
    (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (h1 : ∀ t : ℝ, |deriv collarEta t| ≤ B1)
    (h2 : ∀ t : ℝ, |deriv (deriv collarEta) t| ≤ B2)
    (h3 : ∀ t : ℝ, |deriv (deriv (deriv collarEta)) t| ≤ B3)
    (δ L : ℝ) (hL : 0 ≤ L) (ha1 : collarA δ L ≤ 1)
    (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hden : ∀ x : ℝ, deriv (collarU δ L) x ≠ 0)
    (hD : ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv (collarU δ L) x)
    (hM : M = |B0| + |B1| + |B2| + |B3| + 1)
    (hC0 : 4 * M ^ 2 + (4 * (3 * M + 10 * M ^ 2)) ^ 2 + 1 ≤ C0)
    (x : ℝ) :
    (deriv (deriv (collarU δ L)) x) ^ 2 +
      (1 / 2 - deriv (deriv (collarF0 δ L)) x) ^ 2 ≤
    C0 * (1 + L) ^ 2 * collarA δ L ^ 2 := by
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hB2M : B2 ≤ M := by
    have h : |B2| ≤ M := by
      rw [hM]
      have h0' : 0 ≤ |B0| := abs_nonneg B0
      have h1' : 0 ≤ |B1| := abs_nonneg B1
      have h3' : 0 ≤ |B3| := abs_nonneg B3
      linarith
    linarith [le_abs_self B2]
  have ha0 : 0 ≤ collarA δ L := (collarA_pos δ L).le
  have hu2 := collarU_second_abs_le h2 δ L x
  have hd := collarDefect_abs_le_global h0 h1 h2 h3 δ L hL ha1 hQ hden hD x
  have hu2' : |deriv (deriv (collarU δ L)) x| ≤ collarA δ L * (2 * M) := by
    nlinarith
  have hd' : |1 / 2 - deriv (deriv (collarF0 δ L)) x| ≤
      4 * (3 * M + 10 * M ^ 2) * (1 + L) * collarA δ L := by
    rw [← hM] at hd
    simpa only using hd
  have h1sq : (deriv (deriv (collarU δ L)) x) ^ 2 ≤
      (collarA δ L * (2 * M)) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hu2' 2
    simpa [sq_abs] using this
  have h2sq : (1 / 2 - deriv (deriv (collarF0 δ L)) x) ^ 2 ≤
      (4 * (3 * M + 10 * M ^ 2) * (1 + L) * collarA δ L) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hd' 2
    simpa [sq_abs] using this
  have hsum : (deriv (deriv (collarU δ L)) x) ^ 2 +
      (1 / 2 - deriv (deriv (collarF0 δ L)) x) ^ 2 ≤
      (collarA δ L * (2 * M)) ^ 2 +
        (4 * (3 * M + 10 * M ^ 2) * (1 + L) * collarA δ L) ^ 2 := by
    linarith
  have htarget : (collarA δ L * (2 * M)) ^ 2 +
        (4 * (3 * M + 10 * M ^ 2) * (1 + L) * collarA δ L) ^ 2 ≤
      C0 * (1 + L) ^ 2 * collarA δ L ^ 2 := by
    have hbase : 4 * M ^ 2 + (4 * (3 * M + 10 * M ^ 2)) ^ 2 ≤ C0 := by
      linarith
    have hL1 : 0 ≤ (1 + L) ^ 2 := sq_nonneg _
    have ha2 : 0 ≤ collarA δ L ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hbase (mul_nonneg hL1 ha2)
    have hLHS : (collarA δ L * (2 * M)) ^ 2 +
        (4 * (3 * M + 10 * M ^ 2) * (1 + L) * collarA δ L) ^ 2 =
        (4 * M ^ 2 + (4 * (3 * M + 10 * M ^ 2)) ^ 2 * (1 + L) ^ 2) *
          collarA δ L ^ 2 := by ring
    rw [hLHS]
    have hle : 4 * M ^ 2 + (4 * (3 * M + 10 * M ^ 2)) ^ 2 * (1 + L) ^ 2 ≤
        (4 * M ^ 2 + (4 * (3 * M + 10 * M ^ 2)) ^ 2) * (1 + L) ^ 2 := by
      have hB : 0 ≤ (4 * (3 * M + 10 * M ^ 2)) ^ 2 := sq_nonneg _
      have hL1' : 1 ≤ (1 + L) ^ 2 := by nlinarith
      nlinarith
    exact (mul_le_mul_of_nonneg_right hle ha2).trans (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)
  linarith

lemma collar_energy_pointwise_out (δ L : ℝ) (hL : 0 ≤ L)
    (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (x : ℝ) (hx : x ∉ collarSet L) :
    (deriv (deriv (collarU δ L)) x) ^ 2 +
      (1 / 2 - deriv (deriv (collarF0 δ L)) x) ^ 2 = 0 := by
  have hnotsharp : |x| < L + 1 / 4 ∨ L + 3 / 4 < |x| := by
    rcases lt_or_ge 0 x with hx0 | hx0
    · rw [abs_of_nonneg (le_of_lt hx0)]
      by_cases h1 : x < L + 1 / 4
      · exact Or.inl h1
      · right
        have h1' : L + 1 / 4 ≤ x := le_of_not_gt h1
        by_contra h2
        have h2' : x ≤ L + 3 / 4 := le_of_not_gt h2
        exact hx (Or.inr ⟨h1', h2'⟩)
    · rw [abs_of_nonpos hx0]
      by_cases h1 : x < -L - 3 / 4
      · right
        linarith
      · left
        have h1' : -L - 3 / 4 ≤ x := le_of_not_gt h1
        by_contra h2
        have h2' : x ≤ -L - 1 / 4 := by linarith
        exact hx (Or.inl ⟨h1', h2'⟩)
  have hu2zero : deriv (deriv (collarU δ L)) x = 0 :=
    collarU_second_eq_zero_of_not_sharp δ L x hL hnotsharp
  have hQzero : deriv (collarQ δ L) x = 0 :=
    collarQ_deriv_eq_zero_of_not_sharp δ L x hL hnotsharp
  have hdefzero : 1 / 2 - deriv (deriv (collarF0 δ L)) x = 0 := by
    rw [deriv_deriv_collarF0_eq_half_add_Q δ L hQ x, hQzero]
    ring
  rw [hu2zero, hdefzero]
  norm_num


noncomputable def appSphereVolume : Measure SpatialNeckSphere :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
    (M := SpatialNeckSphere)
    (DifferentialGeometry.scaleMetric 2 two_pos_real
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))

instance appSphereVolume_isFinite : IsFiniteMeasure appSphereVolume :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _

lemma cylVolume_eq_prod_sphere :
    cylVolume = cast (congrArg (fun m : MeasurableSpace (SpatialNeckSphere × ℝ) =>
      @Measure (SpatialNeckSphere × ℝ) m)
      (BorelSpace.measurable_eq (α := SpatialNeckSphere × ℝ)))
      (appSphereVolume.prod (volume : Measure ℝ)) := by
  unfold appSphereVolume
  exact cylVolume_eq_prod

private lemma integral_cast_measurableSpace {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (f : X → ℝ) :
    ∫ x, f x ∂(cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) =
      ∫ x, f x ∂μ := by
  cases hm
  rfl

lemma integral_cyl_eq_prod {F : AppCyl → ℝ} :
    ∫ q : AppCyl, F q ∂cylVolume =
      ∫ q : AppCyl, F q ∂(appSphereVolume.prod (volume : Measure ℝ)) := by
  rw [cylVolume_eq_prod_sphere]
  exact integral_cast_measurableSpace
    (BorelSpace.measurable_eq (α := SpatialNeckSphere × ℝ))
    (appSphereVolume.prod (volume : Measure ℝ)) F

lemma appSphereVolume_real_univ : appSphereVolume.real Set.univ = 8 * Real.pi := by
  have h := appCyl_integral_axial (fun x : ℝ => (Set.Icc (0 : ℝ) 1).indicator
    (fun _ => (1 : ℝ)) x)
  rw [integral_cyl_eq_prod] at h
  rw [integral_fun_snd] at h
  have hInt : ∫ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x = 1 := by
    rw [integral_indicator_const (μ := volume) (e := (1 : ℝ)) measurableSet_Icc]
    norm_num
  rw [hInt, smul_eq_mul, mul_one] at h
  linarith

lemma collar_energy_integral_le {B0 B1 B2 B3 C0 Cq M : ℝ}
    (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (h1 : ∀ t : ℝ, |deriv collarEta t| ≤ B1)
    (h2 : ∀ t : ℝ, |deriv (deriv collarEta) t| ≤ B2)
    (h3 : ∀ t : ℝ, |deriv (deriv (deriv collarEta)) t| ≤ B3)
    (δ L : ℝ) (hL : 0 ≤ L) (ha1 : collarA δ L ≤ 1)
    (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hden : ∀ x : ℝ, deriv (collarU δ L) x ≠ 0)
    (hD : ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv (collarU δ L) x)
    (hM : M = |B0| + |B1| + |B2| + |B3| + 1)
    (hC0 : 4 * M ^ 2 + (4 * (3 * M + 10 * M ^ 2)) ^ 2 + 1 ≤ C0)
    (hC : |collarC δ L - Real.log 2| ≤ Cq)
    (hH : ∀ x : ℝ, |collarH δ L x| ≤ Cq) :
    ∫ q : AppCyl,
        (cylHessianNormSq (fun q : AppCyl => collarU δ L q.2) q +
          cylDefectNormSq (fun q : AppCyl => collarF0 δ L q.2) q) *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q ∂cylVolume ≤
      (C0 * Real.exp (2 * Cq) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
        8 * Real.pi) * (1 + L) ^ 2 *
        Real.exp (-(1 / 4 + 2 * δ) * L ^ 2) := by
  rw [integral_cyl_eq_prod]
  set K : Set ℝ := collarSet L with hK
  set C : ℝ := C0 * Real.exp (2 * Cq) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
    collarA δ L ^ 2 * (1 + L) ^ 2 * Real.exp (-(L ^ 2 / 4)) with hCdef
  have hKmeas : MeasurableSet K := measurableSet_Icc.union measurableSet_Icc
  have hC0nonneg : 0 ≤ C0 := by
    nlinarith [hC0, sq_nonneg M, sq_nonneg (4 * (3 * M + 10 * M ^ 2))]
  have hcontF : Continuous (fun q : AppCyl =>
      (cylHessianNormSq (fun q : AppCyl => collarU δ L q.2) q +
        cylDefectNormSq (fun q : AppCyl => collarF0 δ L q.2) q) *
      cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q) := by
    have hu2 : Continuous (fun x : ℝ => deriv (deriv (collarU δ L)) x) := by
      have h1' : ContDiff ℝ ∞ (deriv (collarU δ L)) :=
        (contDiff_infty_iff_deriv.mp (collarU_contDiff δ L)).2
      exact h1'.continuous_deriv (by simp)
    have hf2 : Continuous (fun x : ℝ => deriv (deriv (collarF0 δ L)) x) := by
      have h1' : ContDiff ℝ ∞ (deriv (collarF0 δ L)) :=
        (contDiff_infty_iff_deriv.mp (collarF0_contDiff δ L hQ)).2
      exact h1'.continuous_deriv (by simp)
    have hf : Continuous (fun x : ℝ => collarF δ L x) := by
      unfold collarF
      exact (continuous_collarF0 δ L hQ.continuous).add continuous_const
    have hsum : Continuous (fun q : AppCyl =>
        (deriv (deriv (collarU δ L)) q.2) ^ 2 +
        (1 / 2 - deriv (deriv (collarF0 δ L)) q.2) ^ 2) := by
      apply Continuous.add
      · exact (hu2.comp continuous_snd).pow 2
      · exact (continuous_const.sub (hf2.comp continuous_snd)).pow 2
    have hfast : Continuous (fun q : AppCyl =>
        (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2))) :=
      continuous_const.mul (Real.continuous_exp.comp
        ((hf.comp continuous_snd).neg))
    rw [show (fun q : AppCyl =>
        (cylHessianNormSq (fun q : AppCyl => collarU δ L q.2) q +
          cylDefectNormSq (fun q : AppCyl => collarF0 δ L q.2) q) *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q) =
      (fun q : AppCyl =>
        ((deriv (deriv (collarU δ L)) q.2) ^ 2 +
          (1 / 2 - deriv (deriv (collarF0 δ L)) q.2) ^ 2) *
        ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2)))) by
      funext q
      rw [cylHessianNormSq_axial_model (collarU δ L) (collarU_contDiff δ L) q,
        cylDefectNormSq_axial_model (collarF0 δ L) (collarF0_contDiff δ L hQ) q]
      rfl]
    exact hsum.mul hfast
  have hrightint : Integrable (fun q : AppCyl =>
      C * K.indicator (fun _ => (1 : ℝ)) q.2)
      (appSphereVolume.prod (volume : Measure ℝ)) := by
    have hKint : Integrable (fun x : ℝ => K.indicator (fun _ => (1 : ℝ)) x)
        (volume : Measure ℝ) := by
      have hOn : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K volume :=
        integrableOn_const (μ := volume) (s := K) (by
          rw [volume_collar_eq_one L hL]; norm_num)
      change Integrable (fun x : ℝ => K.indicator (fun _ => (1 : ℝ)) x) volume
      exact hOn.integrable_indicator hKmeas
    exact (hKint.comp_snd appSphereVolume).const_mul C
  have hpt : ∀ q : AppCyl,
      (cylHessianNormSq (fun q : AppCyl => collarU δ L q.2) q +
          cylDefectNormSq (fun q : AppCyl => collarF0 δ L q.2) q) *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q ≤
      C * K.indicator (fun _ => (1 : ℝ)) q.2 := by
    intro q
    rw [cylHessianNormSq_axial_model (collarU δ L) (collarU_contDiff δ L) q,
      cylDefectNormSq_axial_model (collarF0 δ L) (collarF0_contDiff δ L hQ) q]
    by_cases hx : q.2 ∈ K
    · have hptE := collar_energy_pointwise_in h0 h1 h2 h3 δ L hL ha1 hQ hden hD
        hM hC0 q.2
      have hdens := collarF_exp_upper δ L hC hH q.2
      have hxabs : L + 1 / 4 ≤ |q.2| := by
        rw [hK] at hx
        rw [collarSet, Set.mem_union, Set.mem_Icc, Set.mem_Icc] at hx
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · rw [abs_of_nonpos (by linarith : q.2 ≤ 0)]
          linarith
        · rw [abs_of_nonneg (by linarith : 0 ≤ q.2)]
          linarith
      have hgauss : Real.exp (-(q.2 ^ 2 / 4)) ≤ Real.exp (-(L ^ 2 / 4)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_abs q.2, abs_nonneg q.2]
      rw [Set.indicator_of_mem hx, mul_one]
      have hdensity : cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q =
          (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2)) := rfl
      rw [hdensity]
      have h1' : ((deriv (deriv (collarU δ L)) q.2) ^ 2 +
          (1 / 2 - deriv (deriv (collarF0 δ L)) q.2) ^ 2) *
          ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2))) ≤
          (C0 * (1 + L) ^ 2 * collarA δ L ^ 2) *
            ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              (Real.exp (2 * Cq) * Real.exp (-(q.2 ^ 2 / 4)))) := by
        gcongr
      have h2' : (C0 * (1 + L) ^ 2 * collarA δ L ^ 2) *
            ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              (Real.exp (2 * Cq) * Real.exp (-(q.2 ^ 2 / 4)))) ≤ C := by
        rw [hCdef]
        have hgauss' : Real.exp (-(q.2 ^ 2 / 4)) ≤ Real.exp (-(L ^ 2 / 4)) := hgauss
        have h1 : Real.exp (2 * Cq) * Real.exp (-(q.2 ^ 2 / 4)) ≤
            Real.exp (2 * Cq) * Real.exp (-(L ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hgauss' (Real.exp_pos _).le
        have h2 : (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              (Real.exp (2 * Cq) * Real.exp (-(q.2 ^ 2 / 4))) ≤
            (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              (Real.exp (2 * Cq) * Real.exp (-(L ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have hfac : 0 ≤ C0 * (1 + L) ^ 2 * collarA δ L ^ 2 := by
          apply mul_nonneg
          · exact mul_nonneg hC0nonneg (sq_nonneg _)
          · exact sq_nonneg _
        have h3 : C0 * (1 + L) ^ 2 * collarA δ L ^ 2 *
              ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
                (Real.exp (2 * Cq) * Real.exp (-(q.2 ^ 2 / 4)))) ≤
            C0 * (1 + L) ^ 2 * collarA δ L ^ 2 *
              ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
                (Real.exp (2 * Cq) * Real.exp (-(L ^ 2 / 4)))) :=
          mul_le_mul_of_nonneg_left h2 hfac
        calc
          C0 * (1 + L) ^ 2 * collarA δ L ^ 2 *
                ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
                  (Real.exp (2 * Cq) * Real.exp (-(q.2 ^ 2 / 4)))) ≤
              C0 * (1 + L) ^ 2 * collarA δ L ^ 2 *
                ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
                  (Real.exp (2 * Cq) * Real.exp (-(L ^ 2 / 4)))) := h3
          _ = C0 * Real.exp (2 * Cq) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
                collarA δ L ^ 2 * (1 + L) ^ 2 * Real.exp (-(L ^ 2 / 4)) := by
            ring
      linarith
    · have hzero := collar_energy_pointwise_out δ L hL hQ q.2 hx
      rw [Set.indicator_of_notMem hx, mul_zero]
      rw [hzero]
      simp
  have hFint : Integrable (fun q : AppCyl =>
      (cylHessianNormSq (fun q : AppCyl => collarU δ L q.2) q +
        cylDefectNormSq (fun q : AppCyl => collarF0 δ L q.2) q) *
      cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q)
      (appSphereVolume.prod (volume : Measure ℝ)) := by
    refine Integrable.mono' hrightint hcontF.aestronglyMeasurable ?_
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hpt q
    · rw [cylHessianNormSq_axial_model (collarU δ L) (collarU_contDiff δ L) q,
        cylDefectNormSq_axial_model (collarF0 δ L) (collarF0_contDiff δ L hQ) q]
      apply mul_nonneg
      · nlinarith [sq_nonneg (deriv (deriv (collarU δ L)) q.2),
          sq_nonneg (1 / 2 - deriv (deriv (collarF0 δ L)) q.2)]
      · unfold cylWeightedDensity
        positivity
  have hInt : ∫ q : AppCyl, C * K.indicator (fun _ => (1 : ℝ)) q.2
      ∂(appSphereVolume.prod (volume : Measure ℝ)) = C * (8 * Real.pi) := by
    rw [integral_const_mul, integral_fun_snd, appSphereVolume_real_univ]
    have hKind : ∫ y : ℝ, K.indicator (fun _ => (1 : ℝ)) y = 1 := by
      rw [integral_indicator_const (μ := volume) (e := (1 : ℝ)) hKmeas]
      rw [Measure.real_def, volume_collar_eq_one L hL]
      norm_num
    rw [hKind]
    ring
  calc
    ∫ q : AppCyl,
        (cylHessianNormSq (fun q : AppCyl => collarU δ L q.2) q +
          cylDefectNormSq (fun q : AppCyl => collarF0 δ L q.2) q) *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q
        ∂(appSphereVolume.prod (volume : Measure ℝ)) ≤
        ∫ q : AppCyl, C * K.indicator (fun _ => (1 : ℝ)) q.2
          ∂(appSphereVolume.prod (volume : Measure ℝ)) :=
      integral_mono hFint hrightint hpt
    _ = C * (8 * Real.pi) := hInt
    _ = (C0 * Real.exp (2 * Cq) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
        8 * Real.pi) * (1 + L) ^ 2 *
        Real.exp (-(1 / 4 + 2 * δ) * L ^ 2) := by
      rw [hCdef]
      have ha : collarA δ L ^ 2 = Real.exp (-(2 * δ * L ^ 2)) := by
        rw [collarA, pow_two, ← Real.exp_add]
        ring_nf
      rw [ha]
      have hcomb : Real.exp (-(2 * δ * L ^ 2)) * Real.exp (-(L ^ 2 / 4)) =
          Real.exp (-(1 / 4 + 2 * δ) * L ^ 2) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        C0 * Real.exp (2 * Cq) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              Real.exp (-(2 * δ * L ^ 2)) * (1 + L) ^ 2 *
              Real.exp (-(L ^ 2 / 4)) * (8 * Real.pi) =
            (C0 * Real.exp (2 * Cq) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              (8 * Real.pi) * (1 + L) ^ 2) *
              (Real.exp (-(2 * δ * L ^ 2)) * Real.exp (-(L ^ 2 / 4))) := by ring
        _ = (C0 * Real.exp (2 * Cq) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              8 * Real.pi) * (1 + L) ^ 2 *
              Real.exp (-(1 / 4 + 2 * δ) * L ^ 2) := by
          rw [hcomb]
          ring

lemma integrable_gaussian_poly (c : ℝ) :
    Integrable (fun x : ℝ => (2 * x ^ 2 + c) * Real.exp (-(x ^ 2 / 4))) volume := by
  have hx2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2 / 4))) volume := by
    have h := integrable_abs_pow_mul_exp_neg_mul_sq 2 (b := (1 / 4 : ℝ)) (by norm_num)
    convert h using 1
    ext x
    rw [sq_abs]
    ring_nf
  have h0 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 4))) volume := by
    convert integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num) using 1
    ext x
    ring_nf
  have h := (hx2.const_mul 2).add (h0.const_mul c)
  convert h using 1
  ext x
  simp only [Pi.add_apply]
  ring

lemma collar_l2_upper {B0 Cq : ℝ} (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (δ L : ℝ) (ha1 : collarA δ L ≤ 1)
    (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hC : |collarC δ L - Real.log 2| ≤ Cq)
    (hH : ∀ x : ℝ, |collarH δ L x| ≤ Cq) :
    ∫ q : AppCyl, (collarU δ L q.2) ^ 2 *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q ∂cylVolume ≤
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * Cq) * (8 * Real.pi) *
        (2 * (∫ x : ℝ, x ^ 2 * Real.exp (-(x ^ 2 / 4))) +
          8 * B0 ^ 2 * (∫ x : ℝ, Real.exp (-(x ^ 2 / 4)))) := by
  rw [integral_cyl_eq_prod]
  set I0 : ℝ := ∫ x : ℝ, Real.exp (-(x ^ 2 / 4)) with hI0
  set I2 : ℝ := ∫ x : ℝ, x ^ 2 * Real.exp (-(x ^ 2 / 4)) with hI2
  have hI0int : Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 4))) volume := by
    convert integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num) using 1
    ext x
    ring_nf
  have hI2int : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2 / 4))) volume := by
    have h := integrable_abs_pow_mul_exp_neg_mul_sq 2 (b := (1 / 4 : ℝ)) (by norm_num)
    convert h using 1
    ext x
    rw [sq_abs]
    ring_nf
  have hGint : Integrable (fun x : ℝ =>
      (2 * x ^ 2 + 8 * B0 ^ 2) * Real.exp (-(x ^ 2 / 4))) volume :=
    integrable_gaussian_poly (8 * B0 ^ 2)
  have hGprod : Integrable (fun q : AppCyl =>
      (2 * q.2 ^ 2 + 8 * B0 ^ 2) * Real.exp (-(q.2 ^ 2 / 4)))
      (appSphereVolume.prod (volume : Measure ℝ)) :=
    hGint.comp_snd appSphereVolume
  have hg : Integrable (fun q : AppCyl =>
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * Cq) *
        ((2 * q.2 ^ 2 + 8 * B0 ^ 2) * Real.exp (-(q.2 ^ 2 / 4))))
      (appSphereVolume.prod (volume : Measure ℝ)) :=
    hGprod.const_mul _
  have hpt : ∀ q : AppCyl,
      (collarU δ L q.2) ^ 2 *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q ≤
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * Cq) *
        ((2 * q.2 ^ 2 + 8 * B0 ^ 2) * Real.exp (-(q.2 ^ 2 / 4))) := by
    intro q
    have ha0 : 0 ≤ collarA δ L := (collarA_pos δ L).le
    have hη : |collarEta (q.2 - L) - collarEta (-q.2 - L)| ≤ B0 + B0 :=
      (abs_sub_le_abs_add _ _).trans (by
        have := h0 (q.2 - L)
        have := h0 (-q.2 - L)
        linarith)
    have hu_abs : |collarU δ L q.2| ≤ |q.2| + 2 * B0 := by
      have hu_eq : collarU δ L q.2 = q.2 + collarA δ L *
          (collarEta (q.2 - L) - collarEta (-q.2 - L)) := rfl
      rw [hu_eq]
      calc
        |q.2 + collarA δ L * (collarEta (q.2 - L) - collarEta (-q.2 - L))| ≤
            |q.2| + |collarA δ L *
              (collarEta (q.2 - L) - collarEta (-q.2 - L))| := abs_add_le _ _
        _ = |q.2| + collarA δ L *
              |collarEta (q.2 - L) - collarEta (-q.2 - L)| := by
          rw [abs_mul, abs_of_nonneg ha0]
        _ ≤ |q.2| + 1 * (B0 + B0) := by
          have hm := mul_le_mul ha1 hη (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
          nlinarith
        _ = |q.2| + 2 * B0 := by ring
    have hu2 : (collarU δ L q.2) ^ 2 ≤ 2 * q.2 ^ 2 + 8 * B0 ^ 2 := by
      have h1 : (collarU δ L q.2) ^ 2 ≤ (|q.2| + 2 * B0) ^ 2 := by
        rw [← sq_abs (collarU δ L q.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      have h2 : (|q.2| + 2 * B0) ^ 2 ≤ 2 * q.2 ^ 2 + 8 * B0 ^ 2 := by
        rw [← sq_abs q.2]
        nlinarith [sq_nonneg (|q.2| - 2 * B0), sq_nonneg B0, abs_nonneg q.2]
      linarith
    have hdens := collarF_exp_upper δ L hC hH q.2
    have hdensity : cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q =
        (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2)) := rfl
    rw [hdensity]
    have hbase : (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2)) ≤
        (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
          (Real.exp (2 * Cq) * Real.exp (-(q.2 ^ 2 / 4))) := by
      gcongr
    calc
      (collarU δ L q.2) ^ 2 *
          ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2))) ≤
          (2 * q.2 ^ 2 + 8 * B0 ^ 2) *
            ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              (Real.exp (2 * Cq) * Real.exp (-(q.2 ^ 2 / 4)))) := by
        gcongr
      _ = (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * Cq) *
          ((2 * q.2 ^ 2 + 8 * B0 ^ 2) * Real.exp (-(q.2 ^ 2 / 4))) := by ring
  have hf : Integrable (fun q : AppCyl => (collarU δ L q.2) ^ 2 *
      cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q)
      (appSphereVolume.prod (volume : Measure ℝ)) := by
    refine Integrable.mono' hg ?_ ?_
    · unfold cylWeightedDensity
      apply Continuous.aestronglyMeasurable
      have hu : Continuous (fun q : AppCyl => collarU δ L q.2) :=
        (collarU_contDiff δ L).continuous.comp continuous_snd
      have hFcont : Continuous (fun q : AppCyl => collarF δ L q.2) := by
        unfold collarF
        exact ((continuous_collarF0 δ L hQ.continuous).comp continuous_snd).add
          continuous_const
      exact (hu.pow 2).mul (continuous_const.mul
        (Real.continuous_exp.comp hFcont.neg))
    · filter_upwards with q
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hpt q
      · unfold cylWeightedDensity
        positivity
  have hInt : ∫ q : AppCyl,
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * Cq) *
        ((2 * q.2 ^ 2 + 8 * B0 ^ 2) * Real.exp (-(q.2 ^ 2 / 4)))
      ∂(appSphereVolume.prod (volume : Measure ℝ)) =
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * Cq) * (8 * Real.pi) *
        (2 * I2 + 8 * B0 ^ 2 * I0) := by
    rw [integral_const_mul]
    rw [integral_fun_snd (μ := appSphereVolume) (ν := volume)
      (f := fun x : ℝ => (2 * x ^ 2 + 8 * B0 ^ 2) * Real.exp (-(x ^ 2 / 4)))]
    rw [appSphereVolume_real_univ]
    have hsplit : ∫ x : ℝ, (2 * x ^ 2 + 8 * B0 ^ 2) * Real.exp (-(x ^ 2 / 4)) =
        2 * I2 + 8 * B0 ^ 2 * I0 := by
      have h1 : (fun x : ℝ => (2 * x ^ 2 + 8 * B0 ^ 2) * Real.exp (-(x ^ 2 / 4))) =
          (fun x : ℝ => 2 * (x ^ 2 * Real.exp (-(x ^ 2 / 4))) +
            8 * B0 ^ 2 * Real.exp (-(x ^ 2 / 4))) := by
        funext x
        ring_nf
      rw [h1, integral_add (hI2int.const_mul 2) (hI0int.const_mul (8 * B0 ^ 2)),
        integral_const_mul, integral_const_mul]
    rw [hsplit, smul_eq_mul]
    ring_nf
  calc
    ∫ q : AppCyl, (collarU δ L q.2) ^ 2 *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q
        ∂(appSphereVolume.prod (volume : Measure ℝ)) ≤
        ∫ q : AppCyl, (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * Cq) *
          ((2 * q.2 ^ 2 + 8 * B0 ^ 2) * Real.exp (-(q.2 ^ 2 / 4)))
          ∂(appSphereVolume.prod (volume : Measure ℝ)) :=
      integral_mono hf hg hpt
    _ = _ := hInt

noncomputable def collarT0 : ℝ := Classical.choose collarEta_second_deriv_ne_zero

lemma collarT0_spec : deriv (deriv collarEta) collarT0 ≠ 0 :=
  Classical.choose_spec collarEta_second_deriv_ne_zero

lemma collarT0_support : 1 / 4 ≤ collarT0 ∧ collarT0 ≤ 3 / 4 :=
  collarEta_second_deriv_support collarT0 collarT0_spec

lemma collar_hessian_lower (δ L : ℝ) (hL : 1 ≤ L) :
    ∃ (x : AppCyl),
      L < |x.2| ∧ |x.2| < L + 1 ∧
      (|deriv (deriv collarEta) collarT0| / 2) * Real.exp (-(δ * L ^ 2)) ≤
        Real.sqrt (cylHessianNormSq (fun q : AppCyl => collarU δ L q.2) x) := by
  have ht0 := collarT0_spec
  have hsupp := collarT0_support
  have ht0pos : 0 < collarT0 := by linarith [hsupp.1]
  have ht0lt : collarT0 < 1 := by linarith [hsupp.2]
  let p : SpatialNeckSphere := Classical.arbitrary SpatialNeckSphere
  refine ⟨(p, L + collarT0), ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ L + collarT0)]
    linarith
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ L + collarT0)]
    linarith
  · have harg : -(L + collarT0) - L < 1 / 4 := by linarith [hL, hsupp.1]
    have hzero : deriv (deriv collarEta) (-(L + collarT0) - L) = 0 :=
      collarEta_second_deriv_eq_zero_of_lt_quarter _ harg
    have hu2 : deriv (deriv (collarU δ L)) (L + collarT0) =
        collarA δ L * deriv (deriv collarEta) collarT0 := by
      rw [deriv_deriv_collarU, hzero]
      ring_nf
    have hnorm : cylHessianNormSq (fun q : AppCyl => collarU δ L q.2) (p, L + collarT0) =
        (deriv (deriv (collarU δ L)) (L + collarT0)) ^ 2 :=
      cylHessianNormSq_axial_model (collarU δ L) (collarU_contDiff δ L) (p, L + collarT0)
    rw [hnorm, hu2]
    have ha0 : 0 ≤ collarA δ L := (collarA_pos δ L).le
    have habs : Real.sqrt ((collarA δ L * deriv (deriv collarEta) collarT0) ^ 2) =
        collarA δ L * |deriv (deriv collarEta) collarT0| := by
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg ha0]
    rw [habs]
    have hhalf : (|deriv (deriv collarEta) collarT0| / 2) * Real.exp (-(δ * L ^ 2)) ≤
        collarA δ L * |deriv (deriv collarEta) collarT0| := by
      have ha : collarA δ L = Real.exp (-(δ * L ^ 2)) := rfl
      nlinarith [abs_nonneg (deriv (deriv collarEta) collarT0)]
    exact hhalf

/-! ### Closing `prop:spectral-collar` -/

lemma collarF_contDiff (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L)) :
    ContDiff ℝ ∞ (collarF δ L) :=
  (collarF0_contDiff δ L hQ).add contDiff_const

lemma deriv_collarF (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L)) (x : ℝ) :
    deriv (collarF δ L) x = deriv (collarF0 δ L) x := by
  have hf0 : DifferentiableAt ℝ (collarF0 δ L) x :=
    (collarF0_contDiff δ L hQ).differentiable (by simp) x
  change deriv (fun y : ℝ => collarF0 δ L y + collarC δ L) x = _
  rw [deriv_add_const]

lemma deriv_deriv_collarF (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L)) (x : ℝ) :
    deriv (deriv (collarF δ L)) x = deriv (deriv (collarF0 δ L)) x := by
  have hfun : deriv (collarF δ L) = deriv (collarF0 δ L) := by
    funext y
    exact deriv_collarF δ L hQ y
  rw [hfun]

lemma collar_cylDriftLaplacian (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hden : ∀ x : ℝ, deriv (collarU δ L) x ≠ 0) (x : AppCyl) :
    cylDriftLaplacian (fun q : AppCyl => collarF δ L q.2)
        (fun q : AppCyl => collarU δ L q.2) x =
      - collarU δ L x.2 / 2 := by
  rw [appCyl_driftLaplacian_axial (collarF δ L) (collarU δ L)
    (collarF_contDiff δ L hQ) (collarU_contDiff δ L) x,
    deriv_collarF δ L hQ x.2]
  exact collar_eigen_equation δ L hQ hden x.2

lemma collar_cylDefectNormSq_eq (δ L : ℝ) (hQ : ContDiff ℝ ∞ (collarQ δ L)) (x : AppCyl) :
    cylDefectNormSq (fun q : AppCyl => collarF δ L q.2) x =
      cylDefectNormSq (fun q : AppCyl => collarF0 δ L q.2) x := by
  rw [cylDefectNormSq_axial_model (collarF δ L) (collarF_contDiff δ L hQ) x,
    cylDefectNormSq_axial_model (collarF0 δ L) (collarF0_contDiff δ L hQ) x,
    deriv_deriv_collarF δ L hQ x.2]

lemma collar_defect_support (δ L : ℝ) (hL : 0 ≤ L)
    (hQ : ContDiff ℝ ∞ (collarQ δ L)) (x : AppCyl)
    (hx : cylDefectNormSq (fun q : AppCyl => collarF δ L q.2) x ≠ 0) :
    L < |x.2| ∧ |x.2| < L + 1 := by
  rw [cylDefectNormSq_axial_model (collarF δ L) (collarF_contDiff δ L hQ) x,
    deriv_deriv_collarF δ L hQ x.2,
    deriv_deriv_collarF0_eq_half_add_Q δ L hQ x.2] at hx
  have hQne : deriv (collarQ δ L) x.2 ≠ 0 := by
    intro h0
    apply hx
    rw [h0]
    norm_num
  by_contra hnot
  have hx' : |x.2| < L + 1 / 4 ∨ L + 3 / 4 < |x.2| := by
    by_cases h1 : |x.2| ≤ L
    · left; linarith
    · right
      have h1' : L < |x.2| := lt_of_not_ge h1
      have h2 : L + 1 ≤ |x.2| := by
        by_contra hlt
        exact hnot ⟨h1', lt_of_not_ge hlt⟩
      linarith
  exact hQne (collarQ_deriv_eq_zero_of_not_sharp δ L x.2 hL hx')

lemma collar_l2_integrable {B0 Cq : ℝ} (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (δ L : ℝ) (ha1 : collarA δ L ≤ 1) (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hC : |collarC δ L - Real.log 2| ≤ Cq) (hH : ∀ x : ℝ, |collarH δ L x| ≤ Cq) :
    Integrable (fun q : AppCyl => (collarU δ L q.2) ^ 2 *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q)
      (appSphereVolume.prod (volume : Measure ℝ)) := by
  have hGprod : Integrable (fun q : AppCyl =>
      (2 * q.2 ^ 2 + 8 * B0 ^ 2) * Real.exp (-(q.2 ^ 2 / 4)))
      (appSphereVolume.prod (volume : Measure ℝ)) :=
    (integrable_gaussian_poly (8 * B0 ^ 2)).comp_snd appSphereVolume
  have hg : Integrable (fun q : AppCyl =>
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * Cq) *
        ((2 * q.2 ^ 2 + 8 * B0 ^ 2) * Real.exp (-(q.2 ^ 2 / 4))))
      (appSphereVolume.prod (volume : Measure ℝ)) :=
    hGprod.const_mul _
  refine Integrable.mono' hg ?_ ?_
  · unfold cylWeightedDensity
    apply Continuous.aestronglyMeasurable
    have hu : Continuous (fun q : AppCyl => collarU δ L q.2) :=
      (collarU_contDiff δ L).continuous.comp continuous_snd
    have hFcont : Continuous (fun q : AppCyl => collarF δ L q.2) := by
      unfold collarF
      exact ((continuous_collarF0 δ L hQ.continuous).comp continuous_snd).add continuous_const
    exact (hu.pow 2).mul (continuous_const.mul (Real.continuous_exp.comp hFcont.neg))
  · filter_upwards with q
    have hdens_nn : 0 ≤ cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q := by
      unfold cylWeightedDensity
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hdens_nn)]
    have ha0 : 0 ≤ collarA δ L := (collarA_pos δ L).le
    have hη : |collarEta (q.2 - L) - collarEta (-q.2 - L)| ≤ B0 + B0 :=
      (abs_sub_le_abs_add _ _).trans (by linarith [h0 (q.2 - L), h0 (-q.2 - L)])
    have hu_abs : |collarU δ L q.2| ≤ |q.2| + 2 * B0 := by
      have hu_eq : collarU δ L q.2 = q.2 + collarA δ L *
          (collarEta (q.2 - L) - collarEta (-q.2 - L)) := rfl
      rw [hu_eq]
      calc |q.2 + collarA δ L * (collarEta (q.2 - L) - collarEta (-q.2 - L))|
          ≤ |q.2| + |collarA δ L * (collarEta (q.2 - L) - collarEta (-q.2 - L))| :=
            abs_add_le _ _
        _ = |q.2| + collarA δ L * |collarEta (q.2 - L) - collarEta (-q.2 - L)| := by
            rw [abs_mul, abs_of_nonneg ha0]
        _ ≤ |q.2| + 1 * (B0 + B0) := by
            have := mul_le_mul ha1 hη (abs_nonneg _) (by norm_num)
            nlinarith
        _ = |q.2| + 2 * B0 := by ring
    have hu2 : (collarU δ L q.2) ^ 2 ≤ 2 * q.2 ^ 2 + 8 * B0 ^ 2 := by
      have h1 : (collarU δ L q.2) ^ 2 ≤ (|q.2| + 2 * B0) ^ 2 := by
        rw [← sq_abs (collarU δ L q.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      have h2 : (|q.2| + 2 * B0) ^ 2 ≤ 2 * q.2 ^ 2 + 8 * B0 ^ 2 := by
        rw [← sq_abs q.2]
        nlinarith [sq_nonneg (|q.2| - 2 * B0), sq_nonneg B0, abs_nonneg q.2]
      linarith
    have hdens := collarF_exp_upper δ L hC hH q.2
    have hdensity : cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q =
        (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2)) := rfl
    rw [hdensity]
    calc (collarU δ L q.2) ^ 2 *
          ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2)))
        ≤ (2 * q.2 ^ 2 + 8 * B0 ^ 2) *
            ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              (Real.exp (2 * Cq) * Real.exp (-(q.2 ^ 2 / 4)))) := by
          gcongr
      _ = (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * Cq) *
            ((2 * q.2 ^ 2 + 8 * B0 ^ 2) * Real.exp (-(q.2 ^ 2 / 4))) := by ring

lemma collar_l2_lower {B0 Cq : ℝ} (h0 : ∀ t : ℝ, |collarEta t| ≤ B0)
    (δ L : ℝ) (hL : 1 ≤ L) (ha1 : collarA δ L ≤ 1)
    (hQ : ContDiff ℝ ∞ (collarQ δ L))
    (hC : |collarC δ L - Real.log 2| ≤ Cq)
    (hH : ∀ x : ℝ, |collarH δ L x| ≤ Cq) (hCq1 : Cq ≤ 1) :
    (1 / 4 : ℝ) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
        ((1 / 2 : ℝ) * Real.exp (-2 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) * (4 * Real.pi) ≤
      ∫ q : AppCyl, (collarU δ L q.2) ^ 2 *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q ∂cylVolume := by
  rw [integral_cyl_eq_prod]
  let S : Set AppCyl := Set.univ ×ˢ Set.Icc (1 / 2 : ℝ) 1
  have hSmeas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hInt : Integrable (fun q : AppCyl => (collarU δ L q.2) ^ 2 *
      cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q)
      (appSphereVolume.prod (volume : Measure ℝ)) :=
    collar_l2_integrable h0 δ L ha1 hQ hC hH
  have hset : ∫ q in S, (collarU δ L q.2) ^ 2 *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q
        ∂(appSphereVolume.prod (volume : Measure ℝ)) ≤
      ∫ q : AppCyl, (collarU δ L q.2) ^ 2 *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q
        ∂(appSphereVolume.prod (volume : Measure ℝ)) := by
    refine setIntegral_le_integral hInt (Eventually.of_forall fun q => ?_)
    unfold cylWeightedDensity
    positivity
  let c0 : ℝ := (1 / 4 : ℝ) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
    ((1 / 2 : ℝ) * Real.exp (-2 : ℝ)) * Real.exp (-(1 / 4 : ℝ))
  have hSvol : (appSphereVolume.prod (volume : Measure ℝ)) S =
      ENNReal.ofReal (4 * Real.pi) := by
    change (appSphereVolume.prod (volume : Measure ℝ)) (Set.univ ×ˢ Set.Icc (1 / 2 : ℝ) 1) = _
    rw [Measure.prod_prod, Real.volume_Icc]
    have hsp : appSphereVolume Set.univ = ENNReal.ofReal (8 * Real.pi) := by
      have hr := appSphereVolume_real_univ
      rw [Measure.real_def] at hr
      rw [← ENNReal.ofReal_toReal (measure_ne_top appSphereVolume Set.univ), hr]
    rw [hsp, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hSreal : (appSphereVolume.prod (volume : Measure ℝ)).real S = 4 * Real.pi := by
    rw [Measure.real_def, hSvol, ENNReal.toReal_ofReal (by positivity)]
  have hSfin : (appSphereVolume.prod (volume : Measure ℝ)) S < ⊤ := by
    rw [hSvol]
    exact ENNReal.ofReal_lt_top
  have hc0_int : IntegrableOn (fun _ : AppCyl => c0) S
      (appSphereVolume.prod (volume : Measure ℝ)) :=
    integrableOn_const hSfin.ne
  have hmono : ∫ q in S, c0 ∂(appSphereVolume.prod (volume : Measure ℝ)) ≤
      ∫ q in S, (collarU δ L q.2) ^ 2 *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q
        ∂(appSphereVolume.prod (volume : Measure ℝ)) := by
    refine setIntegral_mono_on hc0_int hInt.integrableOn hSmeas fun q hq => ?_
    rcases hq with ⟨_, hq2⟩
    rw [Set.mem_Icc] at hq2
    have hqabs : |q.2| ≤ L := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hu : collarU δ L q.2 = q.2 := collarU_eq_self δ L q.2 hqabs
    have hu2 : (1 / 4 : ℝ) ≤ (collarU δ L q.2) ^ 2 := by
      rw [hu]
      nlinarith [hq2.1]
    have hexp_q : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-(q.2 ^ 2 / 4)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hq2.1, hq2.2]
    have hlow := collarF_exp_lower δ L hC hH hCq1 q.2
    have hdens : c0 ≤ (collarU δ L q.2) ^ 2 *
        cylWeightedDensity (fun q : AppCyl => collarF δ L q.2) q := by
      unfold cylWeightedDensity
      have h1 : ((1 / 2 : ℝ) * Real.exp (-2 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) ≤
          Real.exp (-(collarF δ L q.2)) :=
        (mul_le_mul_of_nonneg_left hexp_q (by positivity)).trans hlow
      have h2 : (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
            (((1 / 2 : ℝ) * Real.exp (-2 : ℝ)) * Real.exp (-(1 / 4 : ℝ))) ≤
          (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      calc c0 = (1 / 4 : ℝ) * ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
              (((1 / 2 : ℝ) * Real.exp (-2 : ℝ)) * Real.exp (-(1 / 4 : ℝ)))) := by
            dsimp [c0]; ring
        _ ≤ (collarU δ L q.2) ^ 2 *
              ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(collarF δ L q.2))) := by
            gcongr
    exact hdens
  have hconst : ∫ q in S, c0 ∂(appSphereVolume.prod (volume : Measure ℝ)) =
      c0 * (4 * Real.pi) := by
    rw [setIntegral_const, smul_eq_mul, hSreal, mul_comm]
  dsimp [c0] at hconst hmono ⊢
  linarith

lemma integral_withDensity_cylWeightedDensity (f u : AppCyl → ℝ)
    (hf : Continuous f) :
    ∫ x : AppCyl, (u x) ^ 2 ∂(cylVolume.withDensity
        (fun x => ENNReal.ofReal (cylWeightedDensity f x))) =
      ∫ x : AppCyl, (u x) ^ 2 * cylWeightedDensity f x ∂cylVolume := by
  let _ : MeasurableSpace AppCyl :=
    DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
  let _ : BorelSpace AppCyl := ⟨rfl⟩
  have hdens_cont : Continuous (fun x : AppCyl => cylWeightedDensity f x) := by
    unfold cylWeightedDensity
    exact continuous_const.mul (Real.continuous_exp.comp hf.neg)
  have hmeas : Measurable (fun x : AppCyl => ENNReal.ofReal (cylWeightedDensity f x)) :=
    ENNReal.continuous_ofReal.measurable.comp hdens_cont.measurable
  have hlt : ∀ᵐ x ∂cylVolume, ENNReal.ofReal (cylWeightedDensity f x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hnonneg : 0 ≤ cylWeightedDensity f x := by
    unfold cylWeightedDensity
    positivity
  dsimp only
  rw [ENNReal.toReal_ofReal hnonneg, smul_eq_mul, mul_comm]

lemma tendsto_mul_collarA_zero (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun L : ℝ => L * collarA δ L) atTop (𝓝 0) := by
  have hlin : Tendsto (fun L : ℝ => δ⁻¹ * ((δ * L) * Real.exp (-(δ * L)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => (δ * L) * Real.exp (-(δ * L))) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Tendsto.const_mul_atTop hδ tendsto_id)
      simpa only [Function.comp_def, id_eq, pow_one] using h0
    simpa using h1.const_mul δ⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact mul_nonneg hL (collarA_pos δ L).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hsq : L ≤ L ^ 2 := by nlinarith
    have hexp : collarA δ L ≤ Real.exp (-(δ * L)) := by
      unfold collarA
      apply Real.exp_le_exp.mpr
      nlinarith
    calc L * collarA δ L ≤ L * Real.exp (-(δ * L)) :=
          mul_le_mul_of_nonneg_left hexp (by linarith)
      _ = δ⁻¹ * ((δ * L) * Real.exp (-(δ * L))) := by
          field_simp [hδ.ne']

/-- The part of `prop:spectral-collar` proved in this file: all clauses of
`PropSpectralCollarStatement` except the all-orders `C^k` defect estimate and the spectral
assertion that `u_L` spans the first positive eigenspace. -/
def PropSpectralCollarStatementCore : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 32 →
    ∃ C c a b : ℝ, 0 < C ∧ 0 < c ∧ 0 < a ∧ 0 < b ∧
      ∀ᶠ L in Filter.atTop,
        ∃ (f u : AppCyl → ℝ),
          ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ f ∧
          ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u ∧
          (∀ x, f (cylReflection x) = f x) ∧
          (∀ x, u (cylReflection x) = - u x) ∧
          (∫ x, cylWeightedDensity f x ∂cylVolume = 1) ∧
          (∀ x, cylDriftLaplacian f u x = - u x / 2) ∧
          (∀ (p q : SpatialNeckSphere) (z : ℝ), u (p, z) = u (q, z)) ∧
          (∀ x, |x.2| ≤ L → u x = x.2) ∧
          (∀ x, L + 1 ≤ |x.2| → u x = x.2) ∧
          (a ≤ ∫ x, (u x) ^ 2 ∂(cylVolume.withDensity
            (fun x => ENNReal.ofReal (cylWeightedDensity f x))) ∧
            ∫ x, (u x) ^ 2 ∂(cylVolume.withDensity
              (fun x => ENNReal.ofReal (cylWeightedDensity f x))) ≤ b) ∧
          (∀ x, cylDefectNormSq f x ≠ 0 → L < |x.2| ∧ |x.2| < L + 1) ∧
          (∫ x, (cylHessianNormSq u x + cylDefectNormSq f x) *
              cylWeightedDensity f x ∂cylVolume ≤
            C * (1 + L) ^ 2 * Real.exp (-(1 / 4 + 2 * δ) * L ^ 2)) ∧
          (∃ x : AppCyl, L < |x.2| ∧ |x.2| < L + 1 ∧
            c * Real.exp (-(δ * L ^ 2)) ≤ Real.sqrt (cylHessianNormSq u x))

/-- Unconditional proof of the core part of `prop:spectral-collar`. -/
theorem prop_spectral_collar_core : PropSpectralCollarStatementCore := by
  intro δ hδ hδ32
  obtain ⟨B0, hB0⟩ := collarEta_bound
  obtain ⟨B1, hB1⟩ := collarEta_deriv_bound
  obtain ⟨B2, hB2⟩ := collarEta_second_deriv_bound
  obtain ⟨B3, hB3⟩ := collarEta_third_deriv_bound
  let M : ℝ := |B0| + |B1| + |B2| + |B3| + 1
  let C0 : ℝ := 4 * M ^ 2 + (4 * (3 * M + 10 * M ^ 2)) ^ 2 + 1
  let I0 : ℝ := ∫ x : ℝ, Real.exp (-(x ^ 2 / 4))
  let I2 : ℝ := ∫ x : ℝ, x ^ 2 * Real.exp (-(x ^ 2 / 4))
  let C : ℝ := C0 * Real.exp 2 * (4 * Real.pi) ^ (-(3 : ℝ) / 2) * 8 * Real.pi
  let c : ℝ := |deriv (deriv collarEta) collarT0| / 2
  let a : ℝ := (1 / 4 : ℝ) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
    ((1 / 2 : ℝ) * Real.exp (-2 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) * (4 * Real.pi)
  let b : ℝ := (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp 2 * (8 * Real.pi) *
    (2 * I2 + 8 * B0 ^ 2 * I0) + 1
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hC0pos : 0 < C0 := by dsimp [C0]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hcpos : 0 < c := by
    dsimp [c]
    exact half_pos (abs_pos.mpr collarT0_spec)
  have hapos : 0 < a := by
    dsimp [a]
    have h1 : (0 : ℝ) < (4 * Real.pi) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hbpos : 0 < b := by
    dsimp [b]
    have hI0 : 0 ≤ I0 := integral_nonneg fun _ => (Real.exp_pos _).le
    have hI2 : 0 ≤ I2 := integral_nonneg fun x => mul_nonneg (sq_nonneg x) (Real.exp_pos _).le
    have h1 : (0 : ℝ) < (4 * Real.pi) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  refine ⟨C, c, a, b, hCpos, hcpos, hapos, hbpos, ?_⟩
  let CqFn : ℝ → ℝ := fun L => 2 * collarA δ L * (2 * B2 + B0 + (L + 1) * B1)
  have hCq_tend : Tendsto CqFn atTop (𝓝 0) := by
    have hA0 := tendsto_collarA_zero δ hδ
    have hLA0 := tendsto_mul_collarA_zero δ hδ
    have heq : CqFn = fun L : ℝ =>
        2 * (2 * B2 + B0 + B1) * collarA δ L + (2 * B1) * (L * collarA δ L) := by
      funext L
      dsimp [CqFn]
      ring
    rw [heq]
    have h1 := hA0.const_mul (2 * (2 * B2 + B0 + B1))
    have h2 := hLA0.const_mul (2 * B1)
    simpa using h1.add h2
  have hCq1_ev : ∀ᶠ L in atTop, CqFn L ≤ 1 :=
    hCq_tend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have ha1_ev : ∀ᶠ L in atTop, collarA δ L ≤ 1 :=
    (tendsto_collarA_zero δ hδ).eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_deriv_collarU_ge_half δ hδ,
    ha1_ev, hCq1_ev] with L hL1 hD ha1 hCq1
  have hL0 : 0 ≤ L := by linarith
  have hden : ∀ x : ℝ, deriv (collarU δ L) x ≠ 0 := fun x => by linarith [hD x]
  have hQ : ContDiff ℝ ∞ (collarQ δ L) := collarQ_contDiff_of_ge_half δ L hD
  have hQint : Integrable (collarQ δ L) := collarQ_integrable δ L hL0 hQ
  have hIntQ : ∫ x, |collarQ δ L x| ≤ CqFn L :=
    integral_abs_collarQ_le hB0 hB1 hB2 δ L hL0 hQ hD
  have hH : ∀ x : ℝ, |collarH δ L x| ≤ CqFn L :=
    collarH_abs_le δ L hQint hIntQ
  have hC_bnd : |collarC δ L - Real.log 2| ≤ CqFn L :=
    collarC_bounds δ L hQ.continuous hH
  let f : AppCyl → ℝ := fun q => collarF δ L q.2
  let u : AppCyl → ℝ := fun q => collarU δ L q.2
  refine ⟨f, u, (collarF_contDiff δ L hQ).contMDiff.comp contMDiff_snd,
    (collarU_contDiff δ L).contMDiff.comp contMDiff_snd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [f, cylReflection]
    exact collarF_even δ L x.2
  · intro x
    simp only [u, cylReflection]
    exact collarU_odd δ L x.2
  · exact collarF_mass δ L hQ.continuous hH
  · intro x
    exact collar_cylDriftLaplacian δ L hQ hden x
  · intro p q z
    rfl
  · intro x hx
    exact collarU_eq_self δ L x.2 hx
  · intro x hx
    exact collarU_eq_self_outer δ L x.2 hL0 hx
  · constructor
    · rw [integral_withDensity_cylWeightedDensity f u
        ((collarF_contDiff δ L hQ).continuous.comp continuous_snd)]
      exact collar_l2_lower hB0 δ L hL1 ha1 hQ hC_bnd hH hCq1
    · rw [integral_withDensity_cylWeightedDensity f u
        ((collarF_contDiff δ L hQ).continuous.comp continuous_snd)]
      have hup := collar_l2_upper hB0 δ L ha1 hQ hC_bnd hH
      have hexp2 : Real.exp (2 * CqFn L) ≤ Real.exp 2 :=
        Real.exp_le_exp.mpr (by linarith)
      have hI0nn : 0 ≤ I0 := integral_nonneg fun _ => (Real.exp_pos _).le
      have hI2nn : 0 ≤ I2 := integral_nonneg fun x => mul_nonneg (sq_nonneg x) (Real.exp_pos _).le
      have hup' : (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (2 * CqFn L) * (8 * Real.pi) *
            (2 * I2 + 8 * B0 ^ 2 * I0) ≤ b := by
        dsimp [b]
        have hterm : 0 ≤ (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (8 * Real.pi) *
            (2 * I2 + 8 * B0 ^ 2 * I0) := by
          have h4 : (0 : ℝ) < (4 * Real.pi) ^ (-(3 : ℝ) / 2) :=
            Real.rpow_pos_of_pos (by positivity) _
          positivity
        have hmul := mul_le_mul_of_nonneg_left hexp2 hterm
        linarith
      exact hup.trans hup'
  · intro x hx
    exact collar_defect_support δ L hL0 hQ x hx
  · have hE := collar_energy_integral_le hB0 hB1 hB2 hB3 δ L hL0 ha1 hQ hden hD
      rfl (le_refl C0) hC_bnd hH
    dsimp only [f, u]
    simp_rw [collar_cylDefectNormSq_eq δ L hQ]
    refine hE.trans ?_
    have hexp2 : Real.exp (2 * CqFn L) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by linarith)
    have hfac : 0 ≤ C0 * (4 * Real.pi) ^ (-(3 : ℝ) / 2) * 8 * Real.pi *
        (1 + L) ^ 2 * Real.exp (-(1 / 4 + 2 * δ) * L ^ 2) := by
      have h4 : (0 : ℝ) < (4 * Real.pi) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by positivity) _
      positivity
    have hmul := mul_le_mul_of_nonneg_left hexp2 hfac
    change (C0 * Real.exp (2 * CqFn L) * (4 * Real.pi) ^ (-(3 : ℝ) / 2) * 8 * Real.pi) *
        (1 + L) ^ 2 * Real.exp (-(1 / 4 + 2 * δ) * L ^ 2) ≤
      C * (1 + L) ^ 2 * Real.exp (-(1 / 4 + 2 * δ) * L ^ 2)
    dsimp [C]
    linarith
  · exact collar_hessian_lower δ L hL1

/-! ### Faithfully repaired `prop:mixed-kernel` statement -/

/-- Repaired `PropMixedKernelStatement` (`paper/generic-type-i.tex`, lines 29236--29252):
quantifying the error sequence `e : ℝ → ℝ` with `e_L = o(L⁻¹ e^{-δL²})` outside
`∀ᶠ L in Filter.atTop`, and also recording positivity and unit mass of the conjugate heat
probability measures `mixedMeasure δ L θ`. -/
def PropMixedKernelStatementFixed : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 32 →
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ L in Filter.atTop,
        mixedDissipation δ L ≤ C * L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2)) ∧
      (∀ L θ : ℝ, ∀ x : AppCyl,
        mixedDensity δ L θ (cylReflection x) = mixedDensity δ L θ x) ∧
      (∀ L : ℝ, ∀ θ : ℝ, 0 < θ → ∀ x : AppCyl, 0 < mixedDensity δ L θ x) ∧
      (∀ L : ℝ, ∀ θ : ℝ, 0 < θ → mixedMeasure δ L θ Set.univ = 1) ∧
      (∀ e : ℝ → ℝ,
        Tendsto (fun L' : ℝ => e L' / (L'⁻¹ * Real.exp (-(δ * L' ^ 2))))
          Filter.atTop (𝓝 0) →
        ∀ᶠ L in Filter.atTop,
          ∀ (u : ℝ → ℝ → SpatialNeckSphere → ℝ),
            ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞
              (fun q : AppCyl => u L q.2 q.1) →
            ¬ ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ p : SpatialNeckSphere,
              |appCylMetric.inner (p, x)
                  (DifferentialGeometry.Geometry.Operator.gradFun
                    (I := SpatialNeckCylinderModel) appCylMetric
                    (fun q : AppCyl => u L q.2 q.1) (p, x))
                  (DifferentialGeometry.Geometry.Operator.gradFun
                    (I := SpatialNeckCylinderModel) appCylMetric
                    (fun q : AppCyl => u L q.2 q.1) (p, x)) - 1| +
                Real.sqrt (cylHessianNormSq (fun q : AppCyl => u L q.2 q.1) (p, x)) +
                |2 * appCylMetric.inner (p, x)
                    (DifferentialGeometry.Geometry.Operator.gradFun
                      (I := SpatialNeckCylinderModel) appCylMetric
                      (fun q : AppCyl => - Real.log (mixedDensity δ L 1 q)) (p, x))
                    (DifferentialGeometry.Geometry.Operator.gradFun
                      (I := SpatialNeckCylinderModel) appCylMetric
                      (fun q : AppCyl => u L q.2 q.1) (p, x)) - u L x p| ≤ e L)

/-! ### Closing `prop:mixed-kernel` (shrinking cylinder, Gaussian mixture, Bayes, splitting) -/

/-- The scaled sphere metric `2θ g_{S²(1)}` on `SpatialNeckSphere`. -/
noncomputable def shrinkingSphereMetric (θ : ℝ) (hθ : 0 < θ) :
    SmoothRiemannianMetric (𝓡 2) SpatialNeckSphere :=
  DifferentialGeometry.scaleMetric (2 * θ) (by positivity)
    (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))

lemma shrinkingCylMetric_eq_cylinderMetric (θ : ℝ) (hθ : 0 < θ) :
    shrinkingCylMetric θ hθ =
      DifferentialGeometry.Geometry.Metric.cylinderMetric (shrinkingSphereMetric θ hθ) := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, z⟩ ⟨v, a⟩ ⟨w, b⟩
  apply (DifferentialGeometry.Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner
    (1 - θ) (by linarith) y z v w a b).trans
  have h1 := DifferentialGeometry.Geometry.Metric.cylinderMetric_inner
    (shrinkingSphereMetric θ hθ) (y, z) (v, a) (w, b)
  have h2 : (shrinkingSphereMetric θ hθ).inner y v w =
      (2 * θ) * (DifferentialGeometry.Geometry.roundMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v w :=
    DifferentialGeometry.scaleMetric_inner (2 * θ) (by positivity) _ y v w
  linarith [h1, h2]

lemma shrinkingSphereVolume_real_univ (θ : ℝ) (hθ : 0 < θ) :
    (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
      (M := SpatialNeckSphere) (shrinkingSphereMetric θ hθ)).real Set.univ =
      8 * Real.pi * θ := by
  rw [Measure.real_def, shrinkingSphereMetric,
    DifferentialGeometry.Integral.Measure.volume_scale_apply (I := 𝓡 2)
      (M := SpatialNeckSphere) (2 * θ) (by positivity)]
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 from finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt (by positivity),
    DifferentialGeometry.Geometry.Sphere.volume_roundMetric,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

lemma shrinkingCylVolume_eq_prod (θ : ℝ) (hθ : 0 < θ) :
    shrinkingCylVolume θ hθ =
      cast (congrArg (fun m : MeasurableSpace (SpatialNeckSphere × ℝ) =>
        @Measure (SpatialNeckSphere × ℝ) m)
        (BorelSpace.measurable_eq (α := SpatialNeckSphere × ℝ)))
      ((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
        (M := SpatialNeckSphere) (shrinkingSphereMetric θ hθ)).prod (volume : Measure ℝ)) := by
  have hinner : ∀ (y : SpatialNeckSphere) (s : ℝ)
      (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (shrinkingCylMetric θ hθ).inner (y, s) (v, a) (w, c) =
        (shrinkingSphereMetric θ hθ).inner y v w + a * c := by
    intro y s v w a c
    rw [shrinkingCylMetric_eq_cylinderMetric θ hθ]
    exact DifferentialGeometry.Geometry.Metric.cylinderMetric_inner
      (shrinkingSphereMetric θ hθ) (y, s) (v, a) (w, c)
  rw [shrinkingCylVolume,
    DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_product_real_of_inner_eq
      (I := 𝓡 2) (shrinkingSphereMetric θ hθ) (shrinkingCylMetric θ hθ) hinner]

lemma integral_shrinkingCyl_eq_prod (θ : ℝ) (hθ : 0 < θ) (F : AppCyl → ℝ) :
    ∫ q : AppCyl, F q ∂(shrinkingCylVolume θ hθ) =
      ∫ q : AppCyl, F q ∂((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := 𝓡 2) (M := SpatialNeckSphere) (shrinkingSphereMetric θ hθ)).prod
        (volume : Measure ℝ)) := by
  rw [shrinkingCylVolume_eq_prod θ hθ]
  exact integral_cast_measurableSpace
    (BorelSpace.measurable_eq (α := SpatialNeckSphere × ℝ)) _ F

lemma shrinkingCyl_integral_axial (θ : ℝ) (hθ : 0 < θ) (F : ℝ → ℝ) :
    ∫ q : AppCyl, F q.2 ∂(shrinkingCylVolume θ hθ) = (8 * Real.pi * θ) * ∫ x : ℝ, F x := by
  let _ : IsFiniteMeasure (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := 𝓡 2) (M := SpatialNeckSphere) (shrinkingSphereMetric θ hθ)) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  rw [integral_shrinkingCyl_eq_prod θ hθ, MeasureTheory.integral_fun_snd,
    shrinkingSphereVolume_real_univ θ hθ, smul_eq_mul]

lemma integrable_shrinkingCyl_axial {θ : ℝ} (hθ : 0 < θ) {g : ℝ → ℝ}
    (hg : Integrable g (volume : Measure ℝ)) :
    Integrable (fun q : AppCyl => g q.2) (shrinkingCylVolume θ hθ) := by
  let h := shrinkingSphereMetric θ hθ
  have hfin : IsFiniteMeasure
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
        (M := SpatialNeckSphere) h) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  have hg' : Integrable (fun q : SpatialNeckSphere × ℝ => g q.2)
      ((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := 𝓡 2)
        (M := SpatialNeckSphere) h).prod (volume : Measure ℝ)) :=
    @Integrable.comp_snd SpatialNeckSphere ℝ ℝ _ _ _ _ _ _ hg _ hfin
  rw [shrinkingCylVolume_eq_prod θ hθ]
  exact integrable_cast_measurableSpace
    (BorelSpace.measurable_eq (α := SpatialNeckSphere × ℝ)) _ hg'

/-- The 1D heat kernel `G_θ(y) = (4πθ)^{-1/2} exp(-y²/(4θ))`. -/
noncomputable def mixedG (θ y : ℝ) : ℝ :=
  (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / (4 * θ))

lemma mixedG_pos {θ : ℝ} (hθ : 0 < θ) (y : ℝ) : 0 < mixedG θ y := by
  unfold mixedG
  have h1 : 0 < (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  positivity

lemma mixedG_contDiff (θ : ℝ) : ContDiff ℝ ∞ (mixedG θ) := by
  unfold mixedG
  exact contDiff_const.mul (Real.continuous_exp.comp (by continuity) |> fun _ =>
    (((contDiff_id.pow 2).neg).div_const (4 * θ)).exp)

lemma hasDerivAt_mixedG {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    HasDerivAt (mixedG θ) (-(y / (2 * θ)) * mixedG θ y) y := by
  have hpow : HasDerivAt (fun z : ℝ => -(z ^ 2) / (4 * θ)) (-(y / (2 * θ))) y := by
    have h1 := ((hasDerivAt_id y).pow 2).neg.div_const (4 * θ)
    have h1' : HasDerivAt (fun z : ℝ => -(z ^ 2) / (4 * θ)) (-(2 * y ^ (2 - 1) * 1) / (4 * θ)) y :=
      h1
    refine h1'.congr_deriv ?_
    field_simp [hθ.ne']
    ring
  have hexp := hpow.exp
  have hmul := hexp.const_mul ((4 * Real.pi * θ) ^ (-(1 : ℝ) / 2))
  have hval : (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
      (Real.exp (-(y ^ 2) / (4 * θ)) * -(y / (2 * θ))) = -(y / (2 * θ)) * mixedG θ y := by
    unfold mixedG
    ring
  rw [hval] at hmul
  exact hmul

lemma deriv_mixedG {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    deriv (mixedG θ) y = -(y / (2 * θ)) * mixedG θ y :=
  (hasDerivAt_mixedG hθ y).deriv

lemma integrable_mixedG_shift {θ : ℝ} (hθ : 0 < θ) (z : ℝ) :
    Integrable (fun x : ℝ => mixedG θ (x - z)) volume := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-(1 / (4 * θ)) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (b := 1 / (4 * θ)) (by positivity)
  have h1 : Integrable (fun x : ℝ => mixedG θ x) volume := by
    convert h0.const_mul ((4 * Real.pi * θ) ^ (-(1 : ℝ) / 2)) using 1
    ext x
    unfold mixedG
    congr 2
    ring
  have hmap : Measure.map (fun x : ℝ => x - z) (volume : Measure ℝ) = volume := by
    simpa only [sub_eq_add_neg] using
      (MeasureTheory.map_add_right_eq_self (μ := (volume : Measure ℝ)) (-z))
  have hm : AEStronglyMeasurable (fun x : ℝ => mixedG θ x)
      (Measure.map (fun x : ℝ => x - z) (volume : Measure ℝ)) := by
    rw [hmap]
    exact h1.aestronglyMeasurable
  rw [← hmap] at h1
  exact (integrable_map_measure hm (measurable_id.sub measurable_const).aemeasurable).mp h1

lemma integral_mixedG_shift {θ : ℝ} (hθ : 0 < θ) (z : ℝ) :
    ∫ x : ℝ, mixedG θ (x - z) = 1 := by
  have hmap : Measure.map (fun x : ℝ => x - z) (volume : Measure ℝ) = volume := by
    simpa only [sub_eq_add_neg] using
      (MeasureTheory.map_add_right_eq_self (μ := (volume : Measure ℝ)) (-z))
  have hshift : (∫ x : ℝ, mixedG θ (x - z)) = ∫ x : ℝ, mixedG θ x := by
    calc ∫ x : ℝ, mixedG θ (x - z)
        = ∫ x : ℝ, mixedG θ x ∂(Measure.map (fun y : ℝ => y - z) (volume : Measure ℝ)) := by
          rw [integral_map (continuous_sub_right z).measurable.aemeasurable
            (mixedG_contDiff θ).continuous.aestronglyMeasurable]
      _ = ∫ x : ℝ, mixedG θ x := by rw [hmap]
  rw [hshift]
  unfold mixedG
  rw [integral_const_mul]
  have hg := integral_gaussian (1 / (4 * θ))
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * θ))) =
      fun x : ℝ => Real.exp (-(1 / (4 * θ)) * x ^ 2) := by
    ext x; ring_nf
  rw [heq, hg]
  have hdiv : Real.pi / (1 / (4 * θ)) = 4 * Real.pi * θ := by
    field_simp
  rw [hdiv, Real.sqrt_eq_rpow]
  have hpos : (0 : ℝ) < 4 * Real.pi * θ := by positivity
  rw [← Real.rpow_add hpos]
  norm_num

lemma mixedWeights_nonneg {δ : ℝ} (hδ : 0 < δ) (L : ℝ) (i : Fin 3) :
    0 ≤ mixedWeights δ L i := by
  have hp : Real.exp (-(1 / 4 + δ) * L ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg L]
  have hp0 : 0 ≤ Real.exp (-(1 / 4 + δ) * L ^ 2) := (Real.exp_pos _).le
  fin_cases i <;> simp only [mixedWeights] <;> linarith

lemma mixedWeights_sum (δ L : ℝ) : ∑ i : Fin 3, mixedWeights δ L i = 1 := by
  rw [Fin.sum_univ_three]
  simp only [mixedWeights]
  ring

/-- The axial Gaussian mixture `K_θ(x) = ∑_i w_i G_θ(x - z_i)`. -/
noncomputable def mixedK (δ L θ x : ℝ) : ℝ :=
  ∑ i : Fin 3, mixedWeights δ L i * mixedG θ (x - mixedCenters L i)

/-- The first moment numerator `∑_i w_i z_i G_θ(x - z_i)`. -/
noncomputable def mixedN (δ L θ x : ℝ) : ℝ :=
  ∑ i : Fin 3, mixedWeights δ L i * mixedCenters L i * mixedG θ (x - mixedCenters L i)

/-- The second moment numerator `∑_i w_i z_i² G_θ(x - z_i)`. -/
noncomputable def mixedM2 (δ L θ x : ℝ) : ℝ :=
  ∑ i : Fin 3, mixedWeights δ L i * (mixedCenters L i) ^ 2 * mixedG θ (x - mixedCenters L i)

/-- The conditional mean `m_θ(x) = E[Z | X = x]`. -/
noncomputable def mixedMean (δ L θ x : ℝ) : ℝ :=
  mixedN δ L θ x / mixedK δ L θ x

/-- The conditional variance `V_θ(x) = Var(Z | X = x)`. -/
noncomputable def mixedVar (δ L θ x : ℝ) : ℝ :=
  mixedM2 δ L θ x / mixedK δ L θ x - (mixedMean δ L θ x) ^ 2

lemma mixedK_pos {δ : ℝ} (hδ : 0 < δ) (L : ℝ) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    0 < mixedK δ L θ x := by
  unfold mixedK
  rw [Fin.sum_univ_three]
  have hw0 := mixedWeights_nonneg hδ L 0
  have hp : 0 < Real.exp (-(1 / 4 + δ) * L ^ 2) := Real.exp_pos _
  have hg0 := mixedG_pos hθ (x - mixedCenters L 0)
  have hg1 := mixedG_pos hθ (x - mixedCenters L 1)
  have hg2 := mixedG_pos hθ (x - mixedCenters L 2)
  have h0 : 0 ≤ mixedWeights δ L 0 * mixedG θ (x - mixedCenters L 0) :=
    mul_nonneg hw0 hg0.le
  have h1 : 0 < mixedWeights δ L 1 * mixedG θ (x - mixedCenters L 1) := by
    rw [mixedWeights]
    positivity
  have h2 : 0 < mixedWeights δ L 2 * mixedG θ (x - mixedCenters L 2) := by
    rw [mixedWeights]
    positivity
  linarith

lemma mixedDensity_eq_mixedK (δ L θ : ℝ) (q : AppCyl) :
    mixedDensity δ L θ q = mixedK δ L θ q.2 / (8 * Real.pi * θ) := by
  unfold mixedDensity mixedK mixedG
  rw [Fin.sum_univ_three]
  simp only [mixedWeights, mixedCenters, sub_zero, sub_neg_eq_add]

lemma mixedK_contDiff (δ L θ : ℝ) : ContDiff ℝ ∞ (mixedK δ L θ) := by
  unfold mixedK
  refine ContDiff.sum fun i _ => ?_
  exact contDiff_const.mul ((mixedG_contDiff θ).comp (contDiff_id.sub contDiff_const))

lemma mixedN_contDiff (δ L θ : ℝ) : ContDiff ℝ ∞ (mixedN δ L θ) := by
  unfold mixedN
  refine ContDiff.sum fun i _ => ?_
  exact contDiff_const.mul ((mixedG_contDiff θ).comp (contDiff_id.sub contDiff_const))

lemma mixedM2_contDiff (δ L θ : ℝ) : ContDiff ℝ ∞ (mixedM2 δ L θ) := by
  unfold mixedM2
  refine ContDiff.sum fun i _ => ?_
  exact contDiff_const.mul ((mixedG_contDiff θ).comp (contDiff_id.sub contDiff_const))

lemma mixedK_integrable (δ L : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (mixedK δ L θ) volume := by
  unfold mixedK
  refine integrable_finsetSum Finset.univ fun i _ => ?_
  exact (integrable_mixedG_shift hθ (mixedCenters L i)).const_mul _

lemma integral_mixedK (δ L : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, mixedK δ L θ x = 1 := by
  unfold mixedK
  rw [integral_finsetSum Finset.univ fun i _ =>
    (integrable_mixedG_shift hθ (mixedCenters L i)).const_mul _]
  simp_rw [integral_const_mul, integral_mixedG_shift hθ, mul_one]
  exact mixedWeights_sum δ L

lemma mixedM2_integrable (δ L : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (mixedM2 δ L θ) volume := by
  unfold mixedM2
  refine integrable_finsetSum Finset.univ fun i _ => ?_
  exact (integrable_mixedG_shift hθ (mixedCenters L i)).const_mul _

lemma integral_mixedM2 (δ L : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, mixedM2 δ L θ x = L ^ 2 * Real.exp (-(1 / 4 + δ) * L ^ 2) := by
  unfold mixedM2
  rw [integral_finsetSum Finset.univ fun i _ =>
    (integrable_mixedG_shift hθ (mixedCenters L i)).const_mul _]
  simp_rw [integral_const_mul, integral_mixedG_shift hθ, mul_one,
    Fin.sum_univ_three]
  simp only [mixedWeights, mixedCenters]
  ring

lemma mixedMeasure_univ {δ : ℝ} (hδ : 0 < δ) (L : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    mixedMeasure δ L θ Set.univ = 1 := by
  let _ : MeasurableSpace AppCyl :=
    DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
  let _ : BorelSpace AppCyl := ⟨rfl⟩
  unfold mixedMeasure
  rw [dite_eq_left_of_eq_true (eq_true hθ),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcont : Continuous (mixedDensity δ L θ) := by
    have hfun : mixedDensity δ L θ = fun q : AppCyl => mixedK δ L θ q.2 / (8 * Real.pi * θ) :=
      funext (mixedDensity_eq_mixedK δ L θ)
    rw [hfun]
    exact ((mixedK_contDiff δ L θ).continuous.comp continuous_snd).div_const _
  have hnonneg : ∀ q : AppCyl, 0 ≤ mixedDensity δ L θ q :=
    fun q => (mixedDensity_pos δ L hδ hθ q).le
  have hint : Integrable (mixedDensity δ L θ) (shrinkingCylVolume θ hθ) := by
    have heq : mixedDensity δ L θ = fun q : AppCyl => mixedK δ L θ q.2 / (8 * Real.pi * θ) :=
      funext (mixedDensity_eq_mixedK δ L θ)
    rw [heq]
    exact integrable_shrinkingCyl_axial hθ ((mixedK_integrable δ L hθ).div_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)]
  have hint_eq : ∫ q : AppCyl, mixedDensity δ L θ q ∂(shrinkingCylVolume θ hθ) = 1 := by
    have heq : mixedDensity δ L θ = fun q : AppCyl => mixedK δ L θ q.2 / (8 * Real.pi * θ) :=
      funext (mixedDensity_eq_mixedK δ L θ)
    rw [heq, shrinkingCyl_integral_axial θ hθ (fun y => mixedK δ L θ y / (8 * Real.pi * θ)),
      integral_div, integral_mixedK δ L hθ]
    field_simp [hθ.ne', Real.pi_ne_zero]
  rw [hint_eq, ENNReal.ofReal_one]

lemma hasDerivAt_mixedK (δ L : ℝ) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (mixedK δ L θ) (-(x * mixedK δ L θ x - mixedN δ L θ x) / (2 * θ)) x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasDerivAt (fun y : ℝ => mixedWeights δ L i * mixedG θ (y - mixedCenters L i))
        (mixedWeights δ L i * (-((x - mixedCenters L i) / (2 * θ)) *
          mixedG θ (x - mixedCenters L i))) x := by
    intro i _
    have hcomp := (hasDerivAt_mixedG hθ (x - mixedCenters L i)).comp x
      ((hasDerivAt_id x).sub_const (mixedCenters L i))
    have hm := hcomp.const_mul (mixedWeights δ L i)
    change HasDerivAt (fun y : ℝ => mixedWeights δ L i * mixedG θ (y - mixedCenters L i))
      (mixedWeights δ L i * (-((x - mixedCenters L i) / (2 * θ)) *
        mixedG θ (x - mixedCenters L i) * 1)) x at hm
    simpa only [mul_one] using hm
  have hsum := HasDerivAt.fun_sum hterm
  have hsub : -(x * mixedK δ L θ x - mixedN δ L θ x) / (2 * θ) =
      ∑ i : Fin 3, mixedWeights δ L i * (-((x - mixedCenters L i) / (2 * θ)) *
        mixedG θ (x - mixedCenters L i)) := by
    unfold mixedK mixedN
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsub]
  exact hsum

lemma hasDerivAt_mixedN (δ L : ℝ) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (mixedN δ L θ) (-(x * mixedN δ L θ x - mixedM2 δ L θ x) / (2 * θ)) x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasDerivAt (fun y : ℝ =>
        mixedWeights δ L i * mixedCenters L i * mixedG θ (y - mixedCenters L i))
        (mixedWeights δ L i * mixedCenters L i * (-((x - mixedCenters L i) / (2 * θ)) *
          mixedG θ (x - mixedCenters L i))) x := by
    intro i _
    have hcomp := (hasDerivAt_mixedG hθ (x - mixedCenters L i)).comp x
      ((hasDerivAt_id x).sub_const (mixedCenters L i))
    have hm := hcomp.const_mul (mixedWeights δ L i * mixedCenters L i)
    change HasDerivAt (fun y : ℝ =>
        mixedWeights δ L i * mixedCenters L i * mixedG θ (y - mixedCenters L i))
      (mixedWeights δ L i * mixedCenters L i * (-((x - mixedCenters L i) / (2 * θ)) *
        mixedG θ (x - mixedCenters L i) * 1)) x at hm
    simpa only [mul_one] using hm
  have hsum := HasDerivAt.fun_sum hterm
  have hsub : -(x * mixedN δ L θ x - mixedM2 δ L θ x) / (2 * θ) =
      ∑ i : Fin 3, mixedWeights δ L i * mixedCenters L i *
        (-((x - mixedCenters L i) / (2 * θ)) * mixedG θ (x - mixedCenters L i)) := by
    unfold mixedN mixedM2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsub]
  exact hsum

lemma deriv_neg_log_mixedK {δ : ℝ} (hδ : 0 < δ) (L : ℝ) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    deriv (fun y : ℝ => -Real.log (mixedK δ L θ y / (8 * Real.pi * θ))) x =
      (x - mixedMean δ L θ x) / (2 * θ) := by
  have hK := mixedK_pos hδ L hθ x
  have hdiv : HasDerivAt (fun y : ℝ => mixedK δ L θ y / (8 * Real.pi * θ))
      ((-(x * mixedK δ L θ x - mixedN δ L θ x) / (2 * θ)) / (8 * Real.pi * θ)) x :=
    (hasDerivAt_mixedK δ L hθ x).div_const _
  have hlog : HasDerivAt (fun y : ℝ => -Real.log (mixedK δ L θ y / (8 * Real.pi * θ)))
      (-((-(x * mixedK δ L θ x - mixedN δ L θ x) / (2 * θ)) / (8 * Real.pi * θ) /
        (mixedK δ L θ x / (8 * Real.pi * θ)))) x :=
    (hdiv.log (div_pos hK (by positivity)).ne').neg
  rw [hlog.deriv]
  unfold mixedMean
  field_simp [hK.ne', hθ.ne', Real.pi_ne_zero]

lemma deriv_mixedMean {δ : ℝ} (hδ : 0 < δ) (L : ℝ) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    deriv (mixedMean δ L θ) x = mixedVar δ L θ x / (2 * θ) := by
  have hK := mixedK_pos hδ L hθ x
  have hq : HasDerivAt (fun y => mixedN δ L θ y / mixedK δ L θ y)
      ((-(x * mixedN δ L θ x - mixedM2 δ L θ x) / (2 * θ) * mixedK δ L θ x -
        mixedN δ L θ x * (-(x * mixedK δ L θ x - mixedN δ L θ x) / (2 * θ))) /
        mixedK δ L θ x ^ 2) x :=
    (hasDerivAt_mixedN δ L hθ x).div (hasDerivAt_mixedK δ L hθ x) hK.ne'
  change deriv (fun y => mixedN δ L θ y / mixedK δ L θ y) x = _
  rw [hq.deriv]
  unfold mixedVar mixedMean
  field_simp [hK.ne', hθ.ne']
  ring

lemma half_inv_theta_sub_second_deriv_log {δ : ℝ} (hδ : 0 < δ) (L : ℝ)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    1 / (2 * θ) -
        deriv (deriv (fun y : ℝ => -Real.log (mixedK δ L θ y / (8 * Real.pi * θ)))) x =
      mixedVar δ L θ x / (4 * θ ^ 2) := by
  have hfun : deriv (fun y : ℝ => -Real.log (mixedK δ L θ y / (8 * Real.pi * θ))) =
      fun y : ℝ => (y - mixedMean δ L θ y) / (2 * θ) :=
    funext (deriv_neg_log_mixedK hδ L hθ)
  rw [hfun]
  have hm_diff : DifferentiableAt ℝ (mixedMean δ L θ) x := by
    have hK := (mixedK_contDiff δ L θ).differentiable (by simp) x
    have hN := (mixedN_contDiff δ L θ).differentiable (by simp) x
    exact hN.div hK (mixedK_pos hδ L hθ x).ne'
  have hd : HasDerivAt (fun y : ℝ => (y - mixedMean δ L θ y) / (2 * θ))
      ((1 - deriv (mixedMean δ L θ) x) / (2 * θ)) x :=
    ((hasDerivAt_id x).sub hm_diff.hasDerivAt).div_const (2 * θ)
  rw [hd.deriv, deriv_mixedMean hδ L hθ x]
  field_simp [hθ.ne']
  ring

lemma mixedVar_nonneg {δ : ℝ} (hδ : 0 < δ) (L : ℝ) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    0 ≤ mixedVar δ L θ x := by
  have hK := mixedK_pos hδ L hθ x
  unfold mixedVar mixedMean
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun i => Real.sqrt (mixedWeights δ L i * mixedG θ (x - mixedCenters L i)) *
      mixedCenters L i)
    (fun i => Real.sqrt (mixedWeights δ L i * mixedG θ (x - mixedCenters L i)))
  have hnonneg : ∀ i : Fin 3,
      0 ≤ mixedWeights δ L i * mixedG θ (x - mixedCenters L i) :=
    fun i => mul_nonneg (mixedWeights_nonneg hδ L i) (mixedG_pos hθ _).le
  have hLHS : (∑ i : Fin 3,
      (Real.sqrt (mixedWeights δ L i * mixedG θ (x - mixedCenters L i)) *
        mixedCenters L i) *
      Real.sqrt (mixedWeights δ L i * mixedG θ (x - mixedCenters L i))) =
      mixedN δ L θ x := by
    unfold mixedN
    refine Finset.sum_congr rfl fun i _ => ?_
    calc (Real.sqrt (mixedWeights δ L i * mixedG θ (x - mixedCenters L i)) *
          mixedCenters L i) *
          Real.sqrt (mixedWeights δ L i * mixedG θ (x - mixedCenters L i))
        = (Real.sqrt (mixedWeights δ L i * mixedG θ (x - mixedCenters L i))) ^ 2 *
            mixedCenters L i := by ring
      _ = (mixedWeights δ L i * mixedG θ (x - mixedCenters L i)) * mixedCenters L i := by
          rw [Real.sq_sqrt (hnonneg i)]
      _ = mixedWeights δ L i * mixedCenters L i * mixedG θ (x - mixedCenters L i) := by ring
  have hR1 : (∑ i : Fin 3,
      (Real.sqrt (mixedWeights δ L i * mixedG θ (x - mixedCenters L i)) *
        mixedCenters L i) ^ 2) = mixedM2 δ L θ x := by
    unfold mixedM2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hnonneg i)]
    ring
  have hR2 : (∑ i : Fin 3,
      (Real.sqrt (mixedWeights δ L i * mixedG θ (x - mixedCenters L i))) ^ 2) =
      mixedK δ L θ x := by
    unfold mixedK
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hnonneg i)
  rw [hLHS, hR1, hR2] at hCS
  have hdiv : (mixedN δ L θ x / mixedK δ L θ x) ^ 2 ≤
      mixedM2 δ L θ x / mixedK δ L θ x := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hK) hK]
    nlinarith
  linarith

lemma mixedVar_le_sq {δ : ℝ} (hδ : 0 < δ) (L : ℝ) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    mixedVar δ L θ x ≤ L ^ 2 := by
  have hK := mixedK_pos hδ L hθ x
  have hM2 : mixedM2 δ L θ x ≤ L ^ 2 * mixedK δ L θ x := by
    unfold mixedM2 mixedK
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hw := mixedWeights_nonneg hδ L i
    have hg := (mixedG_pos hθ (x - mixedCenters L i)).le
    have hci : (mixedCenters L i) ^ 2 ≤ L ^ 2 := by
      fin_cases i <;> simp [mixedCenters, sq_nonneg]
    calc mixedWeights δ L i * mixedCenters L i ^ 2 * mixedG θ (x - mixedCenters L i)
        = (mixedWeights δ L i * mixedG θ (x - mixedCenters L i)) * mixedCenters L i ^ 2 := by ring
      _ ≤ (mixedWeights δ L i * mixedG θ (x - mixedCenters L i)) * L ^ 2 :=
          mul_le_mul_of_nonneg_left hci (mul_nonneg hw hg)
      _ = L ^ 2 * (mixedWeights δ L i * mixedG θ (x - mixedCenters L i)) := by ring
  unfold mixedVar
  have h1 : mixedM2 δ L θ x / mixedK δ L θ x ≤ L ^ 2 := by
    rw [div_le_iff₀ hK]
    exact hM2
  linarith [sq_nonneg (mixedMean δ L θ x)]

lemma mixedDefectNormSqPaper_axial_model (θ : ℝ) (hθ : 0 < θ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : AppCyl) :
    mixedDefectNormSqPaper θ hθ (fun q : AppCyl => ψ q.2) x =
      (1 / (2 * θ) - deriv (deriv ψ) x.2) ^ 2 := by
  classical
  let hS := shrinkingSphereMetric θ hθ
  let g := DifferentialGeometry.Geometry.Metric.cylinderMetric hS
  have hg : shrinkingCylMetric θ hθ = g := shrinkingCylMetric_eq_cylinderMetric θ hθ
  unfold mixedDefectNormSqPaper
  rw [hg]
  set T : DifferentialGeometry.Tensor0SBundle.Tensor0SSpace 2 SpatialNeckCylinderModel x :=
    (1 / (2 * θ)) • DifferentialGeometry.Geometry.Operator.metricTensor0S g x -
      DifferentialGeometry.Geometry.Curvature.metricRicciAt g x -
      hessianTensorAt g (fun q : AppCyl => ψ q.2) x
  have hT_apply : ∀ v w : TangentSpace SpatialNeckCylinderModel x,
      T (DifferentialGeometry.Geometry.Curvature.vec2 v w) =
        (1 / (2 * θ) - deriv (deriv ψ) x.2) * (v.2 * w.2) := by
    intro v w
    change ((1 / (2 * θ)) • DifferentialGeometry.Geometry.Operator.metricTensor0S g x -
        DifferentialGeometry.Geometry.Curvature.metricRicciAt g x -
        hessianTensorAt g (fun q : AppCyl => ψ q.2) x)
        (DifferentialGeometry.Geometry.Curvature.vec2 v w) =
      (1 / (2 * θ) - deriv (deriv ψ) x.2) * (v.2 * w.2)
    have hf : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ (fun q : AppCyl => ψ q.2) :=
      hψ.contMDiff.comp contMDiff_snd
    rw [sub_apply, sub_apply, smul_apply, smul_eq_mul,
      DifferentialGeometry.Geometry.Operator.metricTensor0S_apply,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      hessianTensorAt_apply_eq_hessFun _ _ hf x v w]
    simp only [DifferentialGeometry.Geometry.Curvature.vec2, ite_true, ite_false, one_ne_zero]
    rw [DifferentialGeometry.Geometry.Operator.hessFun_comp_height_cylinderMetric hS hψ x v w]
    dsimp only [g]
    unfold DifferentialGeometry.Geometry.Metric.cylinderMetric
    rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_productMetric]
    rw [show DifferentialGeometry.Geometry.Metric.lineMetric =
      DifferentialGeometry.euclideanMetric (E := ℝ) from rfl]
    have hline : DifferentialGeometry.Geometry.Curvature.ricciTensor
        (DifferentialGeometry.euclideanMetric (E := ℝ)) x.2 v.2 w.2 = 0 :=
      DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x.2 v.2 w.2
    rw [hline, add_zero]
    have hsph : DifferentialGeometry.Geometry.Curvature.ricciTensor hS x.1 v.1 w.1 =
        (1 / (2 * θ)) * hS.inner x.1 v.1 w.1 := by
      refine (DifferentialGeometry.Geometry.Curvature.ricciTensor_scaledRoundSphere
        (2 * θ) (by positivity) x.1 v.1 w.1).trans ?_
      norm_num
      left
      rfl
    rw [hsph, SmoothRiemannianMetric.prod_inner]
    have heuc : (DifferentialGeometry.euclideanMetric (E := ℝ)).inner x.2 v.2 w.2 =
        v.2 * w.2 := by
      change (inner ℝ v.2 w.2 : ℝ) = v.2 * w.2
      exact Real.inner_apply v.2 w.2
    rw [heuc]
    ring
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis (I := 𝓡 2) hS x.1
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) x.1) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    exact finrank_euclideanSpace_fin
  let e : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) x.1)) ≃ Fin 2 := finCongr hdim
  let bS : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x.1) := b.reindex e
  have hbS : ∀ i j, hS.inner x.1 (bS i) (bS j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simp only [bS, Module.Basis.reindex_apply]
    simpa only [e.symm.injective.eq_iff] using hb (e.symm i) (e.symm j)
  let b1 : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
  let full : Module.Basis (Fin 2 ⊕ Fin 1) ℝ (TangentSpace SpatialNeckCylinderModel x) :=
    bS.prod b1
  have hfull_inl : ∀ a : Fin 2, full (Sum.inl a) = (bS a, (0 : ℝ)) := fun a =>
    Prod.ext (Module.Basis.prod_apply_inl_fst bS b1 a)
      (Module.Basis.prod_apply_inl_snd bS b1 a)
  have hfull_inr : ∀ a : Fin 1,
      full (Sum.inr a) = ((0 : TangentSpace (𝓡 2) x.1), (1 : ℝ)) := by
    intro a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    exact Prod.ext (Module.Basis.prod_apply_inr_fst bS b1 0)
      ((Module.Basis.prod_apply_inr_snd bS b1 0).trans (by simp [b1]))
  have hON : ∀ i j : Fin 2 ⊕ Fin 1,
      g.inner x (full i) (full j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · rw [hfull_inl i, hfull_inl j]
      refine (DifferentialGeometry.Geometry.Metric.cylinderMetric_inner hS x _ _).trans ?_
      change hS.inner x.1 (bS i) (bS j) + (0 : ℝ) * 0 = if Sum.inl i = Sum.inl j then 1 else 0
      rw [hbS, mul_zero, add_zero]
      simp
    · rw [hfull_inl i, hfull_inr j]
      refine (DifferentialGeometry.Geometry.Metric.cylinderMetric_inner hS x _ _).trans ?_
      have hz : hS.inner x.1 (bS i) (0 : TangentSpace (𝓡 2) x.1) = 0 := map_zero _
      change hS.inner x.1 (bS i) (0 : TangentSpace (𝓡 2) x.1) + (0 : ℝ) * 1 =
        if Sum.inl i = Sum.inr j then 1 else 0
      rw [hz, zero_mul, add_zero]
      simp
    · rw [hfull_inr i, hfull_inl j]
      refine (DifferentialGeometry.Geometry.Metric.cylinderMetric_inner hS x _ _).trans ?_
      have hz : hS.inner x.1 (0 : TangentSpace (𝓡 2) x.1) (bS j) = 0 := by simp
      change hS.inner x.1 (0 : TangentSpace (𝓡 2) x.1) (bS j) + (1 : ℝ) * 0 =
        if Sum.inr i = Sum.inl j then 1 else 0
      rw [hz, mul_zero, add_zero]
      simp
    · have hi0 : i = 0 := Subsingleton.elim i 0
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hi0; subst hj0
      rw [hfull_inr 0]
      refine (DifferentialGeometry.Geometry.Metric.cylinderMetric_inner hS x _ _).trans ?_
      have hz : hS.inner x.1 (0 : TangentSpace (𝓡 2) x.1) (0 : TangentSpace (𝓡 2) x.1) = 0 :=
        map_zero _
      change hS.inner x.1 (0 : TangentSpace (𝓡 2) x.1) (0 : TangentSpace (𝓡 2) x.1) +
          (1 : ℝ) * 1 =
        if (Sum.inr (0 : Fin 1) : Fin 2 ⊕ Fin 1) = Sum.inr 0 then 1 else 0
      rw [hz, zero_add, mul_one]
      simp
  have hinv :
      DifferentialGeometry.Tensor0SBundle.MetricInverseInBasis (I := SpatialNeckCylinderModel)
        g x full
        (DifferentialGeometry.Tensor0SBundle.identityInvMetric (Idx := Fin 2 ⊕ Fin 1)) := by
    intro i j
    constructor <;> simp [DifferentialGeometry.Tensor0SBundle.identityInvMetric,
      DifferentialGeometry.Tensor0SBundle.diagonalInvMetric, hON]
  rw [DifferentialGeometry.Tensor0SBundle.normSq0S_identity_eq_sum_sq
    (I := SpatialNeckCylinderModel) g x 2 full hinv T]
  have hcomp : ∀ i j : Fin 2 ⊕ Fin 1,
      DifferentialGeometry.Tensor0SBundle.component0S (I := SpatialNeckCylinderModel) full T
          (fun a : Fin 2 => if a = 0 then i else j) =
        (if i = Sum.inr 0 ∧ j = Sum.inr 0 then 1 / (2 * θ) - deriv (deriv ψ) x.2 else 0) := by
    intro i j
    rw [DifferentialGeometry.Tensor0SBundle.component0S_apply]
    have hvec : (fun a : Fin 2 => full (if a = 0 then i else j)) =
        DifferentialGeometry.Geometry.Curvature.vec2 (full i) (full j) := by
      funext a; fin_cases a <;> rfl
    rw [hvec, hT_apply (full i) (full j)]
    rcases i with i | i <;> rcases j with j | j
    · rw [hfull_inl i, hfull_inl j]; simp
    · rw [hfull_inl i, hfull_inr j]; simp
    · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      rw [hfull_inr 0, hfull_inl j]; simp
    · have hi0 : i = 0 := Subsingleton.elim i 0
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hi0; subst hj0
      rw [hfull_inr 0]; simp
  let e2 : (Fin 2 → Fin 2 ⊕ Fin 1) ≃ (Fin 2 ⊕ Fin 1) × (Fin 2 ⊕ Fin 1) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p a => if a = 0 then p.1 else p.2
      left_inv := fun f => by ext a; fin_cases a <;> rfl
      right_inv := fun p => rfl }
  have hsum : (∑ I0 : Fin 2 → Fin 2 ⊕ Fin 1,
      DifferentialGeometry.Tensor0SBundle.component0S
        (I := SpatialNeckCylinderModel) full T I0 ^ 2) =
      ∑ i : Fin 2 ⊕ Fin 1, ∑ j : Fin 2 ⊕ Fin 1,
        DifferentialGeometry.Tensor0SBundle.component0S (I := SpatialNeckCylinderModel) full T
          (fun a : Fin 2 => if a = 0 then i else j) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e2 _ _ fun I0 => ?_
    congr 2
    funext a
    fin_cases a <;> rfl
  rw [hsum]
  simp_rw [hcomp]
  simp [Finset.sum_ite, Finset.filter_eq']

lemma mixedDefectNormSq_axial_model (θ : ℝ) (hθ : 0 < θ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : AppCyl) :
    mixedDefectNormSq θ hθ (fun q : AppCyl => ψ q.2) x =
      θ ^ 2 * (1 / (2 * θ) - deriv (deriv ψ) x.2) ^ 2 := by
  rw [mixedDefectNormSq_eq_theta_sq_paper, mixedDefectNormSqPaper_axial_model θ hθ ψ hψ x]

lemma mixedDissipation_integrand_eq {δ : ℝ} (hδ : 0 < δ) (L : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (q : AppCyl) :
    mixedDefectNormSq θ hθ (fun y : AppCyl => -Real.log (mixedDensity δ L θ y)) q =
      (mixedVar δ L θ q.2) ^ 2 / (16 * θ ^ 2) := by
  let ψ : ℝ → ℝ := fun y => -Real.log (mixedK δ L θ y / (8 * Real.pi * θ))
  have hψ : ContDiff ℝ ∞ ψ := by
    have hdiv : ContDiff ℝ ∞ (fun y => mixedK δ L θ y / (8 * Real.pi * θ)) :=
      (mixedK_contDiff δ L θ).div_const _
    have hlog : ContDiff ℝ ∞ (fun y => Real.log (mixedK δ L θ y / (8 * Real.pi * θ))) :=
      ContDiff.log hdiv (fun y => (div_pos (mixedK_pos hδ L hθ y) (by positivity)).ne')
    exact hlog.neg
  have heq : (fun y : AppCyl => -Real.log (mixedDensity δ L θ y)) = fun y : AppCyl => ψ y.2 := by
    funext y
    dsimp [ψ]
    rw [mixedDensity_eq_mixedK]
  rw [heq, mixedDefectNormSq_axial_model θ hθ ψ hψ q,
    half_inv_theta_sub_second_deriv_log hδ L hθ q.2]
  field_simp [hθ.ne']
  ring

lemma mixedDissipation_slice_le {δ : ℝ} (hδ : 0 < δ) {L : ℝ} (_hL : 0 ≤ L)
    {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : AppCyl,
        mixedDefectNormSq θ hθ (fun y => -Real.log (mixedDensity δ L θ y)) x
        ∂(mixedMeasure δ L θ) ≤
      (1 / (16 * θ ^ 2)) * L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2) := by
  let _ : MeasurableSpace AppCyl :=
    DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
  let _ : BorelSpace AppCyl := ⟨rfl⟩
  unfold mixedMeasure
  rw [dite_eq_left_of_eq_true (eq_true hθ)]
  have hdens_cont : Continuous (mixedDensity δ L θ) := by
    have heq : mixedDensity δ L θ = fun q : AppCyl => mixedK δ L θ q.2 / (8 * Real.pi * θ) :=
      funext (mixedDensity_eq_mixedK δ L θ)
    rw [heq]
    exact ((mixedK_contDiff δ L θ).continuous.comp continuous_snd).div_const _
  have hmeas : Measurable (fun x : AppCyl => ENNReal.ofReal (mixedDensity δ L θ x)) :=
    ENNReal.continuous_ofReal.measurable.comp hdens_cont.measurable
  have hlt : ∀ᵐ x ∂(shrinkingCylVolume θ hθ), ENNReal.ofReal (mixedDensity δ L θ x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hpt_eq : ∀ q : AppCyl,
      (ENNReal.ofReal (mixedDensity δ L θ q)).toReal •
          mixedDefectNormSq θ hθ (fun y => -Real.log (mixedDensity δ L θ y)) q =
        ((mixedVar δ L θ q.2) ^ 2 / (16 * θ ^ 2)) *
          (mixedK δ L θ q.2 / (8 * Real.pi * θ)) := by
    intro q
    rw [ENNReal.toReal_ofReal (mixedDensity_pos δ L hδ hθ q).le,
      mixedDissipation_integrand_eq hδ L hθ q, mixedDensity_eq_mixedK, smul_eq_mul, mul_comm]
  simp_rw [hpt_eq]
  rw [shrinkingCyl_integral_axial θ hθ (fun x : ℝ =>
    (mixedVar δ L θ x ^ 2 / (16 * θ ^ 2)) * (mixedK δ L θ x / (8 * Real.pi * θ)))]
  have hsimpl : ∀ x : ℝ, (8 * Real.pi * θ) *
      ((mixedVar δ L θ x ^ 2 / (16 * θ ^ 2)) * (mixedK δ L θ x / (8 * Real.pi * θ))) =
      (1 / (16 * θ ^ 2)) * (mixedVar δ L θ x ^ 2 * mixedK δ L θ x) := by
    intro x
    field_simp [hθ.ne', Real.pi_ne_zero]
  rw [← integral_const_mul]
  simp_rw [hsimpl]
  rw [integral_const_mul]
  have hV_cont : Continuous (mixedVar δ L θ) := by
    unfold mixedVar mixedMean
    have hKcont := (mixedK_contDiff δ L θ).continuous
    have hNcont := (mixedN_contDiff δ L θ).continuous
    have hM2cont := (mixedM2_contDiff δ L θ).continuous
    have hK_ne : ∀ x : ℝ, mixedK δ L θ x ≠ 0 := fun x => (mixedK_pos hδ L hθ x).ne'
    exact (hM2cont.div hKcont hK_ne).sub ((hNcont.div hKcont hK_ne).pow 2)
  have hint_lhs : Integrable (fun x : ℝ => mixedVar δ L θ x ^ 2 * mixedK δ L θ x) volume := by
    refine Integrable.mono' ((mixedK_integrable δ L hθ).const_mul (L ^ 4))
      ((hV_cont.pow 2).mul (mixedK_contDiff δ L θ).continuous).aestronglyMeasurable ?_
    filter_upwards with x
    have hV0 := mixedVar_nonneg hδ L hθ x
    have hVL := mixedVar_le_sq hδ L hθ x
    have hK0 := (mixedK_pos hδ L hθ x).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hK0)]
    have hV2 : mixedVar δ L θ x ^ 2 ≤ L ^ 4 := by
      have := pow_le_pow_left₀ hV0 hVL 2
      linarith
    exact mul_le_mul_of_nonneg_right hV2 hK0
  have hint_rhs : Integrable (fun x : ℝ => L ^ 2 * mixedM2 δ L θ x) volume :=
    (mixedM2_integrable δ L hθ).const_mul (L ^ 2)
  have hmono : ∫ x : ℝ, mixedVar δ L θ x ^ 2 * mixedK δ L θ x ≤
      ∫ x : ℝ, L ^ 2 * mixedM2 δ L θ x := by
    refine integral_mono hint_lhs hint_rhs fun x => ?_
    have hV0 := mixedVar_nonneg hδ L hθ x
    have hVL := mixedVar_le_sq hδ L hθ x
    have hK0 := (mixedK_pos hδ L hθ x).le
    have hVK : mixedVar δ L θ x * mixedK δ L θ x ≤ mixedM2 δ L θ x := by
      unfold mixedVar
      rw [sub_mul, div_mul_cancel₀ _ (mixedK_pos hδ L hθ x).ne']
      linarith [mul_nonneg (sq_nonneg (mixedMean δ L θ x)) hK0]
    calc mixedVar δ L θ x ^ 2 * mixedK δ L θ x
        = mixedVar δ L θ x * (mixedVar δ L θ x * mixedK δ L θ x) := by ring
      _ ≤ L ^ 2 * (mixedVar δ L θ x * mixedK δ L θ x) :=
          mul_le_mul_of_nonneg_right hVL (mul_nonneg hV0 hK0)
      _ ≤ L ^ 2 * mixedM2 δ L θ x := mul_le_mul_of_nonneg_left hVK (sq_nonneg L)
  rw [integral_const_mul, integral_mixedM2 δ L hθ] at hmono
  have h16 : 0 ≤ 1 / (16 * θ ^ 2) := by positivity
  calc (1 / (16 * θ ^ 2)) * ∫ x : ℝ, mixedVar δ L θ x ^ 2 * mixedK δ L θ x
      ≤ (1 / (16 * θ ^ 2)) * (L ^ 2 * (L ^ 2 * Real.exp (-(1 / 4 + δ) * L ^ 2))) :=
        mul_le_mul_of_nonneg_left hmono h16
    _ = (1 / (16 * θ ^ 2)) * L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2) := by ring

private noncomputable def mixedDissIntegrand (δ L θ x : ℝ) : ℝ :=
  (mixedVar δ L θ x ^ 2 / (8 * θ)) * mixedK δ L θ x

private lemma mixedDissIntegrand_continuousOn {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => mixedDissIntegrand δ L p.1 p.2)
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.univ) := by
  have hG_joint : ContinuousOn (fun p : ℝ × ℝ => mixedG p.1 p.2)
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.univ) := by
    unfold mixedG
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.rpow
        ((continuous_const.mul continuous_fst :
          Continuous fun p : ℝ × ℝ => (4 * Real.pi) * p.1).continuousOn)
        continuousOn_const fun p hp => ?_
      left
      exact (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith [hp.1.1])).ne'
    · refine Real.continuous_exp.comp_continuousOn
          ((continuous_snd.pow 2).neg.continuousOn.div
            (continuous_const.mul continuous_fst).continuousOn fun p hp => ?_)
      exact (mul_pos (by norm_num) (by linarith [hp.1.1])).ne'
  have hK_joint : ContinuousOn (fun p : ℝ × ℝ => mixedK δ L p.1 p.2)
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.univ) := by
    unfold mixedK
    rw [show (fun p : ℝ × ℝ => ∑ i : Fin 3, mixedWeights δ L i *
        mixedG p.1 (p.2 - mixedCenters L i)) =
      fun p : ℝ × ℝ =>
        mixedWeights δ L 0 * mixedG p.1 (p.2 - mixedCenters L 0) +
        mixedWeights δ L 1 * mixedG p.1 (p.2 - mixedCenters L 1) +
        mixedWeights δ L 2 * mixedG p.1 (p.2 - mixedCenters L 2) from
      funext fun _ => Fin.sum_univ_three _]
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact continuousOn_const.mul (hG_joint.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    · exact continuousOn_const.mul (hG_joint.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    · exact continuousOn_const.mul (hG_joint.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  have hN_joint : ContinuousOn (fun p : ℝ × ℝ => mixedN δ L p.1 p.2)
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.univ) := by
    unfold mixedN
    rw [show (fun p : ℝ × ℝ => ∑ i : Fin 3, (mixedWeights δ L i * mixedCenters L i) *
        mixedG p.1 (p.2 - mixedCenters L i)) =
      fun p : ℝ × ℝ =>
        (mixedWeights δ L 0 * mixedCenters L 0) * mixedG p.1 (p.2 - mixedCenters L 0) +
        (mixedWeights δ L 1 * mixedCenters L 1) * mixedG p.1 (p.2 - mixedCenters L 1) +
        (mixedWeights δ L 2 * mixedCenters L 2) * mixedG p.1 (p.2 - mixedCenters L 2) from
      funext fun _ => Fin.sum_univ_three _]
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact continuousOn_const.mul (hG_joint.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    · exact continuousOn_const.mul (hG_joint.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    · exact continuousOn_const.mul (hG_joint.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  have hM2_joint : ContinuousOn (fun p : ℝ × ℝ => mixedM2 δ L p.1 p.2)
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.univ) := by
    unfold mixedM2
    rw [show (fun p : ℝ × ℝ => ∑ i : Fin 3, (mixedWeights δ L i * mixedCenters L i ^ 2) *
        mixedG p.1 (p.2 - mixedCenters L i)) =
      fun p : ℝ × ℝ =>
        (mixedWeights δ L 0 * mixedCenters L 0 ^ 2) *
          mixedG p.1 (p.2 - mixedCenters L 0) +
        (mixedWeights δ L 1 * mixedCenters L 1 ^ 2) *
          mixedG p.1 (p.2 - mixedCenters L 1) +
        (mixedWeights δ L 2 * mixedCenters L 2 ^ 2) *
          mixedG p.1 (p.2 - mixedCenters L 2) from
      funext fun _ => Fin.sum_univ_three _]
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact continuousOn_const.mul (hG_joint.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    · exact continuousOn_const.mul (hG_joint.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    · exact continuousOn_const.mul (hG_joint.comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  have hK_ne : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 2 ×ˢ (Set.univ : Set ℝ),
      mixedK δ L p.1 p.2 ≠ 0 :=
    fun p hp => (mixedK_pos hδ L (by linarith [hp.1.1]) p.2).ne'
  have hV_joint : ContinuousOn (fun p : ℝ × ℝ => mixedVar δ L p.1 p.2)
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.univ) :=
    (hM2_joint.div hK_joint hK_ne).sub ((hN_joint.div hK_joint hK_ne).pow 2)
  exact ((hV_joint.pow 2).div (continuousOn_const.mul continuous_fst.continuousOn) fun p hp =>
    (mul_pos (by norm_num) (by linarith [hp.1.1])).ne').mul hK_joint

lemma mixedDissipation_le {δ : ℝ} (hδ : 0 < δ) {L : ℝ} (hL : 0 ≤ L) :
    mixedDissipation δ L ≤ 1 * L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2) := by
  let _ : MeasurableSpace AppCyl :=
    DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
  let _ : BorelSpace AppCyl := ⟨rfl⟩
  let g : ℝ → ℝ := fun θ => 2 * θ *
    ∫ x : AppCyl, (if hθ : 0 < θ then
        mixedDefectNormSq θ hθ (fun y => -Real.log (mixedDensity δ L θ y)) x else 0)
      ∂(mixedMeasure δ L θ)
  change ∫ θ in (1 / 2 : ℝ)..2, g θ ≤ _
  have hcont_g : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 2) := by
    have hg_eq : Set.EqOn g (fun θ => ∫ x : ℝ, mixedDissIntegrand δ L θ x)
        (Set.Icc (1 / 2 : ℝ) 2) := by
      intro θ hθmem
      have hθ : 0 < θ := by linarith [hθmem.1]
      dsimp [g, mixedDissIntegrand]
      have heq_in : ∀ x : AppCyl, (if hθ' : 0 < θ then
          mixedDefectNormSq θ hθ' (fun y => -Real.log (mixedDensity δ L θ y)) x else 0) =
          mixedDefectNormSq θ hθ (fun y => -Real.log (mixedDensity δ L θ y)) x :=
        fun x => dite_eq_left_of_eq_true (eq_true hθ)
      simp_rw [heq_in]
      unfold mixedMeasure
      rw [dite_eq_left_of_eq_true (eq_true hθ)]
      have hdens_cont : Continuous (mixedDensity δ L θ) := by
        have hfun : mixedDensity δ L θ = fun q : AppCyl => mixedK δ L θ q.2 / (8 * Real.pi * θ) :=
          funext (mixedDensity_eq_mixedK δ L θ)
        rw [hfun]
        exact ((mixedK_contDiff δ L θ).continuous.comp continuous_snd).div_const _
      have hmeas : Measurable (fun x : AppCyl => ENNReal.ofReal (mixedDensity δ L θ x)) :=
        ENNReal.continuous_ofReal.measurable.comp hdens_cont.measurable
      have hlt : ∀ᵐ x ∂(shrinkingCylVolume θ hθ), ENNReal.ofReal (mixedDensity δ L θ x) < ⊤ :=
        Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
      have hpt : ∀ q : AppCyl,
          (ENNReal.ofReal (mixedDensity δ L θ q)).toReal •
              mixedDefectNormSq θ hθ (fun y => -Real.log (mixedDensity δ L θ y)) q =
            ((mixedVar δ L θ q.2) ^ 2 / (16 * θ ^ 2)) *
              (mixedK δ L θ q.2 / (8 * Real.pi * θ)) := by
        intro q
        rw [ENNReal.toReal_ofReal (mixedDensity_pos δ L hδ hθ q).le,
          mixedDissipation_integrand_eq hδ L hθ q, mixedDensity_eq_mixedK, smul_eq_mul, mul_comm]
      simp_rw [hpt]
      rw [shrinkingCyl_integral_axial θ hθ
        (fun y : ℝ => (mixedVar δ L θ y ^ 2 / (16 * θ ^ 2)) *
          (mixedK δ L θ y / (8 * Real.pi * θ))),
        ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      field_simp [hθ.ne', Real.pi_ne_zero]
      ring
    have hF_cont := mixedDissIntegrand_continuousOn hδ L
    let bound : ℝ → ℝ := fun x =>
      (L ^ 4 / 4) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        ∑ i : Fin 3, Real.exp (-((x - mixedCenters L i) ^ 2) / 8)
    have hbound_int : Integrable bound volume := by
      refine (integrable_finsetSum Finset.univ fun i _ => ?_).const_mul _
      have hbase : Integrable (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq (b := 1 / 8) (by norm_num)
      have hmap : Measure.map (fun x : ℝ => x - mixedCenters L i) (volume : Measure ℝ) =
          volume := by
        simpa only [sub_eq_add_neg] using
          (MeasureTheory.map_add_right_eq_self (μ := (volume : Measure ℝ)) (-mixedCenters L i))
      have h1 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 8)) volume := by
        convert hbase using 1; ext x; ring_nf
      have h1_aesm : AEStronglyMeasurable (fun x : ℝ => Real.exp (-(x ^ 2) / 8)) volume :=
        h1.aestronglyMeasurable
      rw [← hmap] at h1
      exact (integrable_map_measure (by rw [hmap]; exact h1_aesm)
        (continuous_sub_right (mixedCenters L i)).measurable.aemeasurable).mp h1
    have hcont_int : ContinuousOn (fun θ => ∫ x : ℝ, mixedDissIntegrand δ L θ x)
        (Set.Icc (1 / 2 : ℝ) 2) := by
      refine continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · intro θ hθmem
        rw [show mixedDissIntegrand δ L θ =
            (fun p : ℝ × ℝ => mixedDissIntegrand δ L p.1 p.2) ∘ (fun x : ℝ => (θ, x)) from rfl]
        exact (continuousOn_univ.mp (hF_cont.comp
          (continuousOn_const.prodMk continuousOn_id) fun x _ =>
            ⟨hθmem, Set.mem_univ x⟩)).aestronglyMeasurable
      · intro θ hθmem
        refine Eventually.of_forall fun x => ?_
        have hθ : 0 < θ := by linarith [hθmem.1]
        have hθ1 : 1 / 2 ≤ θ := hθmem.1
        have hθ2 : θ ≤ 2 := hθmem.2
        have hV0 := mixedVar_nonneg hδ L hθ x
        have hVL := mixedVar_le_sq hδ L hθ x
        have hK0 := (mixedK_pos hδ L hθ x).le
        dsimp only [mixedDissIntegrand]
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) hK0)]
        have hV2 : mixedVar δ L θ x ^ 2 / (8 * θ) ≤ L ^ 4 / 4 := by
          have h1 : mixedVar δ L θ x ^ 2 ≤ L ^ 4 := by
            have := pow_le_pow_left₀ hV0 hVL 2
            linarith
          have h48 : (4 : ℝ) ≤ 8 * θ := by linarith
          calc mixedVar δ L θ x ^ 2 / (8 * θ)
              ≤ L ^ 4 / (8 * θ) := div_le_div_of_nonneg_right h1 (by positivity)
            _ ≤ L ^ 4 / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h48
        have hK_le : mixedK δ L θ x ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            ∑ i : Fin 3, Real.exp (-((x - mixedCenters L i) ^ 2) / 8) := by
          unfold mixedK mixedG
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hw1 : mixedWeights δ L i ≤ 1 := by
            have h0 := mixedWeights_nonneg hδ L
            have hs := mixedWeights_sum δ L
            rw [Fin.sum_univ_three] at hs
            fin_cases i <;> simp <;> linarith [h0 0, h0 1, h0 2]
          have hc_le : (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) ≤
              (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
            rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            rw [inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_pos_of_pos (by positivity) _)]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
          have hexp_le : Real.exp (-((x - mixedCenters L i) ^ 2) / (4 * θ)) ≤
              Real.exp (-((x - mixedCenters L i) ^ 2) / 8) := by
            apply Real.exp_le_exp.mpr
            have h8 : 4 * θ ≤ 8 := by linarith
            have hsq : 0 ≤ (x - mixedCenters L i) ^ 2 := sq_nonneg _
            have hpos4 : 0 < 4 * θ := by positivity
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left hsq hpos4 h8
          have hG_le : (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
                Real.exp (-((x - mixedCenters L i) ^ 2) / (4 * θ)) ≤
              (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
                Real.exp (-((x - mixedCenters L i) ^ 2) / 8) :=
            mul_le_mul hc_le hexp_le (Real.exp_pos _).le
              (Real.rpow_nonneg (by positivity) _)
          calc mixedWeights δ L i * ((4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) *
                Real.exp (-((x - mixedCenters L i) ^ 2) / (4 * θ)))
              ≤ 1 * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
                  Real.exp (-((x - mixedCenters L i) ^ 2) / 8)) :=
                mul_le_mul hw1 hG_le (by positivity) (by norm_num)
            _ = _ := one_mul _
        calc (mixedVar δ L θ x ^ 2 / (8 * θ)) * mixedK δ L θ x
            ≤ (L ^ 4 / 4) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
                ∑ i : Fin 3, Real.exp (-((x - mixedCenters L i) ^ 2) / 8)) :=
              mul_le_mul hV2 hK_le hK0 (by positivity)
          _ = bound x := by dsimp [bound]; ring
      · refine Eventually.of_forall fun x => ?_
        rw [show (fun θ : ℝ => mixedDissIntegrand δ L θ x) =
            (fun p : ℝ × ℝ => mixedDissIntegrand δ L p.1 p.2) ∘ (fun θ : ℝ => (θ, x)) from rfl]
        exact hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun θ hθmem =>
          ⟨hθmem, Set.mem_univ x⟩
    exact hcont_int.congr hg_eq
  have hint_g : IntervalIntegrable g volume (1 / 2 : ℝ) 2 :=
    hcont_g.intervalIntegrable_of_Icc (by norm_num)
  let M : ℝ := (1 / 4 : ℝ) * L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2)
  have hmono := intervalIntegral.integral_mono_on (a := (1 / 2 : ℝ)) (b := 2) (by norm_num)
    hint_g (intervalIntegrable_const (c := M)) fun θ hθmem => ?_
  · rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    refine hmono.trans ?_
    dsimp [M]
    have hnn : 0 ≤ L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2) :=
      mul_nonneg (pow_nonneg hL 4) (Real.exp_pos _).le
    nlinarith
  · have hθ : 0 < θ := by linarith [hθmem.1]
    have hsl := mixedDissipation_slice_le hδ hL hθ
    have hpt : g θ ≤ 2 * θ * ((1 / (16 * θ ^ 2)) * L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2)) := by
      dsimp [g]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have heq : (fun x : AppCyl => if hθ' : 0 < θ then
          mixedDefectNormSq θ hθ' (fun y => -Real.log (mixedDensity δ L θ y)) x else 0) =
          fun x : AppCyl =>
            mixedDefectNormSq θ hθ (fun y => -Real.log (mixedDensity δ L θ y)) x := by
        funext x; exact dite_eq_left_of_eq_true (eq_true hθ)
      rw [heq]
      exact hsl
    refine hpt.trans ?_
    have hcoef : 2 * θ * (1 / (16 * θ ^ 2)) ≤ 1 / 4 := by
      rw [show 2 * θ * (1 / (16 * θ ^ 2)) = 1 / (8 * θ) by field_simp [hθ.ne']; ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hθmem.1]
    have hnn : 0 ≤ L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2) :=
      mul_nonneg (pow_nonneg hL 4) (Real.exp_pos _).le
    calc 2 * θ * ((1 / (16 * θ ^ 2)) * L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2))
        = (2 * θ * (1 / (16 * θ ^ 2))) * (L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2)) := by ring
      _ ≤ (1 / 4 : ℝ) * (L ^ 4 * Real.exp (-(1 / 4 + δ) * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hcoef hnn
      _ = M := by dsimp [M]; ring

/-! ### Bayes endpoint bounds and spherical averaging for `prop:mixed-kernel` -/

lemma mixedMean_zero (δ L : ℝ) : mixedMean δ L 1 0 = 0 := by
  unfold mixedMean mixedN
  rw [Fin.sum_univ_three]
  simp only [mixedWeights, mixedCenters, mixedG, zero_sub, neg_sq]
  ring

lemma mixedMean_at_L {δ : ℝ} (hδ : 0 < δ) {L : ℝ} (hL : 1 ≤ L) :
    (1 / 8 : ℝ) * L * Real.exp (-(δ * L ^ 2)) ≤ mixedMean δ L 1 L := by
  have hK := mixedK_pos hδ L (by norm_num : (0 : ℝ) < 1) L
  have hc_pos : 0 < (4 * Real.pi * 1) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  let p : ℝ := Real.exp (-(1 / 4 + δ) * L ^ 2)
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_le_exp : p ≤ Real.exp (-(L ^ 2) / 4) := by
    dsimp [p]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg L]
  have hexp_1 : Real.exp (-(L ^ 2)) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2.le
    have hsq : 1 ≤ L ^ 2 := by nlinarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans h1
  have hN_eq : mixedN δ L 1 L = (4 * Real.pi * 1) ^ (-(1 : ℝ) / 2) *
      ((p / 2) * L * (1 - Real.exp (-(L ^ 2)))) := by
    unfold mixedN mixedG
    rw [Fin.sum_univ_three]
    simp only [mixedWeights, mixedCenters, sub_zero, sub_self, neg_zero, zero_pow two_ne_zero,
      zero_div, Real.exp_zero, mul_one]
    have h2L : L - -L = 2 * L := by ring
    rw [h2L]
    have hsq4 : -((2 * L) ^ 2) / 4 = -(L ^ 2) := by ring
    rw [hsq4]
    dsimp [p]
    ring
  have hK_eq : mixedK δ L 1 L = (4 * Real.pi * 1) ^ (-(1 : ℝ) / 2) *
      ((1 - p) * Real.exp (-(L ^ 2) / 4) + (p / 2) * (1 + Real.exp (-(L ^ 2)))) := by
    unfold mixedK mixedG
    rw [Fin.sum_univ_three]
    simp only [mixedWeights, mixedCenters, sub_zero, sub_self, neg_zero, zero_pow two_ne_zero,
      zero_div, Real.exp_zero, mul_one]
    have h2L : L - -L = 2 * L := by ring
    rw [h2L]
    have hsq4 : -((2 * L) ^ 2) / 4 = -(L ^ 2) := by ring
    rw [hsq4]
    dsimp [p]
    ring
  have hnum_ge : (1 / 4 : ℝ) * p * L ≤ (p / 2) * L * (1 - Real.exp (-(L ^ 2))) := by
    have h12 : 1 / 2 ≤ 1 - Real.exp (-(L ^ 2)) := by linarith
    have hpL : 0 ≤ (p / 2) * L := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hden_le : (1 - p) * Real.exp (-(L ^ 2) / 4) + (p / 2) * (1 + Real.exp (-(L ^ 2))) ≤
      2 * Real.exp (-(L ^ 2) / 4) := by
    have h1 : (1 - p) * Real.exp (-(L ^ 2) / 4) ≤ Real.exp (-(L ^ 2) / 4) := by
      have hp1 : 1 - p ≤ 1 := by linarith
      exact mul_le_of_le_one_left (Real.exp_pos _).le hp1
    have h2 : (p / 2) * (1 + Real.exp (-(L ^ 2))) ≤ p := by
      have hexp1 : 1 + Real.exp (-(L ^ 2)) ≤ 2 := by linarith
      nlinarith
    linarith
  have hden_pos : 0 < (1 - p) * Real.exp (-(L ^ 2) / 4) +
      (p / 2) * (1 + Real.exp (-(L ^ 2))) := by
    have hK' : 0 < (4 * Real.pi * 1) ^ (-(1 : ℝ) / 2) *
        ((1 - p) * Real.exp (-(L ^ 2) / 4) + (p / 2) * (1 + Real.exp (-(L ^ 2)))) := by
      rw [← hK_eq]; exact hK
    exact (mul_pos_iff_of_pos_left hc_pos).mp hK'
  have hratio : (1 / 8 : ℝ) * L * (p / Real.exp (-(L ^ 2) / 4)) ≤
      ((p / 2) * L * (1 - Real.exp (-(L ^ 2)))) /
        ((1 - p) * Real.exp (-(L ^ 2) / 4) + (p / 2) * (1 + Real.exp (-(L ^ 2)))) := by
    calc (1 / 8 : ℝ) * L * (p / Real.exp (-(L ^ 2) / 4))
        = ((1 / 4 : ℝ) * p * L) / (2 * Real.exp (-(L ^ 2) / 4)) := by ring
      _ ≤ ((p / 2) * L * (1 - Real.exp (-(L ^ 2)))) / (2 * Real.exp (-(L ^ 2) / 4)) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ ((p / 2) * L * (1 - Real.exp (-(L ^ 2)))) /
            ((1 - p) * Real.exp (-(L ^ 2) / 4) + (p / 2) * (1 + Real.exp (-(L ^ 2)))) :=
          div_le_div_of_nonneg_left
            (by have hp0 : 0 ≤ p := (Real.exp_pos _).le
                have hexp12 : 1 / 2 ≤ 1 - Real.exp (-(L ^ 2)) := by linarith
                nlinarith)
            hden_pos hden_le
  have hexp_ratio : p / Real.exp (-(L ^ 2) / 4) = Real.exp (-(δ * L ^ 2)) := by
    dsimp [p]
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp_ratio] at hratio
  unfold mixedMean
  rw [hN_eq, hK_eq, mul_div_mul_left _ _ hc_pos.ne']
  exact hratio

lemma exists_unit_orth_fin3 (p₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ ⟪p₀, w⟫ = 0 := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  by_cases h0 : p₀ 0 = 0
  · refine ⟨e0, ?_, ?_⟩
    · simp [e0]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [e0, h0]
  · by_cases h1 : p₀ 1 = 0
    · refine ⟨e1, ?_, ?_⟩
      · simp [e1]
      · rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [e1, h1]
    · let q : EuclideanSpace ℝ (Fin 3) := p₀ 1 • e0 - p₀ 0 • e1
      have hq0 : q ≠ 0 := by
        intro hq
        have hq_apply : q 0 = 0 := by rw [hq]; simp
        simp only [q, e0, e1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply] at hq_apply
        norm_num at hq_apply
        exact h1 hq_apply
      refine ⟨‖q‖⁻¹ • q, norm_inv_smul_eq_one hq0, ?_⟩
      rw [real_inner_smul_right]
      have hqq : ⟪p₀, q⟫ = 0 := by
        dsimp [q]
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [e0, e1]
        ring
      rw [hqq, mul_zero]
  where
    norm_inv_smul_eq_one {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0) :
        ‖(‖q‖⁻¹ • q)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

lemma greatCircle_connect (p₀ p : SpatialNeckSphere) :
    ∃ (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1)
      (hp₀w : ⟪(p₀ : EuclideanSpace ℝ (Fin 3)), w⟫ = 0)
      (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) Real.pi ∧
        DifferentialGeometry.Geometry.greatCircle p₀ w hw hp₀w θ = p := by
  let E := EuclideanSpace ℝ (Fin 3)
  by_cases hp1 : p = p₀
  · obtain ⟨w, hw, hpw⟩ := exists_unit_orth_fin3 (p₀ : E)
    exact ⟨w, hw, hpw, 0, ⟨le_rfl, Real.pi_pos.le⟩, by simp [hp1]⟩
  · by_cases hp2 : p = -p₀
    · obtain ⟨w, hw, hpw⟩ := exists_unit_orth_fin3 (p₀ : E)
      refine ⟨w, hw, hpw, Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, ?_⟩
      apply Subtype.ext
      simp [DifferentialGeometry.Geometry.greatCircle_val, hp2]
    · let c : ℝ := ⟪(p₀ : E), (p : E)⟫
      let q : E := (p : E) - c • (p₀ : E)
      have hp0_norm : ‖(p₀ : E)‖ = 1 := norm_eq_of_mem_sphere p₀
      have hp_norm : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
      have hq_orth : ⟪(p₀ : E), q⟫ = 0 := by
        dsimp [q, c]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp0_norm, one_pow,
          mul_one, sub_self]
      have hq_sq : ‖q‖ ^ 2 = 1 - c ^ 2 := by
        dsimp [q, c]
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hp_norm, hp0_norm, real_inner_comm (p : E) (p₀ : E)]
        ring
      have hq_ne : q ≠ 0 := by
        intro hq
        have hpeq : (p : E) = c • (p₀ : E) := sub_eq_zero.mp hq
        have hc1 : |c| = 1 := by
          have := congrArg norm hpeq
          rw [hp_norm, norm_smul, Real.norm_eq_abs, hp0_norm, mul_one] at this
          exact this.symm
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc1 with hc | hc
        · apply hp1
          apply Subtype.ext
          rw [hpeq, hc, one_smul]
        · apply hp2
          apply Subtype.ext
          rw [hpeq, hc, neg_one_smul]
          rfl
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
      let w : E := ‖q‖⁻¹ • q
      have hw : ‖w‖ = 1 := by
        dsimp [w]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hq_pos.ne']
      have hp₀w : ⟪(p₀ : E), w⟫ = 0 := by
        dsimp [w]
        rw [real_inner_smul_right, hq_orth, mul_zero]
      let θ : ℝ := Real.arccos c
      have hc_le : -1 ≤ c ∧ c ≤ 1 := by
        have h := abs_real_inner_le_norm (p₀ : E) (p : E)
        rw [hp0_norm, hp_norm, mul_one] at h
        exact abs_le.mp h
      refine ⟨w, hw, hp₀w, θ, ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩, ?_⟩
      apply Subtype.ext
      rw [DifferentialGeometry.Geometry.greatCircle_val]
      have hcos : Real.cos θ = c := Real.cos_arccos hc_le.1 hc_le.2
      have hsin : Real.sin θ = ‖q‖ := by
        rw [Real.sin_arccos, ← hq_sq, Real.sqrt_sq hq_pos.le]
      rw [hcos, hsin]
      dsimp [w, q]
      rw [smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
      abel

/-- The axial partial derivative `⟨∇u, ∂_x⟩` on `AppCyl`. -/
noncomputable def appCylAxialDeriv (u : AppCyl → ℝ) (q : AppCyl) : ℝ :=
  appCylMetric.inner q
    (DifferentialGeometry.Geometry.Operator.gradFun
      (I := SpatialNeckCylinderModel) appCylMetric u q)
    (DifferentialGeometry.Geometry.Metric.cylinderAxis q)

private lemma appCylMetric_inner_eq (q : AppCyl)
    (v w : TangentSpace SpatialNeckCylinderModel q) :
    appCylMetric.inner q v w =
      (DifferentialGeometry.scaleMetric 2 two_pos_real
        (DifferentialGeometry.Geometry.roundMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).inner q.1 v.1 w.1 +
        v.2 * w.2 := by
  rw [appCylMetric_eq_cylinderMetric]
  exact DifferentialGeometry.Geometry.Metric.cylinderMetric_inner _ q v w

lemma appCylAxialDeriv_eq_deriv {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u) (p : SpatialNeckSphere) (x : ℝ) :
    appCylAxialDeriv u (p, x) = deriv (fun y : ℝ => u (p, y)) x := by
  unfold appCylAxialDeriv
  rw [appCylMetric_eq_cylinderMetric, DifferentialGeometry.Geometry.Operator.inner_gradFun]
  have hu_at : MDifferentiableAt SpatialNeckCylinderModel 𝓘(ℝ, ℝ) u (p, x) :=
    hu.mdifferentiableAt (by simp)
  let M : ℝ →L[ℝ] TangentSpace SpatialNeckCylinderModel (p, x) :=
    ContinuousLinearMap.prod (0 : ℝ →L[ℝ] TangentSpace (𝓡 2) p)
      (ContinuousLinearMap.id ℝ ℝ)
  have hmk : HasMFDerivAt 𝓘(ℝ, ℝ) SpatialNeckCylinderModel (fun y : ℝ => (p, y)) x M :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) p x).prodMk
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) x)
  let L : TangentSpace SpatialNeckCylinderModel (p, x) →L[ℝ] ℝ :=
    mfderiv SpatialNeckCylinderModel 𝓘(ℝ, ℝ) u (p, x)
  have hcomp : HasFDerivAt (fun y : ℝ => u (p, y)) (L.comp M) x :=
    (hu_at.hasMFDerivAt.comp x hmk).hasFDerivAt
  have hderiv : HasDerivAt (fun y : ℝ => u (p, y)) (L (M (1 : ℝ))) x :=
    hcomp.hasDerivAt
  exact hderiv.deriv.symm

lemma appCylAxialDeriv_contMDiff {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ (appCylAxialDeriv u) := by
  unfold appCylAxialDeriv
  let G : ContMDiffSection SpatialNeckCylinderModel (EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (TangentSpace SpatialNeckCylinderModel : AppCyl → Type _) :=
    DifferentialGeometry.Geometry.Operator.gradG appCylMetric ⟨u, hu⟩
  let A : ContMDiffSection SpatialNeckCylinderModel (EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (TangentSpace SpatialNeckCylinderModel : AppCyl → Type _) :=
    ⟨DifferentialGeometry.Geometry.Metric.cylinderAxis,
      DifferentialGeometry.Geometry.Metric.contMDiff_cylinderAxis⟩
  exact DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
    appCylMetric G A

lemma appCylAxialDeriv_sq_le_normGradSq {u : AppCyl → ℝ} (q : AppCyl) :
    (appCylAxialDeriv u q) ^ 2 ≤
      appCylMetric.inner q
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u q)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u q) := by
  let G := DifferentialGeometry.Geometry.Operator.gradFun
    (I := SpatialNeckCylinderModel) appCylMetric u q
  let hS := DifferentialGeometry.scaleMetric 2 two_pos_real
    (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hS_nn : 0 ≤ hS.inner q.1 G.1 G.1 := by
    have hz : ∀ v : TangentSpace (𝓡 2) q.1, v = 0 → hS.inner q.1 v v = 0 := by
      rintro v rfl; simp
    by_cases h0 : (G.1 : TangentSpace (𝓡 2) q.1) = 0
    · exact (hz G.1 h0).ge
    · exact (hS.pos q.1 G.1 h0).le
  have h1 : appCylAxialDeriv u q = G.2 := by
    unfold appCylAxialDeriv
    rw [appCylMetric_inner_eq q G (DifferentialGeometry.Geometry.Metric.cylinderAxis q)]
    have hz : hS.inner q.1 G.1 (0 : TangentSpace (𝓡 2) q.1) = 0 := map_zero _
    have hax1 :
        (DifferentialGeometry.Geometry.Metric.cylinderAxis
          (I := 𝓡 2) (M := SpatialNeckSphere) q).1 =
          (0 : TangentSpace (𝓡 2) q.1) := rfl
    have hax2 :
        (DifferentialGeometry.Geometry.Metric.cylinderAxis
          (I := 𝓡 2) (M := SpatialNeckSphere) q).2 =
          1 := rfl
    rw [hax1, hax2, hz, zero_add, mul_one]
  rw [h1, appCylMetric_inner_eq q G G]
  nlinarith

lemma appCylAxialDeriv_sq_eq_at_sphere_max {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u)
    {x : ℝ} {p₀ : SpatialNeckSphere}
    (hmax : IsMaxOn (fun p : SpatialNeckSphere => u (p, x)) Set.univ p₀) :
    (appCylAxialDeriv u (p₀, x)) ^ 2 =
      appCylMetric.inner (p₀, x)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p₀, x))
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p₀, x)) := by
  let G := DifferentialGeometry.Geometry.Operator.gradFun
    (I := SpatialNeckCylinderModel) appCylMetric u (p₀, x)
  let hS := DifferentialGeometry.scaleMetric 2 two_pos_real
    (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hmk := (hasMFDerivAt_id (I := 𝓡 2) p₀).prodMk
    (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) x p₀)
  have hu_at : MDifferentiableAt SpatialNeckCylinderModel 𝓘(ℝ, ℝ) u (p₀, x) :=
    hu.mdifferentiableAt (by simp)
  have hcomp := hu_at.hasMFDerivAt.comp p₀ hmk
  have hmfd_sph : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : SpatialNeckSphere => u (p, x)) p₀ = 0 := by
    have hg_diff := hcomp.mdifferentiableAt
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (u ∘ fun y : SpatialNeckSphere => (id y, x)) p₀ = 0
    rw [hg_diff.mfderiv]
    rw [fderivWithin_of_mem_nhds
      (range_mem_nhds_isInteriorPoint
        (BoundarylessManifold.isInteriorPoint (I := 𝓡 2) (x := p₀)))]
    have hloc : IsLocalMax (fun p : SpatialNeckSphere => u (p, x))
        ((extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀ p₀)) := by
      simpa only [mfld_simps] using hmax.isLocalMax Filter.univ_mem
    have hloc_c : IsLocalMax (writtenInExtChartAt (𝓡 2) 𝓘(ℝ, ℝ) p₀
        (u ∘ fun y : SpatialNeckSphere => (id y, x))) (extChartAt (𝓡 2) p₀ p₀) := by
      have heq : writtenInExtChartAt (𝓡 2) 𝓘(ℝ, ℝ) p₀
            (u ∘ fun y : SpatialNeckSphere => (id y, x)) =
          (fun p : SpatialNeckSphere => u (p, x)) ∘ (extChartAt (𝓡 2) p₀).symm := by
        rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
        rfl
      rw [heq]
      exact hloc.comp_continuous (continuousAt_extChartAt_symm (I := 𝓡 2) p₀)
    exact hloc_c.fderiv_eq_zero
  have hG1 : (G.1 : TangentSpace (𝓡 2) p₀) = 0 := by
    by_contra hne
    have hpos := hS.pos p₀ G.1 hne
    let v : TangentSpace SpatialNeckCylinderModel (p₀, x) := ((G.1 : TangentSpace (𝓡 2) p₀), 0)
    have hinner0 : appCylMetric.inner (p₀, x) G v = 0 := by
      rw [DifferentialGeometry.Geometry.Operator.inner_gradFun]
      have hmv : mfderiv SpatialNeckCylinderModel 𝓘(ℝ, ℝ) u (p₀, x) v =
          mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (u ∘ fun y : SpatialNeckSphere => (id y, x)) p₀ G.1 := by
        rw [hcomp.mfderiv]
        rfl
      change (mfderiv SpatialNeckCylinderModel 𝓘(ℝ, ℝ) u (p₀, x) v : ℝ) = 0
      rw [hmv]
      change (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : SpatialNeckSphere => u (p, x)) p₀ G.1 : ℝ) = 0
      have hz_apply :
          (0 : TangentSpace (𝓡 2) p₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (u (p₀, x))) G.1 =
            (0 : ℝ) := rfl
      rw [hmfd_sph]
      exact hz_apply
    rw [appCylMetric_inner_eq (p₀, x) G v] at hinner0
    change hS.inner p₀ G.1 G.1 + G.2 * 0 = 0 at hinner0
    linarith
  have h1 : appCylAxialDeriv u (p₀, x) = G.2 := by
    unfold appCylAxialDeriv
    rw [appCylMetric_inner_eq (p₀, x) G
      (DifferentialGeometry.Geometry.Metric.cylinderAxis (p₀, x))]
    have hz : hS.inner p₀ G.1 (0 : TangentSpace (𝓡 2) p₀) = 0 := map_zero _
    have hax1 :
        (DifferentialGeometry.Geometry.Metric.cylinderAxis
          (I := 𝓡 2) (M := SpatialNeckSphere) (p₀, x)).1 =
          (0 : TangentSpace (𝓡 2) p₀) := rfl
    have hax2 :
        (DifferentialGeometry.Geometry.Metric.cylinderAxis
          (I := 𝓡 2) (M := SpatialNeckSphere) (p₀, x)).2 = 1 := rfl
    rw [hax1, hax2, hz, zero_add, mul_one]
  rw [h1, appCylMetric_inner_eq (p₀, x) G G]
  have hz : ∀ v : TangentSpace (𝓡 2) p₀, v = 0 → hS.inner p₀ v v = 0 := by
    rintro v rfl; simp
  have h0 : hS.inner p₀ G.1 G.1 = 0 := hz G.1 hG1
  rw [h0, zero_add, sq]

lemma abs_hessFun_le_cylHessianNormSq {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u)
    (q : AppCyl) (v w : TangentSpace SpatialNeckCylinderModel q) :
    |DifferentialGeometry.Geometry.Operator.hessFun appCylMetric u q v w| ≤
      Real.sqrt (cylHessianNormSq u q) *
        Real.sqrt (appCylMetric.inner q v v) *
        Real.sqrt (appCylMetric.inner q w w) := by
  have h1 := DifferentialGeometry.Tensor0SBundle.abs_apply_le_sqrt_normSq_mul_prod
    (I := SpatialNeckCylinderModel) appCylMetric q 2 (hessianTensorAt appCylMetric u q)
    (DifferentialGeometry.Geometry.Curvature.vec2 v w)
  rw [hessianTensorAt_apply_eq_hessFun appCylMetric u hu q v w, Fin.prod_univ_two] at h1
  simp only [DifferentialGeometry.Geometry.Curvature.vec2, ↓reduceIte, one_ne_zero] at h1
  unfold cylHessianNormSq
  linarith [h1]

lemma hasDerivAt_curve_inner_gradFun_cylinderAxis {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u)
    {η : ℝ → AppCyl} (hη : ContMDiff 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞ η) (t : ℝ) :
    HasDerivAt (fun s : ℝ => appCylAxialDeriv u (η s))
      (DifferentialGeometry.Geometry.Operator.hessFun appCylMetric u (η t)
        (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ))
        (DifferentialGeometry.Geometry.Metric.cylinderAxis (η t))) t := by
  let G : (q : AppCyl) → TangentSpace SpatialNeckCylinderModel q :=
    DifferentialGeometry.Geometry.Operator.gradFun (I := SpatialNeckCylinderModel) appCylMetric u
  let A : (q : AppCyl) → TangentSpace SpatialNeckCylinderModel q :=
    DifferentialGeometry.Geometry.Metric.cylinderAxis
  have hG : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel.tangent
      (T% G) (η t) :=
    (DifferentialGeometry.Geometry.Operator.gradFun_contMDiff_total
      (I := SpatialNeckCylinderModel) appCylMetric hu).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel.tangent
      (T% A) (η t) :=
    (DifferentialGeometry.Geometry.Metric.contMDiff_cylinderAxis
      (I := 𝓡 2) (M := SpatialNeckSphere)).mdifferentiableAt (by simp)
  have hm := (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
    appCylMetric).mvfderiv_inner (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ)) hG hA
  have hA0 : DifferentialGeometry.Geometry.Connection.leviCivitaConnection
      appCylMetric A (η t) (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ)) = 0 := by
    rw [appCylMetric_eq_cylinderMetric]
    exact DifferentialGeometry.Geometry.Connection.leviCivita_cylinderAxis _ (η t) _
  rw [hA0, map_zero, add_zero] at hm
  have hhess : appCylMetric.inner (η t)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection appCylMetric G (η t)
        (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ)))
      (A (η t)) =
      DifferentialGeometry.Geometry.Operator.hessFun appCylMetric u (η t)
        (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ)) (A (η t)) := by
    exact (DifferentialGeometry.Geometry.Connection.hessFun_eq_cov_grad appCylMetric hu (η t)
      (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ)) (A (η t))).symm
  rw [hhess] at hm
  let L : TangentSpace SpatialNeckCylinderModel (η t) →L[ℝ] ℝ :=
    mfderiv SpatialNeckCylinderModel 𝓘(ℝ, ℝ) (appCylAxialDeriv u) (η t)
  let M : ℝ →L[ℝ] TangentSpace SpatialNeckCylinderModel (η t) :=
    mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t
  have h1 : MDifferentiableAt SpatialNeckCylinderModel 𝓘(ℝ, ℝ) (appCylAxialDeriv u) (η t) :=
    (appCylAxialDeriv_contMDiff hu).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t :=
    hη.mdifferentiableAt (by simp)
  have hcomp : HasFDerivAt (fun s : ℝ => appCylAxialDeriv u (η s)) (L.comp M) t :=
    (h1.hasMFDerivAt.comp t h2.hasMFDerivAt).hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ => appCylAxialDeriv u (η s)) (L (M (1 : ℝ))) t :=
    hcomp.hasDerivAt
  refine hd.congr_deriv ?_
  have heq_f : appCylAxialDeriv u =
      fun b => appCylMetric.inner b (G b) (DifferentialGeometry.Geometry.Metric.cylinderAxis b) :=
    rfl
  dsimp only [M]
  dsimp only [A] at hm
  change mvfderiv SpatialNeckCylinderModel (appCylAxialDeriv u) (η t)
    (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ)) = _
  rw [heq_f]
  exact hm

lemma appCylAxialDeriv_greatCircle_osc {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u)
    {x eL : ℝ} (hhess : ∀ p : SpatialNeckSphere,
      Real.sqrt (cylHessianNormSq u (p, x)) ≤ eL)
    (p₀ p : SpatialNeckSphere) :
    |appCylAxialDeriv u (p, x) - appCylAxialDeriv u (p₀, x)| ≤
      Real.pi * Real.sqrt 2 * eL := by
  obtain ⟨w, hw, hp₀w, θ, hθ, hγθ⟩ := greatCircle_connect p₀ p
  let γ := DifferentialGeometry.Geometry.greatCircle p₀ w hw hp₀w
  let η : ℝ → AppCyl := fun t => (γ t, x)
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ :=
    DifferentialGeometry.Geometry.greatCircle_smooth p₀ w hw hp₀w
  have hη_sm : ContMDiff 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞ η :=
    hγ_sm.prodMk contMDiff_const
  let F : ℝ → ℝ := fun t => appCylAxialDeriv u (η t)
  have hF_deriv : ∀ t : ℝ, ‖deriv F t‖ ≤ Real.sqrt 2 * eL := by
    intro t
    have hd := hasDerivAt_curve_inner_gradFun_cylinderAxis hu hη_sm t
    change HasDerivAt F _ t at hd
    rw [hd.deriv, Real.norm_eq_abs]
    have hcs := abs_hessFun_le_cylHessianNormSq hu (η t)
      (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ))
      (DifferentialGeometry.Geometry.Metric.cylinderAxis (η t))
    have hax : appCylMetric.inner (η t)
        (DifferentialGeometry.Geometry.Metric.cylinderAxis (η t))
        (DifferentialGeometry.Geometry.Metric.cylinderAxis (η t)) = 1 := by
      rw [appCylMetric_eq_cylinderMetric]
      exact DifferentialGeometry.Geometry.Metric.cylinderMetric_axis_unit _ (η t)
    have hvel : mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t
          (DifferentialGeometry.constantModelVectorField (1 : ℝ) t) =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (DifferentialGeometry.constantModelVectorField (1 : ℝ) t),
          (0 : ℝ)) := by
      have hmk : HasMFDerivAt 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t
          (ContinuousLinearMap.prod (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t)
            (0 : ℝ →L[ℝ] ℝ)) :=
        (hγ_sm.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) x t)
      rw [hmk.mfderiv]
      rfl
    have hvel_norm : appCylMetric.inner (η t)
        (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ)) = 2 := by
      let hS := DifferentialGeometry.scaleMetric 2 two_pos_real
        (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
      change appCylMetric.inner (η t)
        (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t
          (DifferentialGeometry.constantModelVectorField (1 : ℝ) t))
        (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t
          (DifferentialGeometry.constantModelVectorField (1 : ℝ) t)) = 2
      rw [appCylMetric_inner_eq (η t)]
      have hv1 : (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t
          (DifferentialGeometry.constantModelVectorField (1 : ℝ) t)).1 =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (DifferentialGeometry.constantModelVectorField 1 t) :=
        congrArg Prod.fst hvel
      have hv2 : (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t
          (DifferentialGeometry.constantModelVectorField (1 : ℝ) t)).2 = 0 :=
        congrArg Prod.snd hvel
      change (DifferentialGeometry.scaleMetric 2 two_pos_real
          (DifferentialGeometry.Geometry.roundMetric
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).inner
          (γ t) _ _ + _ * _ = 2
      rw [hv1, hv2, mul_zero, add_zero, DifferentialGeometry.scaleMetric_inner,
        DifferentialGeometry.Geometry.greatCircle_speed p₀ w hw hp₀w t]
      ring
    rw [hax, Real.sqrt_one, mul_one, hvel_norm] at hcs
    have hle : Real.sqrt (cylHessianNormSq u (η t)) ≤ eL := hhess (γ t)
    calc |DifferentialGeometry.Geometry.Operator.hessFun appCylMetric u (η t)
          (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η t (1 : ℝ))
          (DifferentialGeometry.Geometry.Metric.cylinderAxis (η t))|
        ≤ Real.sqrt (cylHessianNormSq u (η t)) * Real.sqrt 2 := hcs
      _ ≤ eL * Real.sqrt 2 := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * eL := by ring
  have hmvt' := Convex.norm_image_sub_le_of_norm_deriv_le (f := F)
    (C := Real.sqrt 2 * eL)
    (fun t _ => by
      dsimp only [F]
      exact (hasDerivAt_curve_inner_gradFun_cylinderAxis hu hη_sm t).differentiableAt)
    (fun t _ => hF_deriv t)
    (convex_Icc (0 : ℝ) θ) (Set.left_mem_Icc.mpr hθ.1) (Set.right_mem_Icc.mpr hθ.1)
  have hsub : |F θ - F 0| ≤ Real.sqrt 2 * eL * (θ - 0) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hθ.1)] using hmvt'
  have heq0 : F 0 = appCylAxialDeriv u (p₀, x) := by
    simp [F, η, γ]
  have heqθ : F θ = appCylAxialDeriv u (p, x) := by
    simp [F, η, γ, hγθ]
  rw [heq0, heqθ] at hsub
  have heL_nn : 0 ≤ eL := (Real.sqrt_nonneg _).trans (hhess p₀)
  calc |appCylAxialDeriv u (p, x) - appCylAxialDeriv u (p₀, x)|
      ≤ Real.sqrt 2 * eL * (θ - 0) := hsub
    _ ≤ Real.sqrt 2 * eL * Real.pi := by
        apply mul_le_mul_of_nonneg_left (by linarith [hθ.2])
        exact mul_nonneg (Real.sqrt_nonneg _) heL_nn
    _ = Real.pi * Real.sqrt 2 * eL := by ring

lemma appCylAxialDeriv_second_deriv {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u)
    (p : SpatialNeckSphere) (x : ℝ) :
    HasDerivAt (fun y : ℝ => appCylAxialDeriv u (p, y))
      (DifferentialGeometry.Geometry.Operator.hessFun appCylMetric u (p, x)
        (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, x))
        (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, x))) x := by
  let η : ℝ → AppCyl := fun y => (p, y)
  have hη_sm : ContMDiff 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞ η :=
    contMDiff_const.prodMk contMDiff_id
  have hvel : mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η x (1 : ℝ) =
      DifferentialGeometry.Geometry.Metric.cylinderAxis (p, x) := by
    have hmk : HasMFDerivAt 𝓘(ℝ, ℝ) SpatialNeckCylinderModel η x
        (ContinuousLinearMap.prod (0 : ℝ →L[ℝ] TangentSpace (𝓡 2) p)
          (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) p x).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) x)
    rw [hmk.mfderiv]
    rfl
  have hd := hasDerivAt_curve_inner_gradFun_cylinderAxis hu hη_sm x
  rw [hvel] at hd
  exact hd

/-- Spherical average of a function `u : AppCyl → ℝ` at axial coordinate `x`. -/
noncomputable def sphereAvg (u : AppCyl → ℝ) (x : ℝ) : ℝ :=
  (8 * Real.pi)⁻¹ * ∫ p : SpatialNeckSphere, u (p, x) ∂appSphereVolume

lemma hasDerivAt_sphereAvg {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u) (x : ℝ) :
    HasDerivAt (sphereAvg u) (sphereAvg (appCylAxialDeriv u) x) x := by
  let F : ℝ → SpatialNeckSphere → ℝ := fun y p => u (p, y)
  let F' : ℝ → SpatialNeckSphere → ℝ := fun y p => appCylAxialDeriv u (p, y)
  have hF_cont : Continuous (fun q : SpatialNeckSphere × ℝ => u q) := hu.continuous
  have hF'_cont : Continuous (fun q : SpatialNeckSphere × ℝ => appCylAxialDeriv u q) :=
    (appCylAxialDeriv_contMDiff hu).continuous
  have hs : Set.Icc (x - 1) (x + 1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hcomp_img : IsCompact ((fun q : SpatialNeckSphere × ℝ =>
      appCylAxialDeriv u q) '' (Set.univ ×ˢ Set.Icc (x - 1) (x + 1))) :=
    (isCompact_univ.prod isCompact_Icc).image hF'_cont
  obtain ⟨B, hB⟩ := hcomp_img.isBounded.subset_closedBall 0
  let bound : SpatialNeckSphere → ℝ := fun _ => max B 0
  have h_bound_int : Integrable bound appSphereVolume := integrable_const _
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := appSphereVolume)
    (F := F) (F' := F') hs
    (Eventually.of_forall fun y =>
      (hF_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hF'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun p y hy => by
      have hmem : appCylAxialDeriv u (p, y) ∈
          (fun q : SpatialNeckSphere × ℝ => appCylAxialDeriv u q) ''
            (Set.univ ×ˢ Set.Icc (x - 1) (x + 1)) :=
        ⟨(p, y), ⟨Set.mem_univ p, hy⟩, rfl⟩
      have hd0 := hB hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hd0
      exact hd0.trans (le_max_left B 0))
    h_bound_int
    (Eventually.of_forall fun p y _ => by
      have h1 : HasDerivAt (fun z : ℝ => u (p, z)) (deriv (fun z : ℝ => u (p, z)) y) y := by
        have hsm : ContDiff ℝ ∞ (fun z : ℝ => u (p, z)) := by
          have hm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ => u (p, z)) :=
            hu.comp (contMDiff_const.prodMk contMDiff_id)
          exact hm.contDiff
        exact (hsm.differentiable (by simp) y).hasDerivAt
      rwa [← appCylAxialDeriv_eq_deriv hu p y] at h1)
  exact hd.2.const_mul (8 * Real.pi)⁻¹

lemma hasDerivAt_sphereAvg_deriv {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u) :
    ∃ v'' : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt (sphereAvg (appCylAxialDeriv u)) (v'' x) x) ∧
      (∀ y : ℝ, |v'' y| ≤ (8 * Real.pi)⁻¹ *
        ∫ p : SpatialNeckSphere, Real.sqrt (cylHessianNormSq u (p, y)) ∂appSphereVolume) ∧
      Continuous v'' := by
  let d2 : SpatialNeckSphere → ℝ → ℝ := fun p y =>
    DifferentialGeometry.Geometry.Operator.hessFun appCylMetric u (p, y)
      (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, y))
      (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, y))
  let F : ℝ → SpatialNeckSphere → ℝ := fun y p => appCylAxialDeriv u (p, y)
  let F' : ℝ → SpatialNeckSphere → ℝ := fun y p => d2 p y
  have hF'_eq : ∀ p y, d2 p y = deriv (fun z => appCylAxialDeriv u (p, z)) y := fun p y =>
    (appCylAxialDeriv_second_deriv hu p y).deriv.symm
  have hF_cont : Continuous (fun q : SpatialNeckSphere × ℝ => appCylAxialDeriv u q) :=
    (appCylAxialDeriv_contMDiff hu).continuous
  have hF'_sm : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞
      (fun q : AppCyl => d2 q.1 q.2) := by
    have hA : ContMDiff SpatialNeckCylinderModel SpatialNeckCylinderModel.tangent ∞
        (fun q : AppCyl => (⟨q, DifferentialGeometry.Geometry.Metric.cylinderAxis q⟩ :
          TangentBundle SpatialNeckCylinderModel AppCyl)) :=
      DifferentialGeometry.Geometry.Metric.contMDiff_cylinderAxis
    have hgrad_ax : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞
        (fun q : AppCyl => appCylAxialDeriv u q) :=
      appCylAxialDeriv_contMDiff hu
    have hder : ∀ p y, d2 p y = deriv (fun z => appCylAxialDeriv u (p, z)) y := hF'_eq
    have hcm : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞
        (fun q : AppCyl => deriv (fun z : ℝ => appCylAxialDeriv u (q.1, z)) q.2) := by
      have hm := (DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
        appCylMetric
        (DifferentialGeometry.Geometry.Operator.gradG appCylMetric ⟨appCylAxialDeriv u, hgrad_ax⟩)
        ⟨DifferentialGeometry.Geometry.Metric.cylinderAxis, hA⟩)
      have heq_f : (fun q : AppCyl => appCylMetric.inner q
          (DifferentialGeometry.Geometry.Operator.gradFun appCylMetric
            (appCylAxialDeriv u) q)
          (DifferentialGeometry.Geometry.Metric.cylinderAxis q)) =
          fun q : AppCyl => deriv (fun z : ℝ => appCylAxialDeriv u (q.1, z)) q.2 := by
        funext q
        exact appCylAxialDeriv_eq_deriv hgrad_ax q.1 q.2
      rw [← heq_f]
      exact hm
    have heq_d2 : (fun q : AppCyl => d2 q.1 q.2) =
        fun q : AppCyl => deriv (fun z : ℝ => appCylAxialDeriv u (q.1, z)) q.2 := by
      funext q
      exact hder q.1 q.2
    rw [heq_d2]
    exact hcm
  have hF'_cont : Continuous (fun q : SpatialNeckSphere × ℝ => d2 q.1 q.2) := hF'_sm.continuous
  let v'' : ℝ → ℝ := fun y => (8 * Real.pi)⁻¹ * ∫ p : SpatialNeckSphere, d2 p y ∂appSphereVolume
  refine ⟨v'', ?_, ?_, ?_⟩
  · intro x
    have hs : Set.Icc (x - 1) (x + 1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    have hcomp_img : IsCompact ((fun q : SpatialNeckSphere × ℝ => d2 q.1 q.2) ''
        (Set.univ ×ˢ Set.Icc (x - 1) (x + 1))) :=
      (isCompact_univ.prod isCompact_Icc).image hF'_cont
    obtain ⟨B, hB⟩ := hcomp_img.isBounded.subset_closedBall 0
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := appSphereVolume)
      (F := F) (F' := F') hs
      (Eventually.of_forall fun y =>
        (hF_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hF'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun p y hy => by
        have hmem : d2 p y ∈ (fun q : SpatialNeckSphere × ℝ => d2 q.1 q.2) ''
            (Set.univ ×ˢ Set.Icc (x - 1) (x + 1)) :=
          ⟨(p, y), ⟨Set.mem_univ p, hy⟩, rfl⟩
        have hd0 := hB hmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hd0
        exact hd0.trans (le_max_left B 0))
      (integrable_const _)
      (Eventually.of_forall fun p y _ => appCylAxialDeriv_second_deriv hu p y)
    exact hd.2.const_mul (8 * Real.pi)⁻¹
  · intro y
    dsimp [v'']
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : |∫ p : SpatialNeckSphere, d2 p y ∂appSphereVolume| ≤
        ∫ p : SpatialNeckSphere, |d2 p y| ∂appSphereVolume :=
      abs_integral_le_integral_abs
    refine h1.trans ?_
    have hint1 : Integrable (fun p : SpatialNeckSphere => |d2 p y|) appSphereVolume :=
      (hF'_cont.comp (continuous_id.prodMk continuous_const)).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p : SpatialNeckSphere =>
        Real.sqrt (cylHessianNormSq u (p, y))) appSphereVolume := by
      have hcont_h : Continuous (fun p : SpatialNeckSphere =>
          Real.sqrt (cylHessianNormSq u (p, y))) := by
        apply Real.continuous_sqrt.comp
        have hch : Continuous (fun q : AppCyl => cylHessianNormSq u q) := by
          unfold cylHessianNormSq
          have hT : ∀ q, hessianTensorAt appCylMetric u q =
              DifferentialGeometry.Geometry.Connection.hessTensorAt appCylMetric u q :=
            fun q => hessianTensorAt_eq_hessTensorAt appCylMetric u hu q
          simp_rw [hT]
          have hch_f : ∀ q, DifferentialGeometry.Tensor0SBundle.normSq0S
              appCylMetric q 2 (DifferentialGeometry.Geometry.Connection.hessTensorAt
                appCylMetric u q) =
              DifferentialGeometry.Geometry.Operator.chartHessFrobeniusSq appCylMetric u q :=
            fun q => DifferentialGeometry.Geometry.Curvature.surfaceEntropy_hessian_norm_eq_chart
              appCylMetric ⟨u, hu⟩ q
          simp_rw [hch_f]
          exact DifferentialGeometry.Analysis.Laplacian.chartHessFrobeniusSq_continuous
            (I := SpatialNeckCylinderModel) appCylMetric hu
        exact hch.comp (continuous_id.prodMk continuous_const)
      exact hcont_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine integral_mono hint1 hint2 fun p => ?_
    have hcs := abs_hessFun_le_cylHessianNormSq hu (p, y)
      (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, y))
      (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, y))
    have hax : appCylMetric.inner (p, y)
        (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, y))
        (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, y)) = 1 := by
      rw [appCylMetric_eq_cylinderMetric]
      exact DifferentialGeometry.Geometry.Metric.cylinderMetric_axis_unit _ (p, y)
    rw [hax, Real.sqrt_one, mul_one, mul_one] at hcs
    exact hcs
  · dsimp [v'']
    apply Continuous.const_mul
    rw [continuous_iff_continuousAt]
    intro y
    have hcomp_img : IsCompact ((fun q : SpatialNeckSphere × ℝ => d2 q.1 q.2) ''
        (Set.univ ×ˢ Set.Icc (y - 1) (y + 1))) :=
      (isCompact_univ.prod isCompact_Icc).image hF'_cont
    obtain ⟨B, hB⟩ := hcomp_img.isBounded.subset_closedBall 0
    refine continuousAt_of_dominated (bound := fun _ : SpatialNeckSphere => max B 0) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun z =>
        (hF'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by linarith : y - 1 < y) (by linarith : y < y + 1)] with z hz
      refine Eventually.of_forall fun p => ?_
      have hmem : d2 p z ∈ (fun q : SpatialNeckSphere × ℝ => d2 q.1 q.2) ''
          (Set.univ ×ˢ Set.Icc (y - 1) (y + 1)) :=
        ⟨(p, z), ⟨Set.mem_univ p, hz⟩, rfl⟩
      have hd0 := hB hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hd0
      exact hd0.trans (le_max_left B 0)
    · exact Eventually.of_forall fun p =>
        (hF'_cont.comp (continuous_const.prodMk continuous_id)).continuousAt

/-- Quantitative splitting lower bound for the mixed kernel: for `0 < δ`, `1 ≤ L`, and any
smooth function `u : AppCyl → ℝ` satisfying the splitting inequality on `[0, L] × S²` with error
`eL ≤ 1/40`, necessarily `(1/48) * L⁻¹ * e^{-δ L²} ≤ eL`. -/
theorem mixed_splitting_lower_bound {δ L eL : ℝ} (hδ : 0 < δ) (hL : 1 ≤ L)
    (heL_le : eL ≤ 1 / 40) {u : AppCyl → ℝ}
    (hu : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ u)
    (hsplit : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ p : SpatialNeckSphere,
      |appCylMetric.inner (p, x)
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := SpatialNeckCylinderModel) appCylMetric u (p, x))
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := SpatialNeckCylinderModel) appCylMetric u (p, x)) - 1| +
        Real.sqrt (cylHessianNormSq u (p, x)) +
        |2 * appCylMetric.inner (p, x)
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := SpatialNeckCylinderModel) appCylMetric
              (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q)) (p, x))
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := SpatialNeckCylinderModel) appCylMetric u (p, x)) - u (p, x)| ≤ eL) :
    (1 / 48 : ℝ) * (L⁻¹ * Real.exp (-(δ * L ^ 2))) ≤ eL := by
  have heL_nn : 0 ≤ eL := by
    have h0 := hsplit 0 ⟨le_rfl, by linarith⟩ (Classical.arbitrary SpatialNeckSphere)
    have h1 : 0 ≤ |appCylMetric.inner (Classical.arbitrary SpatialNeckSphere, 0)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u
          (Classical.arbitrary SpatialNeckSphere, 0))
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u
          (Classical.arbitrary SpatialNeckSphere, 0)) - 1| := abs_nonneg _
    have h2 : 0 ≤ Real.sqrt (cylHessianNormSq u (Classical.arbitrary SpatialNeckSphere, 0)) :=
      Real.sqrt_nonneg _
    have h3 : 0 ≤ |2 * appCylMetric.inner (Classical.arbitrary SpatialNeckSphere, 0)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric
          (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q))
          (Classical.arbitrary SpatialNeckSphere, 0))
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u
          (Classical.arbitrary SpatialNeckSphere, 0)) -
        u (Classical.arbitrary SpatialNeckSphere, 0)| := abs_nonneg _
    linarith
  have h1_bnd : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ p : SpatialNeckSphere,
      |appCylMetric.inner (p, x)
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := SpatialNeckCylinderModel) appCylMetric u (p, x))
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := SpatialNeckCylinderModel) appCylMetric u (p, x)) - 1| ≤ eL := by
    intro x hx p
    linarith [hsplit x hx p, Real.sqrt_nonneg (cylHessianNormSq u (p, x)),
      abs_nonneg (2 * appCylMetric.inner (p, x)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric
          (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q)) (p, x))
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p, x)) - u (p, x))]
  have h2_bnd : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ p : SpatialNeckSphere,
      Real.sqrt (cylHessianNormSq u (p, x)) ≤ eL := by
    intro x hx p
    linarith [hsplit x hx p,
      abs_nonneg (appCylMetric.inner (p, x)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p, x))
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p, x)) - 1),
      abs_nonneg (2 * appCylMetric.inner (p, x)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric
          (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q)) (p, x))
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p, x)) - u (p, x))]
  have h3_bnd : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ p : SpatialNeckSphere,
      |(x - mixedMean δ L 1 x) * appCylAxialDeriv u (p, x) - u (p, x)| ≤ eL := by
    intro x hx p
    let ψ : ℝ → ℝ := fun y => -Real.log (mixedK δ L 1 y / (8 * Real.pi * 1))
    have hψ : ContDiff ℝ ∞ ψ := by
      have hdiv : ContDiff ℝ ∞ (fun y => mixedK δ L 1 y / (8 * Real.pi * 1)) :=
        (mixedK_contDiff δ L 1).div_const _
      exact (ContDiff.log hdiv fun y =>
        (div_pos (mixedK_pos hδ L (by norm_num) y) (by positivity)).ne').neg
    have heq_f : (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q)) =
        fun q : AppCyl => ψ q.2 := by
      funext q; dsimp [ψ]; rw [mixedDensity_eq_mixedK]
    have hgrad_f : DifferentialGeometry.Geometry.Operator.gradFun
        (I := SpatialNeckCylinderModel) appCylMetric
        (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q)) (p, x) =
        deriv ψ x • DifferentialGeometry.Geometry.Metric.cylinderAxis (p, x) := by
      rw [heq_f, appCylMetric_eq_cylinderMetric]
      exact DifferentialGeometry.Geometry.Operator.gradFun_comp_height_cylinderMetric _ hψ (p, x)
    have hderiv_ψ : deriv ψ x = (x - mixedMean δ L 1 x) / 2 := by
      simpa [ψ] using deriv_neg_log_mixedK hδ L (by norm_num : (0 : ℝ) < 1) x
    have hinner_eq : 2 * appCylMetric.inner (p, x)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric
          (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q)) (p, x))
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p, x)) - u (p, x) =
        (x - mixedMean δ L 1 x) * appCylAxialDeriv u (p, x) - u (p, x) := by
      rw [hgrad_f, hderiv_ψ, map_smul]
      change 2 * (((x - mixedMean δ L 1 x) / 2) *
          appCylMetric.inner (p, x) (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, x))
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := SpatialNeckCylinderModel) appCylMetric u (p, x))) - u (p, x) = _
      rw [appCylMetric.symm (p, x)
        (DifferentialGeometry.Geometry.Metric.cylinderAxis (p, x))
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p, x))]
      unfold appCylAxialDeriv
      ring
    rw [← hinner_eq]
    linarith [hsplit x hx p,
      abs_nonneg (appCylMetric.inner (p, x)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p, x))
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := SpatialNeckCylinderModel) appCylMetric u (p, x)) - 1),
      Real.sqrt_nonneg (cylHessianNormSq u (p, x))]
  let v : ℝ → ℝ := sphereAvg u
  let v' : ℝ → ℝ := sphereAvg (appCylAxialDeriv u)
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (v' x) x := hasDerivAt_sphereAvg hu
  have hv_avg_eqn : ∀ x ∈ Set.Icc (0 : ℝ) L,
      |(x - mixedMean δ L 1 x) * v' x - v x| ≤ eL := by
    intro x hx
    dsimp [v, v']
    unfold sphereAvg
    have hint1 : Integrable (fun p : SpatialNeckSphere => appCylAxialDeriv u (p, x))
        appSphereVolume :=
      ((appCylAxialDeriv_contMDiff hu).continuous.comp
        (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p : SpatialNeckSphere => u (p, x)) appSphereVolume :=
      (hu.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomb : (x - mixedMean δ L 1 x) * ((8 * Real.pi)⁻¹ *
          ∫ p : SpatialNeckSphere, appCylAxialDeriv u (p, x) ∂appSphereVolume) -
        (8 * Real.pi)⁻¹ * ∫ p : SpatialNeckSphere, u (p, x) ∂appSphereVolume =
        (8 * Real.pi)⁻¹ * ∫ p : SpatialNeckSphere,
          ((x - mixedMean δ L 1 x) * appCylAxialDeriv u (p, x) - u (p, x)) ∂appSphereVolume := by
      rw [← mul_left_comm, ← integral_const_mul, ← mul_sub,
        ← integral_sub (hint1.const_mul _) hint2]
    rw [hcomb, abs_mul, abs_of_nonneg (by positivity)]
    have h_abs : |∫ p : SpatialNeckSphere,
          ((x - mixedMean δ L 1 x) * appCylAxialDeriv u (p, x) - u (p, x)) ∂appSphereVolume| ≤
        ∫ p : SpatialNeckSphere, eL ∂appSphereVolume := by
      refine abs_integral_le_integral_abs.trans (integral_mono ?_ (integrable_const eL) ?_)
      · exact ((hint1.const_mul _).sub hint2).abs
      · exact fun p => h3_bnd x hx p
    rw [integral_const, smul_eq_mul, appSphereVolume_real_univ] at h_abs
    have hpi : (8 * Real.pi)⁻¹ * ((8 * Real.pi) * eL) = eL := by
      field_simp [Real.pi_ne_zero]
    exact (mul_le_mul_of_nonneg_left h_abs (by positivity)).trans_eq hpi
  have hv0 : |v 0| ≤ eL := by
    have h0 := hv_avg_eqn 0 ⟨le_rfl, by linarith⟩
    rw [mixedMean_zero, sub_zero, zero_mul, zero_sub, abs_neg] at h0
    exact h0
  have hvL_eq : |(L - mixedMean δ L 1 L) * v' L - v L| ≤ eL :=
    hv_avg_eqn L ⟨by linarith, le_rfl⟩
  have hv'_L : 1 / 2 ≤ |v' L| := by
    have hcont_p : ContinuousOn (fun p : SpatialNeckSphere => u (p, L)) Set.univ :=
      (hu.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨p₀, -, hp₀max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_p
    have hsq_p₀ := appCylAxialDeriv_sq_eq_at_sphere_max hu hp₀max
    have h1_p₀ := h1_bnd L ⟨by linarith, le_rfl⟩ p₀
    rw [← hsq_p₀] at h1_p₀
    have hge_34 : 3 / 4 ≤ |appCylAxialDeriv u (p₀, L)| := by
      have hsq : 9 / 16 ≤ (appCylAxialDeriv u (p₀, L)) ^ 2 := by
        linarith [(abs_le.mp h1_p₀).1]
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg (appCylAxialDeriv u (p₀, L))]
    have hosc : ∀ p : SpatialNeckSphere,
        |appCylAxialDeriv u (p, L) - appCylAxialDeriv u (p₀, L)| ≤ 1 / 5 := by
      intro p
      have h1 := appCylAxialDeriv_greatCircle_osc hu (h2_bnd L ⟨by linarith, le_rfl⟩) p₀ p
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hsq2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hprod : Real.pi * Real.sqrt 2 < 8 := by nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]
      have hprod_le : Real.pi * Real.sqrt 2 * eL ≤ 8 * (1 / 40) := by
        nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]
      linarith
    have hsign_int : 1 / 2 ≤ |v' L| := by
      rcases le_or_gt 0 (appCylAxialDeriv u (p₀, L)) with hp₀_nn | hp₀_neg
      · have h_all : ∀ p : SpatialNeckSphere, 1 / 2 ≤ appCylAxialDeriv u (p, L) := by
          intro p
          rw [abs_of_nonneg hp₀_nn] at hge_34
          linarith [(abs_le.mp (hosc p)).1]
        have hint_p : Integrable (fun p : SpatialNeckSphere => appCylAxialDeriv u (p, L))
            appSphereVolume :=
          ((appCylAxialDeriv_contMDiff hu).continuous.comp
            (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        have hmono := integral_mono (integrable_const (1 / 2 : ℝ)) hint_p h_all
        rw [integral_const, smul_eq_mul, appSphereVolume_real_univ] at hmono
        have hv'L_ge : 1 / 2 ≤ v' L := by
          dsimp [v', sphereAvg]
          have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (8 * Real.pi)⁻¹)
          have hsimpl : (8 * Real.pi)⁻¹ * (8 * Real.pi * (1 / 2)) = 1 / 2 := by
            field_simp [Real.pi_ne_zero]
          linarith
        exact hv'L_ge.trans (le_abs_self _)
      · have h_all : ∀ p : SpatialNeckSphere, appCylAxialDeriv u (p, L) ≤ -(1 / 2) := by
          intro p
          rw [abs_of_neg hp₀_neg] at hge_34
          linarith [(abs_le.mp (hosc p)).2]
        have hint_p : Integrable (fun p : SpatialNeckSphere => appCylAxialDeriv u (p, L))
            appSphereVolume :=
          ((appCylAxialDeriv_contMDiff hu).continuous.comp
            (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        have hmono := integral_mono hint_p (integrable_const (-(1 / 2 : ℝ))) h_all
        rw [integral_const, smul_eq_mul, appSphereVolume_real_univ] at hmono
        have hv'L_le : v' L ≤ -(1 / 2) := by
          dsimp [v', sphereAvg]
          have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (8 * Real.pi)⁻¹)
          have hsimpl : (8 * Real.pi)⁻¹ * (8 * Real.pi * -(1 / 2)) = -(1 / 2) := by
            field_simp [Real.pi_ne_zero]
          linarith
        have hneg : 1 / 2 ≤ -v' L := by linarith
        exact hneg.trans (neg_le_abs _)
    exact hsign_int
  have hL_v'_sub_v : |L * v' L - v L| ≤ (1 + L ^ 2 / 2) * eL := by
    obtain ⟨v'', hv''_d, hv''_bnd, hv''_cont⟩ := hasDerivAt_sphereAvg_deriv hu
    let w : ℝ → ℝ := fun x => x * v' x - v x
    have hw_deriv : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt w (x * v'' x) x := by
      intro x _
      have hw1 : HasDerivAt (fun y : ℝ => y * v' y) (1 * v' x + x * v'' x) x :=
        (hasDerivAt_id x).mul (hv''_d x)
      have hw2 := hw1.sub (hv_deriv x)
      convert hw2 using 1
      ring
    have hint_xd : IntervalIntegrable (fun x : ℝ => x * v'' x) volume 0 L :=
      (continuous_id.mul hv''_cont).intervalIntegrable 0 L
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hw_deriv x (by rwa [Set.uIcc_of_le (by linarith)] at hx)) hint_xd
    have h_v''_le : ∀ x ∈ Set.Icc (0 : ℝ) L, |v'' x| ≤ eL := by
      intro x hx
      refine (hv''_bnd x).trans ?_
      have hint_h : Integrable (fun p : SpatialNeckSphere =>
          Real.sqrt (cylHessianNormSq u (p, x))) appSphereVolume := by
        refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
        apply Real.continuous_sqrt.comp
        have hch : Continuous (fun q : AppCyl => cylHessianNormSq u q) := by
          unfold cylHessianNormSq
          have hT : ∀ q, hessianTensorAt appCylMetric u q =
              DifferentialGeometry.Geometry.Connection.hessTensorAt appCylMetric u q :=
            fun q => hessianTensorAt_eq_hessTensorAt appCylMetric u hu q
          simp_rw [hT]
          have hch_f : ∀ q, DifferentialGeometry.Tensor0SBundle.normSq0S
              appCylMetric q 2 (DifferentialGeometry.Geometry.Connection.hessTensorAt
                appCylMetric u q) =
              DifferentialGeometry.Geometry.Operator.chartHessFrobeniusSq appCylMetric u q :=
            fun q => DifferentialGeometry.Geometry.Curvature.surfaceEntropy_hessian_norm_eq_chart
              appCylMetric ⟨u, hu⟩ q
          simp_rw [hch_f]
          exact DifferentialGeometry.Analysis.Laplacian.chartHessFrobeniusSq_continuous
            (I := SpatialNeckCylinderModel) appCylMetric hu
        exact hch.comp (continuous_id.prodMk continuous_const)
      have hmono := integral_mono hint_h (integrable_const eL) (fun p => h2_bnd x hx p)
      rw [integral_const, smul_eq_mul, appSphereVolume_real_univ] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (8 * Real.pi)⁻¹)
      have hsimpl : (8 * Real.pi)⁻¹ * (8 * Real.pi * eL) = eL := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hint_le : |∫ x in (0 : ℝ)..L, x * v'' x| ≤ (L ^ 2 / 2) * eL := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (a := (0 : ℝ)) (b := L)
        (f := fun x : ℝ => x * v'' x) (μ := volume) (by linarith)
      have hint_abs : IntervalIntegrable (fun x : ℝ => |x * v'' x|) volume 0 L :=
        (continuous_id.mul hv''_cont).abs.intervalIntegrable 0 L
      have hint_xe : IntervalIntegrable (fun x : ℝ => x * eL) volume 0 L :=
        (continuous_id.mul continuous_const).intervalIntegrable 0 L
      have h2 := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := L) (by linarith)
        hint_abs hint_xe fun x hx => by
          rw [abs_mul, abs_of_nonneg hx.1]
          exact mul_le_mul_of_nonneg_left (h_v''_le x hx) hx.1
      have h3 : ∫ x in (0 : ℝ)..L, x * eL = (L ^ 2 / 2) * eL := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
      linarith
    have hw_eq : w L = w 0 + ∫ x in (0 : ℝ)..L, x * v'' x := by linarith
    have hw0 : |w 0| ≤ eL := by
      dsimp [w]
      simpa using hv0
    calc |L * v' L - v L| = |w 0 + ∫ x in (0 : ℝ)..L, x * v'' x| := by
          dsimp [w] at hw_eq ⊢; rw [hw_eq]
      _ ≤ |w 0| + |∫ x in (0 : ℝ)..L, x * v'' x| := abs_add_le _ _
      _ ≤ eL + (L ^ 2 / 2) * eL := add_le_add hw0 hint_le
      _ = (1 + L ^ 2 / 2) * eL := by ring
  have hm_mul : |mixedMean δ L 1 L * v' L| ≤ (2 + L ^ 2 / 2) * eL := by
    have heq : mixedMean δ L 1 L * v' L =
        (L * v' L - v L) - ((L - mixedMean δ L 1 L) * v' L - v L) := by ring
    rw [heq]
    calc |(L * v' L - v L) - ((L - mixedMean δ L 1 L) * v' L - v L)|
        ≤ |L * v' L - v L| + |(L - mixedMean δ L 1 L) * v' L - v L| := abs_sub_le_abs_add _ _
      _ ≤ (1 + L ^ 2 / 2) * eL + eL := add_le_add hL_v'_sub_v hvL_eq
      _ = (2 + L ^ 2 / 2) * eL := by ring
  have hm_L := mixedMean_at_L hδ hL
  have hm_nn : 0 ≤ mixedMean δ L 1 L :=
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.exp_pos _).le).trans hm_L
  have h12_m : (1 / 2 : ℝ) * mixedMean δ L 1 L ≤ |mixedMean δ L 1 L * v' L| := by
    rw [abs_mul, abs_of_nonneg hm_nn, mul_comm (mixedMean δ L 1 L)]
    exact mul_le_mul_of_nonneg_right hv'_L hm_nn
  have h_chain : (1 / 16 : ℝ) * L * Real.exp (-(δ * L ^ 2)) ≤ (2 + L ^ 2 / 2) * eL := by
    nlinarith
  have h2_le : 2 + L ^ 2 / 2 ≤ 3 * L ^ 2 := by nlinarith
  have h3_le : (2 + L ^ 2 / 2) * eL ≤ 3 * L ^ 2 * eL :=
    mul_le_mul_of_nonneg_right h2_le heL_nn
  have hfinal : (1 / 16 : ℝ) * L * Real.exp (-(δ * L ^ 2)) ≤ 3 * L ^ 2 * eL :=
    h_chain.trans h3_le
  have hL_pos : 0 < L := by linarith
  have hdiv : (1 / 16 : ℝ) * L * Real.exp (-(δ * L ^ 2)) / (3 * L ^ 2) ≤ eL := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc (1 / 48 : ℝ) * (L⁻¹ * Real.exp (-(δ * L ^ 2)))
      = (1 / 16 : ℝ) * L * Real.exp (-(δ * L ^ 2)) / (3 * L ^ 2) := by
          field_simp [hL_pos.ne']
          ring
    _ ≤ eL := hdiv

/-- Unconditional proof of the faithfully repaired `prop:mixed-kernel`
(`PropMixedKernelStatementFixed`). -/
theorem prop_mixed_kernel_fixed : PropMixedKernelStatementFixed := by
  intro δ hδ _
  refine ⟨1, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact mixedDissipation_le hδ hL
  · intro L θ x
    exact mixedDensity_reflection δ L θ x
  · intro L θ hθ x
    exact mixedDensity_pos δ L hδ hθ x
  · intro L θ hθ
    exact mixedMeasure_univ hδ L hθ
  · intro e he
    have he_small : ∀ᶠ L in atTop, e L ≤ 1 / 40 := by
      have h_ev1 : ∀ᶠ L in atTop,
          |e L / (L⁻¹ * Real.exp (-(δ * L ^ 2)))| ≤ 1 / 40 :=
        he.eventually (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 40)) |>.mono
          fun _ h => by rwa [Real.dist_eq, sub_zero] at h
      filter_upwards [h_ev1, eventually_ge_atTop (1 : ℝ)] with L h1 hL1
      have hw_pos : 0 < L⁻¹ * Real.exp (-(δ * L ^ 2)) := by positivity
      have hw_le1 : L⁻¹ * Real.exp (-(δ * L ^ 2)) ≤ 1 := by
        have hL_inv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
        have hexp : Real.exp (-(δ * L ^ 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [sq_nonneg L]
        nlinarith [hL_inv, hexp, Real.exp_pos (-(δ * L ^ 2))]
      have he_le : |e L| ≤ (1 / 40 : ℝ) * (L⁻¹ * Real.exp (-(δ * L ^ 2))) := by
        rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos] at h1
        exact h1
      calc e L ≤ |e L| := le_abs_self _
        _ ≤ (1 / 40 : ℝ) * (L⁻¹ * Real.exp (-(δ * L ^ 2))) := he_le
        _ ≤ (1 / 40 : ℝ) * 1 := mul_le_mul_of_nonneg_left hw_le1 (by norm_num)
        _ = 1 / 40 := by ring
    have he_lt : ∀ᶠ L in atTop, e L < (1 / 48 : ℝ) * (L⁻¹ * Real.exp (-(δ * L ^ 2))) := by
      have h_ev2 : ∀ᶠ L in atTop,
          |e L / (L⁻¹ * Real.exp (-(δ * L ^ 2)))| < 1 / 48 :=
        he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 48)) |>.mono
          fun _ h => by rwa [Real.dist_eq, sub_zero] at h
      filter_upwards [h_ev2, eventually_ge_atTop (1 : ℝ)] with L h2 hL1
      have hw_pos : 0 < L⁻¹ * Real.exp (-(δ * L ^ 2)) := by positivity
      rw [abs_div, abs_of_pos hw_pos, div_lt_iff₀ hw_pos] at h2
      exact (le_abs_self _).trans_lt h2
    filter_upwards [eventually_ge_atTop (1 : ℝ), he_small, he_lt] with L hL1 h_sm h_lt
    intro u hu hsplit
    have hlow := mixed_splitting_lower_bound hδ hL1 h_sm hu hsplit
    linarith

/-! ### Additional manuscript clauses for `prop:mixed-kernel` (conjugate heat PDE & limit) -/

/-- The mixed density solves the conjugate heat equation `∂_θ k = Δ_{g(-θ)} k - R_{g(-θ)} k`
on the shrinking cylinder `g(-θ) = dx² + θ g_S` (`paper/generic-type-i.tex`, line 29262). -/
theorem mixedDensity_conj_heat_eq {δ : ℝ} (_hδ : 0 < δ) (L : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (q : AppCyl) :
    HasDerivAt (fun θ' : ℝ => mixedDensity δ L θ' q)
      (DifferentialGeometry.Geometry.Operator.laplacian
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection
            (shrinkingCylMetric θ hθ))
          (shrinkingCylMetric θ hθ) (mixedDensity δ L θ) q -
        DifferentialGeometry.Geometry.Curvature.metricScalarAt
          (shrinkingCylMetric θ hθ) q * mixedDensity δ L θ q) θ := by
  have hθ_sph : shrinkingCylMetric θ hθ =
      DifferentialGeometry.Geometry.Metric.cylinderMetric (shrinkingSphereMetric θ hθ) :=
    shrinkingCylMetric_eq_cylinderMetric θ hθ
  have hR : DifferentialGeometry.Geometry.Curvature.metricScalarAt
      (shrinkingCylMetric θ hθ) q = 1 / θ := by
    rw [hθ_sph, DifferentialGeometry.Geometry.Metric.cylinderMetric,
      show DifferentialGeometry.Geometry.Metric.lineMetric =
        DifferentialGeometry.euclideanMetric (E := ℝ) from rfl,
      DifferentialGeometry.Geometry.Curvature.metricScalarAt_productMetric]
    have hline : DifferentialGeometry.Geometry.Curvature.metricScalarAt
        (DifferentialGeometry.euclideanMetric (E := ℝ)) q.2 = 0 :=
      DifferentialGeometry.Geometry.euclideanMetric_scalarCurvature q.2
    have hsph : DifferentialGeometry.Geometry.Curvature.metricScalarAt
        (shrinkingSphereMetric θ hθ) q.1 = 1 / θ := by
      unfold shrinkingSphereMetric
      rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric,
        DifferentialGeometry.Geometry.Curvature.metricScalarAt_roundMetric_eq (n := 2)
          (by norm_num)]
      norm_num
      field_simp [hθ.ne']
    rw [hsph, hline, add_zero]
  have hlap : DifferentialGeometry.Geometry.Operator.laplacian
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (shrinkingCylMetric θ hθ))
      (shrinkingCylMetric θ hθ) (mixedDensity δ L θ) q =
      deriv (deriv (fun y : ℝ => mixedK δ L θ y / (8 * Real.pi * θ))) q.2 := by
    rw [hθ_sph]
    have heq : mixedDensity δ L θ =
        fun z : AppCyl => mixedK δ L θ z.2 / (8 * Real.pi * θ) :=
      funext (mixedDensity_eq_mixedK δ L θ)
    rw [heq]
    exact DifferentialGeometry.Geometry.Operator.laplacian_comp_height_cylinderMetric _
      ((mixedK_contDiff δ L θ).div_const _) q
  rw [hR, hlap]
  have hfun_eq : (fun θ' : ℝ => mixedDensity δ L θ' q) =
      fun θ' : ℝ => (1 / (8 * Real.pi * θ')) *
        ∑ i : Fin 3, mixedWeights δ L i * mixedG θ' (q.2 - mixedCenters L i) := by
    funext θ'
    rw [mixedDensity_eq_mixedK, mixedK, div_eq_inv_mul, one_div]
  rw [hfun_eq]
  have hG_t : ∀ (i : Fin 3), HasDerivAt (fun θ' : ℝ => mixedG θ' (q.2 - mixedCenters L i))
      (((-(1 / (2 * θ)) + (q.2 - mixedCenters L i) ^ 2 / (4 * θ ^ 2))) *
        mixedG θ (q.2 - mixedCenters L i)) θ := by
    intro i
    let y := q.2 - mixedCenters L i
    have hpow1 : HasDerivAt (fun θ' : ℝ => (4 * Real.pi * θ') ^ (-(1 : ℝ) / 2))
        ((-(1 : ℝ) / 2) * (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2 - 1) * (4 * Real.pi)) θ := by
      have h1 : HasDerivAt (fun θ' : ℝ => 4 * Real.pi * θ') (4 * Real.pi) θ := by
        simpa using (hasDerivAt_id θ).const_mul (4 * Real.pi)
      have h2 := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2)
        (Or.inl (by positivity : 4 * Real.pi * θ ≠ 0))).comp θ h1
      exact h2
    have hpow2 : HasDerivAt (fun θ' : ℝ => Real.exp (-(y ^ 2) / (4 * θ')))
        ((y ^ 2 / (4 * θ ^ 2)) * Real.exp (-(y ^ 2) / (4 * θ))) θ := by
      have hi : HasDerivAt (fun θ' : ℝ => -(y ^ 2) / (4 * θ')) (y ^ 2 / (4 * θ ^ 2)) θ := by
        have hinv : HasDerivAt (fun θ' : ℝ => θ'⁻¹) (-(θ ^ 2)⁻¹) θ := hasDerivAt_inv hθ.ne'
        have hm := hinv.const_mul (-(y ^ 2) / 4)
        convert hm using 1
        · funext θ'; ring
        · field_simp [hθ.ne']
      have he := hi.exp
      convert he using 1
      ring
    have hm := hpow1.mul hpow2
    convert hm using 1
    · funext θ'; rfl
    · unfold mixedG
      have hr : (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2 - 1) =
          (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) * (4 * Real.pi * θ)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one]
      rw [hr]
      field_simp [hθ.ne', Real.pi_ne_zero]
      ring
  have hK_t : HasDerivAt
      (fun θ' : ℝ => ∑ i : Fin 3, mixedWeights δ L i * mixedG θ' (q.2 - mixedCenters L i))
      (∑ i : Fin 3, mixedWeights δ L i *
        ((-(1 / (2 * θ)) + (q.2 - mixedCenters L i) ^ 2 / (4 * θ ^ 2)) *
          mixedG θ (q.2 - mixedCenters L i))) θ :=
    HasDerivAt.fun_sum fun i _ => (hG_t i).const_mul _
  have hc_t : HasDerivAt (fun θ' : ℝ => 1 / (8 * Real.pi * θ'))
      (-(1 / θ) * (1 / (8 * Real.pi * θ))) θ := by
    have hinv := (hasDerivAt_inv hθ.ne').const_mul (1 / (8 * Real.pi))
    convert hinv using 1
    · funext θ'; field_simp
    · field_simp [hθ.ne', Real.pi_ne_zero]
  have hprod := hc_t.mul hK_t
  have hK_xx : deriv (deriv (fun y : ℝ => mixedK δ L θ y / (8 * Real.pi * θ))) q.2 =
      (1 / (8 * Real.pi * θ)) *
        ∑ i : Fin 3, mixedWeights δ L i *
          ((-(1 / (2 * θ)) + (q.2 - mixedCenters L i) ^ 2 / (4 * θ ^ 2)) *
            mixedG θ (q.2 - mixedCenters L i)) := by
    have hd1 : deriv (fun y : ℝ => mixedK δ L θ y / (8 * Real.pi * θ)) =
        fun y : ℝ => (1 / (8 * Real.pi * θ)) *
          ∑ i : Fin 3, mixedWeights δ L i *
            (-((y - mixedCenters L i) / (2 * θ)) * mixedG θ (y - mixedCenters L i)) := by
      funext y
      have hK_y : HasDerivAt (fun z : ℝ => mixedK δ L θ z / (8 * Real.pi * θ))
          ((1 / (8 * Real.pi * θ)) * ∑ i : Fin 3, mixedWeights δ L i *
            (-((y - mixedCenters L i) / (2 * θ)) * mixedG θ (y - mixedCenters L i))) y := by
        have hs : HasDerivAt (mixedK δ L θ) (∑ i : Fin 3, mixedWeights δ L i *
            (-((y - mixedCenters L i) / (2 * θ)) * mixedG θ (y - mixedCenters L i))) y :=
          HasDerivAt.fun_sum fun i _ =>
            ((hasDerivAt_mixedG hθ (y - mixedCenters L i)).comp y
              ((hasDerivAt_id y).sub_const _)).const_mul _ |>.congr_deriv (by simp)
        simpa [div_eq_inv_mul] using hs.const_mul (1 / (8 * Real.pi * θ))
      exact hK_y.deriv
    rw [hd1]
    have hd2 : HasDerivAt (fun y : ℝ => (1 / (8 * Real.pi * θ)) *
          ∑ i : Fin 3, mixedWeights δ L i *
            (-((y - mixedCenters L i) / (2 * θ)) * mixedG θ (y - mixedCenters L i)))
        ((1 / (8 * Real.pi * θ)) * ∑ i : Fin 3, mixedWeights δ L i *
          ((-(1 / (2 * θ)) + (q.2 - mixedCenters L i) ^ 2 / (4 * θ ^ 2)) *
            mixedG θ (q.2 - mixedCenters L i))) q.2 := by
      refine (HasDerivAt.fun_sum fun i _ => ?_).const_mul _
      have hlin : HasDerivAt (fun y : ℝ => -((y - mixedCenters L i) / (2 * θ)))
          (-(1 / (2 * θ))) q.2 :=
        (((hasDerivAt_id q.2).sub_const (mixedCenters L i)).div_const (2 * θ)).neg.congr_deriv
          (by ring)
      have hg : HasDerivAt (fun y : ℝ => mixedG θ (y - mixedCenters L i))
          (-((q.2 - mixedCenters L i) / (2 * θ)) * mixedG θ (q.2 - mixedCenters L i)) q.2 := by
        have h0 := (hasDerivAt_mixedG hθ (q.2 - mixedCenters L i)).comp q.2
          ((hasDerivAt_id q.2).sub_const (mixedCenters L i))
        simpa only [Function.comp_def, id_eq, mul_one] using h0
      have hm := (hlin.mul hg).const_mul (mixedWeights δ L i)
      exact hm.congr_deriv (by ring)
    exact hd2.deriv
  rw [hK_xx, mixedDensity_eq_mixedK]
  refine hprod.congr_deriv ?_
  unfold mixedK
  ring

/-- Terminal weak convergence of the mixed kernel's axial marginal as `θ ↓ 0`: for every
bounded continuous test function `φ : ℝ → ℝ`, the `mixedMeasure δ L θ`-integral of `φ ∘ Prod.snd`
converges to `(1 - p_L) φ(0) + (p_L/2) φ(L) + (p_L/2) φ(-L)`. -/
theorem mixedMeasure_terminal_weak_conv {δ : ℝ} (hδ : 0 < δ) (L : ℝ)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ) {B : ℝ} (hφ_bdd : ∀ x : ℝ, |φ x| ≤ B) :
    Tendsto (fun θ : ℝ => ∫ q : AppCyl, φ q.2 ∂(mixedMeasure δ L θ)) (𝓝[>] 0)
      (𝓝 (∑ i : Fin 3, mixedWeights δ L i * φ (mixedCenters L i))) := by
  let _ : MeasurableSpace AppCyl :=
    DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
  let _ : BorelSpace AppCyl := ⟨rfl⟩
  have hB_nn : 0 ≤ B := (abs_nonneg (φ 0)).trans (hφ_bdd 0)
  have h_eq : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      (∫ q : AppCyl, φ q.2 ∂(mixedMeasure δ L θ)) =
        ∑ i : Fin 3, mixedWeights δ L i * ∫ x : ℝ, mixedG θ (x - mixedCenters L i) * φ x := by
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    unfold mixedMeasure
    rw [dite_eq_left_of_eq_true (eq_true hθ)]
    have hdens_cont : Continuous (mixedDensity δ L θ) := by
      have hfun : mixedDensity δ L θ = fun q : AppCyl => mixedK δ L θ q.2 / (8 * Real.pi * θ) :=
        funext (mixedDensity_eq_mixedK δ L θ)
      rw [hfun]
      exact ((mixedK_contDiff δ L θ).continuous.comp continuous_snd).div_const _
    have hmeas : Measurable (fun x : AppCyl => ENNReal.ofReal (mixedDensity δ L θ x)) :=
      ENNReal.continuous_ofReal.measurable.comp hdens_cont.measurable
    have hlt : ∀ᵐ x ∂(shrinkingCylVolume θ hθ), ENNReal.ofReal (mixedDensity δ L θ x) < ⊤ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    have hpt : ∀ q : AppCyl,
        (ENNReal.ofReal (mixedDensity δ L θ q)).toReal • φ q.2 =
          (mixedK δ L θ q.2 * φ q.2) / (8 * Real.pi * θ) := by
      intro q
      rw [ENNReal.toReal_ofReal (mixedDensity_pos δ L hδ hθ q).le,
        mixedDensity_eq_mixedK, smul_eq_mul]
      ring
    simp_rw [hpt]
    rw [shrinkingCyl_integral_axial θ hθ (fun y => (mixedK δ L θ y * φ y) / (8 * Real.pi * θ)),
      integral_div, mul_div_cancel₀ _ (by positivity : 8 * Real.pi * θ ≠ 0)]
    have hterm_int : ∀ i : Fin 3,
        Integrable (fun y : ℝ => mixedWeights δ L i * (mixedG θ (y - mixedCenters L i) * φ y))
          volume := by
      intro i
      refine Integrable.mono' ((integrable_mixedG_shift hθ (mixedCenters L i)).const_mul
          (|mixedWeights δ L i| * B)) ?_ ?_
      · exact (continuous_const.mul (((mixedG_contDiff θ).continuous.comp
          (continuous_id.sub continuous_const)).mul hφ_cont)).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (mixedG_pos hθ (y - mixedCenters L i)).le]
        calc |mixedWeights δ L i| * (mixedG θ (y - mixedCenters L i) * |φ y|)
            ≤ |mixedWeights δ L i| * (mixedG θ (y - mixedCenters L i) * B) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hφ_bdd y) (mixedG_pos hθ _).le) (abs_nonneg _)
          _ = |mixedWeights δ L i| * B * mixedG θ (y - mixedCenters L i) := by ring
    have hsum_eq : (fun y : ℝ => mixedK δ L θ y * φ y) =
        fun y : ℝ => ∑ i : Fin 3, mixedWeights δ L i * (mixedG θ (y - mixedCenters L i) * φ y) := by
      funext y
      unfold mixedK
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_eq, integral_finsetSum Finset.univ fun i _ => hterm_int i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  refine (tendsto_congr' h_eq).mpr ?_
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  refine Tendsto.const_mul _ ?_
  let z := mixedCenters L i
  have hchange : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      (∫ x : ℝ, mixedG θ (x - z) * φ x) =
        ∫ y : ℝ, mixedG 1 y * φ (z + Real.sqrt θ * y) := by
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    have hs_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
    have h1 : (∫ x : ℝ, mixedG θ (x - z) * φ x) =
        ∫ u : ℝ, mixedG θ u * φ (z + u) := by
      have h := MeasureTheory.integral_add_left_eq_self (G := ℝ) (μ := (volume : Measure ℝ))
        (fun u : ℝ => mixedG θ u * φ (z + u)) (-z)
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [sub_eq_add_neg, add_comm x (-z), add_neg_cancel_left]
    rw [h1]
    have h2 := congrArg (Real.sqrt θ * ·) (MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ => mixedG θ u * φ (z + u)) (Real.sqrt θ))
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos), ← mul_assoc,
      mul_inv_cancel₀ hs_pos.ne', one_mul] at h2
    rw [← h2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hG_eq : Real.sqrt θ * mixedG θ (Real.sqrt θ * y) = mixedG 1 y := by
      unfold mixedG
      have hsq : -((Real.sqrt θ * y) ^ 2) / (4 * θ) = -(y ^ 2) / (4 * 1) := by
        rw [mul_pow, Real.sq_sqrt hθ.le]
        field_simp [hθ.ne']
      have hrp : Real.sqrt θ * (4 * Real.pi * θ) ^ (-(1 : ℝ) / 2) =
          (4 * Real.pi * 1) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (by positivity),
          Real.rpow_neg (by positivity), mul_one,
          Real.mul_rpow (by positivity) hθ.le]
        have htp : θ ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
        field_simp [htp]
      rw [hsq, ← mul_assoc, hrp]
    calc Real.sqrt θ * (mixedG θ (Real.sqrt θ * y) * φ (z + Real.sqrt θ * y))
        = (Real.sqrt θ * mixedG θ (Real.sqrt θ * y)) * φ (z + Real.sqrt θ * y) := by ring
      _ = mixedG 1 y * φ (z + Real.sqrt θ * y) := by rw [hG_eq]
  refine (tendsto_congr' hchange).mpr ?_
  have htarget : φ z = ∫ y : ℝ, mixedG 1 y * φ z := by
    rw [integral_mul_const, show (fun y : ℝ => mixedG 1 y) =
      fun y : ℝ => mixedG 1 (y - 0) from by funext y; simp,
      integral_mixedG_shift (by norm_num : (0 : ℝ) < 1) 0, one_mul]
  rw [htarget]
  refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ => mixedG 1 y * B) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with θ _
    exact (((mixedG_contDiff 1).continuous).mul (hφ_cont.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with θ _
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mixedG_pos (by norm_num) y).le]
    exact mul_le_mul_of_nonneg_left (hφ_bdd _) (mixedG_pos (by norm_num) y).le
  · exact (integrable_mixedG_shift (by norm_num : (0 : ℝ) < 1) 0 |>.congr
      (Eventually.of_forall fun y => by simp)).mul_const B
  · refine Eventually.of_forall fun y => ?_
    have hsqrt : Tendsto (fun θ : ℝ => z + Real.sqrt θ * y) (𝓝[>] 0) (𝓝 (z + 0 * y)) := by
      have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [Real.sqrt_zero] at hs
      exact tendsto_const_nhds.add (hs.mul_const y)
    rw [zero_mul, add_zero] at hsqrt
    exact tendsto_const_nhds.mul (hφ_cont.continuousAt.tendsto.comp hsqrt)

/-! ### The full `prop:mixed-kernel`: slab-smooth obstruction and remaining clauses -/

/-- Gradient of eventually equal functions on the cylinder. -/
lemma gradFun_congr_cyl {f f' : AppCyl → ℝ} {q : AppCyl} (h : f =ᶠ[𝓝 q] f') :
    DifferentialGeometry.Geometry.Operator.gradFun
        (I := SpatialNeckCylinderModel) appCylMetric f q =
      DifferentialGeometry.Geometry.Operator.gradFun
        (I := SpatialNeckCylinderModel) appCylMetric f' q := by
  have hq : f q = f' q := h.eq_of_nhds
  simp only [DifferentialGeometry.Geometry.Operator.gradFun_def, h.mfderiv_eq]
  rw [hq]
  rfl

/-- Hessian tensor of eventually equal functions on the cylinder. -/
lemma hessianTensorAt_congr_cyl {f f' : AppCyl → ℝ} {q : AppCyl} (h : f =ᶠ[𝓝 q] f') :
    hessianTensorAt (I := SpatialNeckCylinderModel) (M := AppCyl) appCylMetric f q =
      hessianTensorAt (I := SpatialNeckCylinderModel) (M := AppCyl) appCylMetric f' q := by
  unfold hessianTensorAt
  rw [DifferentialGeometry.Geometry.Connection.abstractHessian_congr_of_eventuallyEq
    (I := SpatialNeckCylinderModel) appCylMetric h]

/-- The squared Hessian norm is unchanged by replacing a function by an eventually equal one. -/
lemma cylHessianNormSq_congr {f f' : AppCyl → ℝ} {q : AppCyl} (h : f =ᶠ[𝓝 q] f') :
    cylHessianNormSq f q = cylHessianNormSq f' q := by
  unfold cylHessianNormSq
  rw [hessianTensorAt_congr_cyl h]

/-- A smooth cutoff equal to `1` on an open neighbourhood of `[0,L]` and supported in
`(-1, L+1)`, for `L ≥ 0`. -/
lemma exists_slabCutoff (L : ℝ) (hL : 0 ≤ L) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∈ Set.Ioo (-(1 / 2) : ℝ) (L + 1 / 2), χ x = 1) ∧
      (∀ x, χ x ≠ 0 → x ∈ Set.Ioo (-1 : ℝ) (L + 1)) := by
  let b : ContDiffBump (L / 2) :=
    { rIn := L / 2 + 1 / 2
      rOut := L / 2 + 1
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨b, b.contDiff, ?_, ?_⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hrIn : b.rIn = L / 2 + 1 / 2 := rfl
    rw [hrIn]
    constructor <;> linarith [hx.1, hx.2]
  · intro x hx
    have hmem : x ∈ Function.support b := hx
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    have hrOut : b.rOut = L / 2 + 1 := rfl
    rw [hrOut] at hmem
    constructor <;> linarith [hmem.1, hmem.2]

/-- The cutoff extension of a slab function to the whole cylinder. -/
noncomputable def mixedSlabExtension (L : ℝ) (χ : ℝ → ℝ)
    (u : ℝ → ℝ → SpatialNeckSphere → ℝ) : AppCyl → ℝ :=
  fun q => χ q.2 * u L q.2 q.1

/-- The cutoff extension of a slab-smooth function is smooth on the whole cylinder. -/
lemma contMDiff_mixedSlabExtension {L : ℝ} {χ : ℝ → ℝ}
    {u : ℝ → ℝ → SpatialNeckSphere → ℝ}
    (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, χ x ≠ 0 → x ∈ Set.Ioo (-1 : ℝ) (L + 1))
    (hu : mixedSlabSmooth L u) :
    ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ (mixedSlabExtension L χ u) := by
  intro q
  by_cases hq : q.2 ∈ Set.Ioo (-2 : ℝ) (L + 2)
  · have hq_mem : q ∈ mixedSlab L := ⟨Set.mem_univ _, hq⟩
    have hopen : mixedSlab L ∈ 𝓝 q :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds hq_mem
    have hu_at : ContMDiffAt SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞
        (fun q : AppCyl => u L q.2 q.1) q :=
      (hu q hq_mem).contMDiffAt hopen
    have hχ_at : ContMDiffAt SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞
        (fun q : AppCyl => χ q.2) q :=
      (hχ.contMDiff.comp contMDiff_snd).contMDiffAt
    exact hχ_at.mul hu_at
  · have hq2out : q.2 ≤ -2 ∨ L + 2 ≤ q.2 := by
      rcases le_or_gt q.2 (-2) with h | h
      · exact Or.inl h
      · right
        by_contra hle
        exact hq ⟨h, lt_of_not_ge hle⟩
    have hnhds : {q' : AppCyl | q'.2 ∈ Set.Ioo (q.2 - 1) (q.2 + 1)} ∈ 𝓝 q :=
      continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (show q.2 ∈ Set.Ioo (q.2 - 1) (q.2 + 1) by
          constructor <;> linarith))
    have hzero : (fun q' : AppCyl => mixedSlabExtension L χ u q') =ᶠ[𝓝 q] 0 := by
      filter_upwards [hnhds] with q' hq'
      unfold mixedSlabExtension
      have hχ0 : χ q'.2 = 0 := by
        by_contra hne
        have hmem := hsupp q'.2 hne
        rcases hq2out with hout | hout
        · linarith [hmem.1, hq'.2]
        · linarith [hmem.2, hq'.1]
      rw [hχ0, zero_mul]
      rfl
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero

/-- On the open slab `S² × (-1/2, L+1/2)` the cutoff extension equals the slab function. -/
lemma mixedSlabExtension_eq {L : ℝ} {χ : ℝ → ℝ}
    {u : ℝ → ℝ → SpatialNeckSphere → ℝ}
    (hχ1 : ∀ x ∈ Set.Ioo (-(1 / 2) : ℝ) (L + 1 / 2), χ x = 1)
    {q : AppCyl} (hq : q.2 ∈ Set.Ioo (-(1 / 2) : ℝ) (L + 1 / 2)) :
    mixedSlabExtension L χ u q = u L q.2 q.1 := by
  unfold mixedSlabExtension
  rw [hχ1 q.2 hq, one_mul]

/-- The splitting lower bound for functions smooth only on the slab. -/
theorem mixed_splitting_lower_bound_slab {δ L eL : ℝ} (hδ : 0 < δ) (hL : 1 ≤ L)
    (heL_le : eL ≤ 1 / 40) {u : ℝ → ℝ → SpatialNeckSphere → ℝ}
    (hu : mixedSlabSmooth L u) (hsplit : mixedSplittingInequality δ L eL u) :
    (1 / 48 : ℝ) * (L⁻¹ * Real.exp (-(δ * L ^ 2))) ≤ eL := by
  obtain ⟨χ, hχ, hχ1, hsupp⟩ := exists_slabCutoff L (by linarith)
  let U : AppCyl → ℝ := mixedSlabExtension L χ u
  have hU : ContMDiff SpatialNeckCylinderModel 𝓘(ℝ, ℝ) ∞ U :=
    contMDiff_mixedSlabExtension hχ hsupp hu
  have hsplitU : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ p : SpatialNeckSphere,
      |appCylMetric.inner (p, x)
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := SpatialNeckCylinderModel) appCylMetric U (p, x))
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := SpatialNeckCylinderModel) appCylMetric U (p, x)) - 1| +
        Real.sqrt (cylHessianNormSq U (p, x)) +
        |2 * appCylMetric.inner (p, x)
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := SpatialNeckCylinderModel) appCylMetric
              (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q)) (p, x))
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := SpatialNeckCylinderModel) appCylMetric U (p, x)) - U (p, x)| ≤ eL := by
    intro x hx p
    have hx' : x ∈ Set.Ioo (-(1 / 2) : ℝ) (L + 1 / 2) := by
      constructor <;> linarith [hx.1, hx.2]
    have hnhds : {q : AppCyl | q.2 ∈ Set.Ioo (-(1 / 2) : ℝ) (L + 1 / 2)} ∈ 𝓝 (p, x) :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx')
    have hev : U =ᶠ[𝓝 (p, x)] (fun q : AppCyl => u L q.2 q.1) := by
      filter_upwards [hnhds] with q hq
      exact mixedSlabExtension_eq hχ1 hq
    have hgrad := gradFun_congr_cyl (f := U) (f' := fun q : AppCyl => u L q.2 q.1) hev
    have hhess := cylHessianNormSq_congr (f := U) (f' := fun q : AppCyl => u L q.2 q.1) hev
    have hval : U (p, x) = u L x p := mixedSlabExtension_eq hχ1 hx'
    calc |appCylMetric.inner (p, x)
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := SpatialNeckCylinderModel) appCylMetric U (p, x))
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := SpatialNeckCylinderModel) appCylMetric U (p, x)) - 1| +
        Real.sqrt (cylHessianNormSq U (p, x)) +
        |2 * appCylMetric.inner (p, x)
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := SpatialNeckCylinderModel) appCylMetric
              (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q)) (p, x))
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := SpatialNeckCylinderModel) appCylMetric U (p, x)) - U (p, x)|
        = |appCylMetric.inner (p, x)
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := SpatialNeckCylinderModel) appCylMetric
              (fun q : AppCyl => u L q.2 q.1) (p, x))
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := SpatialNeckCylinderModel) appCylMetric
              (fun q : AppCyl => u L q.2 q.1) (p, x)) - 1| +
          Real.sqrt (cylHessianNormSq (fun q : AppCyl => u L q.2 q.1) (p, x)) +
          |2 * appCylMetric.inner (p, x)
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := SpatialNeckCylinderModel) appCylMetric
                (fun q : AppCyl => -Real.log (mixedDensity δ L 1 q)) (p, x))
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := SpatialNeckCylinderModel) appCylMetric
                (fun q : AppCyl => u L q.2 q.1) (p, x)) - u L x p| := by
          rw [hgrad, hhess, hval]
      _ ≤ eL := by
          simpa only [mixedSplittingInequality] using hsplit x hx p
  exact mixed_splitting_lower_bound hδ hL heL_le hU hsplitU

/-- The mixed density is jointly smooth in `(θ, x)` for `θ > 0`, at every spherical
coordinate `p` (it is independent of `p`). -/
lemma mixedDensity_contDiffOn (δ L : ℝ) (p : SpatialNeckSphere) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => mixedDensity δ L z.1 (p, z.2))
      (Set.Ioi 0 ×ˢ Set.univ) := by
  intro z hz
  have hz1 : 0 < z.1 := hz.1
  have hnhds : Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 z :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds hz
  exact (contDiffWithinAt_iff_contDiffAt hnhds).mpr (by
    dsimp only [mixedDensity]
    fun_prop (disch := positivity))

/-- Unconditional proof of `prop:mixed-kernel` (`PropMixedKernelStatement`), including the
conjugate heat PDE, positivity and unit mass, reflection symmetry, terminal weak convergence,
positive terminal variance and the slab-smooth non-splitting obstruction. -/
theorem prop_mixed_kernel : PropMixedKernelStatement := by
  intro δ hδ hδ32
  refine ⟨1, zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact mixedDissipation_le hδ hL
  · intro L p
    exact mixedDensity_contDiffOn δ L p
  · intro L θ hθ q
    exact mixedDensity_conj_heat_eq hδ L hθ q
  · intro L θ hθ q
    exact mixedDensity_pos δ L hδ hθ q
  · intro L θ hθ
    exact mixedMeasure_univ hδ L hθ
  · intro L θ q
    exact mixedDensity_reflection δ L θ q
  · intro L φ B hφ hbdd
    exact mixedMeasure_terminal_weak_conv hδ L φ hφ hbdd
  · intro L hL
    rw [Fin.sum_univ_three]
    have hp : 0 < Real.exp (-(1 / 4 + δ) * L ^ 2) := Real.exp_pos _
    have hsq : 0 < L ^ 2 := by positivity
    simp only [mixedWeights, mixedCenters]
    nlinarith [mul_pos hp hsq]
  · intro e he
    have he_small : ∀ᶠ L in atTop, e L ≤ 1 / 40 := by
      have h_ev1 : ∀ᶠ L in atTop,
          |e L / (L⁻¹ * Real.exp (-(δ * L ^ 2)))| ≤ 1 / 40 :=
        he.eventually (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 40)) |>.mono
          fun _ h => by rwa [Real.dist_eq, sub_zero] at h
      filter_upwards [h_ev1, eventually_ge_atTop (1 : ℝ)] with L h1 hL1
      have hw_pos : 0 < L⁻¹ * Real.exp (-(δ * L ^ 2)) := by positivity
      have hw_le1 : L⁻¹ * Real.exp (-(δ * L ^ 2)) ≤ 1 := by
        have hL_inv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
        have hexp : Real.exp (-(δ * L ^ 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [sq_nonneg L]
        nlinarith [hL_inv, hexp, Real.exp_pos (-(δ * L ^ 2))]
      have he_le : |e L| ≤ (1 / 40 : ℝ) * (L⁻¹ * Real.exp (-(δ * L ^ 2))) := by
        rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos] at h1
        exact h1
      calc e L ≤ |e L| := le_abs_self _
        _ ≤ (1 / 40 : ℝ) * (L⁻¹ * Real.exp (-(δ * L ^ 2))) := he_le
        _ ≤ (1 / 40 : ℝ) * 1 := mul_le_mul_of_nonneg_left hw_le1 (by norm_num)
        _ = 1 / 40 := by ring
    have he_lt : ∀ᶠ L in atTop, e L < (1 / 48 : ℝ) * (L⁻¹ * Real.exp (-(δ * L ^ 2))) := by
      have h_ev2 : ∀ᶠ L in atTop,
          |e L / (L⁻¹ * Real.exp (-(δ * L ^ 2)))| < 1 / 48 :=
        he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 48)) |>.mono
          fun _ h => by rwa [Real.dist_eq, sub_zero] at h
      filter_upwards [h_ev2, eventually_ge_atTop (1 : ℝ)] with L h2 hL1
      have hw_pos : 0 < L⁻¹ * Real.exp (-(δ * L ^ 2)) := by positivity
      rw [abs_div, abs_of_pos hw_pos, div_lt_iff₀ hw_pos] at h2
      exact (le_abs_self _).trans_lt h2
    filter_upwards [eventually_ge_atTop (1 : ℝ), he_small, he_lt] with L hL1 h_sm h_lt
    intro u hu hsplit
    have hlow := mixed_splitting_lower_bound_slab hδ hL1 h_sm hu hsplit
    linarith


end GenericTypeI
