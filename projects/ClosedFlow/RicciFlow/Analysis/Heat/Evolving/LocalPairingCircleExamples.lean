/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalPairingExamples
import DifferentialGeometry.Geometry.Operator.Restriction

/-!
# The local pairing lemma on a non-compact manifold with a non-zero subsolution

A further instance of `RicciFlow.Analysis.Heat.Evolving.LocalPairing`, adopted from the reviewer
consumer `RPairCircle.lean` of the review R-PAIR of IC-26
(the project notes).

`LocalPairingExamples` discharges the hypotheses of the smooth pairing lemma P
(`antitoneOn_integral_mul_of_heatOperator_nonpos`) on the non-compact flat plane only with
`u = 0`. Here `u` is non-zero:
* On the static flat circle `(ℝ/ℤ, dθ²)` (`AddCircle.flatMetric`),
  `u(t, θ) = e^{-32π² t} h(θ)` with `h(θ) = expNegInvGlue (cos 2πθ)`, which is smooth, `≥ 0` and
  vanishes where `cos 2πθ ≤ 0`. It is a heat subsolution, `□ u ≤ 0`
  (`heatOperator_circleBump_nonpos`): where `cos 2πθ > 0`, `h(θ) = exp(-1/cos 2πθ)` and
  `h'' + 32π² h ≥ 0` (`expInvCosDeriv2_add_nonneg`, explicit second derivative); where `u = 0`,
  `u` has a local minimum, so `Δu ≤ 0` (DifferentialGeometry's `laplacian_le_of_isLocalMin_sub`).
* On the punctured circle `U = S¹ ∖ {1/2}` (an open subset with the restricted flat metric; not
  compact, `not_compactSpace_puncturedCircle`), the restriction of `u` is supported in the compact
  set `{cos 2πθ ≥ 0}` (`isCompact_puncturedSupport`) and is non-zero (`puncturedBump_pos`).
  `puncturedCircle_antitoneOn` applies P with `v = 1` and every hypothesis discharged, so the
  compact-support hypothesis of P is used genuinely.
-/

open Set Filter MeasureTheory Real
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature hiding heatOperator
open DifferentialGeometry.Geometry.Connection
  (LeviCivita leviCivitaConnectionOfMetric_isMetricCompatible)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (heatOperator)
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.Evolving.LocalPairingExamples (isConjugateHeatOn_one)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.Evolving.LocalPairingCircleExamples

/-! ### The profile `exp(-1/cos 2πy)` and its derivatives -/

/-- The derivative of `y ↦ cos 2πy`. -/
theorem hasDerivAt_cos_two_pi_mul (x : ℝ) :
    HasDerivAt (fun y => cos (2 * π * y)) (-(2 * π) * sin (2 * π * x)) x := by
  have := ((hasDerivAt_id' x).const_mul (2 * π)).cos
  convert this using 1
  ring

/-- The derivative of `y ↦ sin 2πy`. -/
theorem hasDerivAt_sin_two_pi_mul (x : ℝ) :
    HasDerivAt (fun y => sin (2 * π * y)) (2 * π * cos (2 * π * x)) x := by
  have := ((hasDerivAt_id' x).const_mul (2 * π)).sin
  convert this using 1
  ring

/-- `G(y) = exp(-1/cos 2πy)`. -/
def expInvCos (y : ℝ) : ℝ := exp (-(cos (2 * π * y))⁻¹)

/-- The first derivative of `expInvCos` where `cos 2πy ≠ 0`. -/
def expInvCosDeriv (y : ℝ) : ℝ :=
  expInvCos y * (-(2 * π) * sin (2 * π * y)) / cos (2 * π * y) ^ 2

/-- The second derivative of `expInvCos` where `cos 2πy ≠ 0`:
`G'' = G · 4π² (sin² 2πy (1 - 2 cos 2πy) - cos³ 2πy) / cos⁴ 2πy`. -/
def expInvCosDeriv2 (y : ℝ) : ℝ :=
  expInvCos y * (4 * π ^ 2) *
      (sin (2 * π * y) ^ 2 * (1 - 2 * cos (2 * π * y)) - cos (2 * π * y) ^ 3) /
    cos (2 * π * y) ^ 4

/-- `expInvCosDeriv` is the derivative of `expInvCos` where `cos 2πx ≠ 0`. -/
theorem hasDerivAt_expInvCos {x : ℝ} (hx : cos (2 * π * x) ≠ 0) :
    HasDerivAt expInvCos (expInvCosDeriv x) x := by
  have h := (((hasDerivAt_cos_two_pi_mul x).inv hx).neg).exp
  convert h using 1
  · funext y
    rfl
  · rw [expInvCosDeriv]
    change _ = expInvCos x * _
    ring

/-- `expInvCosDeriv2` is the derivative of `expInvCosDeriv` where `cos 2πx ≠ 0`. -/
theorem hasDerivAt_expInvCosDeriv {x : ℝ} (hx : cos (2 * π * x) ≠ 0) :
    HasDerivAt expInvCosDeriv (expInvCosDeriv2 x) x := by
  have hG := hasDerivAt_expInvCos hx
  have hN := hG.mul ((hasDerivAt_sin_two_pi_mul x).const_mul (-(2 * π)))
  have hD := (hasDerivAt_cos_two_pi_mul x).pow 2
  have h := hN.div hD (pow_ne_zero 2 hx)
  have hfun : expInvCosDeriv =
      fun y => expInvCos y * (-(2 * π) * sin (2 * π * y)) / cos (2 * π * y) ^ 2 := rfl
  rw [hfun]
  simp only [Pi.mul_apply, Pi.pow_apply] at h
  convert h using 1
  simp only [expInvCosDeriv2, expInvCosDeriv]
  generalize expInvCos x = g
  generalize sin (2 * π * x) = s
  generalize cos (2 * π * x) = c at hx ⊢
  field_simp
  ring

/-- **`G'' + 32π² G ≥ 0` where `cos 2πx > 0`**: with `c = cos 2πx ∈ (0, 1]`, this is
`1 - 2c - c² + c³ + 8c⁴ ≥ 0`. -/
theorem expInvCosDeriv2_add_nonneg {x : ℝ} (hx : 0 < cos (2 * π * x)) :
    0 ≤ expInvCosDeriv2 x + 32 * π ^ 2 * expInvCos x := by
  have hG : 0 < expInvCos x := exp_pos _
  have hsc : sin (2 * π * x) ^ 2 = 1 - cos (2 * π * x) ^ 2 := sin_sq _
  have hc1 : cos (2 * π * x) ≤ 1 := cos_le_one _
  simp only [expInvCosDeriv2]
  rw [hsc]
  generalize expInvCos x = g at hG ⊢
  generalize cos (2 * π * x) = c at hx hc1 ⊢
  have key : g * (4 * π ^ 2) * ((1 - c ^ 2) * (1 - 2 * c) - c ^ 3) / c ^ 4 + 32 * π ^ 2 * g =
      g * (4 * π ^ 2) * (((1 - c ^ 2) * (1 - 2 * c) - c ^ 3) + 8 * c ^ 4) / c ^ 4 := by
    have hc0 : c ≠ 0 := hx.ne'
    field_simp
    ring
  rw [key]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (by positivity)
  nlinarith [sq_nonneg (c ^ 2 + c / 16 - 1 / 3), sq_nonneg (c - 2 / 5), mul_pos hx hx]

/-! ### The profile `h(x) = expNegInvGlue (cos 2πx)` -/

/-- `h(x) = expNegInvGlue (cos 2πx)`: smooth, `≥ 0`, vanishing where `cos 2πx ≤ 0`. -/
def bumpProfile (x : ℝ) : ℝ := expNegInvGlue (cos (2 * π * x))

/-- The profile `h` is smooth. -/
theorem contDiff_bumpProfile : ContDiff ℝ ∞ bumpProfile :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- The profile `h` has period `1`. -/
theorem bumpProfile_periodic : Function.Periodic bumpProfile 1 := by
  intro x
  simp only [bumpProfile, mul_add, mul_one, cos_add_two_pi]

/-- `cos 2πx` has period `1`. -/
theorem cos_two_pi_mul_periodic : Function.Periodic (fun x : ℝ => cos (2 * π * x)) 1 := by
  intro x
  simp only [mul_add, mul_one, cos_add_two_pi]

/-- The set where `cos 2πy > 0` is open. -/
theorem isOpen_cos_two_pi_mul_pos : IsOpen {y : ℝ | 0 < cos (2 * π * y)} :=
  isOpen_lt continuous_const (continuous_cos.comp (continuous_const.mul continuous_id))

/-- Where `cos 2πx > 0`, the profile `h` is `exp(-1/cos 2πy)` near `x`. -/
theorem bumpProfile_eventuallyEq_expInvCos {x : ℝ} (hx : 0 < cos (2 * π * x)) :
    bumpProfile =ᶠ[𝓝 x] expInvCos := by
  filter_upwards [isOpen_cos_two_pi_mul_pos.mem_nhds hx] with y hy
  simp only [bumpProfile, expInvCos, expNegInvGlue, not_le.mpr hy, ↓reduceIte]

/-- Where `cos 2πx > 0`, `h''(x) = G''(x)`. -/
theorem deriv_deriv_bumpProfile {x : ℝ} (hx : 0 < cos (2 * π * x)) :
    deriv (deriv bumpProfile) x = expInvCosDeriv2 x := by
  have h1 : deriv bumpProfile =ᶠ[𝓝 x] expInvCosDeriv := by
    filter_upwards [isOpen_cos_two_pi_mul_pos.mem_nhds hx,
      (bumpProfile_eventuallyEq_expInvCos hx).eventuallyEq_nhds] with y hy hyG
    rw [hyG.deriv_eq]
    exact (hasDerivAt_expInvCos (ne_of_gt hy)).deriv
  rw [h1.deriv_eq]
  exact (hasDerivAt_expInvCosDeriv (ne_of_gt hx)).deriv

/-! ### The circle -/

/-- The lift of the profile `h` to the circle `ℝ/ℤ`. -/
def circleBumpProfile (z : AddCircle (1 : ℝ)) : ℝ := bumpProfile_periodic.lift z

/-- The lift of `cos 2πx` to the circle `ℝ/ℤ`. -/
def cosCircle (z : AddCircle (1 : ℝ)) : ℝ := cos_two_pi_mul_periodic.lift z

/-- The lifted profile is smooth on the circle. -/
theorem contMDiff_circleBumpProfile : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ circleBumpProfile :=
  AddCircle.contMDiff_periodic_lift contDiff_bumpProfile bumpProfile_periodic

/-- The lift of `cos 2πx` is continuous. -/
theorem continuous_cosCircle : Continuous cosCircle :=
  (AddCircle.contMDiff_periodic_lift
    (contDiff_cos.comp (contDiff_const.mul contDiff_id)) cos_two_pi_mul_periodic).continuous

/-- The lifted profile is nonnegative. -/
theorem circleBumpProfile_nonneg (z : AddCircle (1 : ℝ)) : 0 ≤ circleBumpProfile z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact expNegInvGlue.nonneg _

/-- The lifted profile vanishes where `cos 2πx ≤ 0`. -/
theorem circleBumpProfile_eq_zero {z : AddCircle (1 : ℝ)} (hz : cosCircle z ≤ 0) :
    circleBumpProfile z = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact expNegInvGlue.zero_of_nonpos hz

/-- The decay rate `λ = 32π²`. -/
def decayRate : ℝ := 32 * π ^ 2

/-- `u(t, z) = e^{-λ t} h(z)` on the circle. -/
def circleBump (t : ℝ) (z : AddCircle (1 : ℝ)) : ℝ := exp (-decayRate * t) * circleBumpProfile z

/-- `u` is jointly smooth. -/
theorem contMDiff_circleBump :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × AddCircle (1 : ℝ) => circleBump p.1 p.2) :=
  ((contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst).mul
    (contMDiff_circleBumpProfile.comp contMDiff_snd)

/-- Every time slice of `u` is smooth. -/
theorem contMDiff_circleBump_slice (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (circleBump t) :=
  contMDiff_const.mul contMDiff_circleBumpProfile

/-- The time derivative of `u` is `-λ u`. -/
theorem hasDerivAt_circleBump_time (t : ℝ) (z : AddCircle (1 : ℝ)) :
    HasDerivAt (fun s => circleBump s z) (-decayRate * circleBump t z) t := by
  have := (((hasDerivAt_id' t).const_mul (-decayRate)).exp).mul_const (circleBumpProfile z)
  convert this using 1
  · funext s
    rfl
  · rw [show circleBump t z = exp (-decayRate * t) * circleBumpProfile z from rfl]
    ring

/-- **`□ u ≤ 0` on the circle.** -/
theorem heatOperator_circleBump_nonpos (t : ℝ) (z : AddCircle (1 : ℝ)) :
    heatOperator (fun _ => AddCircle.flatMetric) circleBump t z ≤ 0 := by
  have he := exp_pos (-decayRate * t)
  unfold DifferentialGeometry.Analysis.Parabolic.heatOperator
  rw [(hasDerivAt_circleBump_time t z).deriv]
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rcases lt_or_ge 0 (cos (2 * π * x)) with hx | hx
  · rw [AddCircle.laplacian_flatMetric_coe ((contMDiff_circleBump_slice t).of_le (by simp))]
    have hfun : (fun s : ℝ => circleBump t (s : AddCircle (1 : ℝ))) =
        fun s => exp (-decayRate * t) * bumpProfile s := rfl
    rw [hfun, deriv_const_mul_field', deriv_const_mul_field']
    change -decayRate * circleBump t (x : AddCircle (1 : ℝ)) -
      exp (-decayRate * t) * deriv (deriv bumpProfile) x ≤ 0
    rw [deriv_deriv_bumpProfile hx]
    have hG : circleBump t (x : AddCircle (1 : ℝ)) = exp (-decayRate * t) * expInvCos x := by
      change exp (-decayRate * t) * bumpProfile x = _
      rw [(bumpProfile_eventuallyEq_expInvCos hx).eq_of_nhds]
    rw [hG]
    have h2 := expInvCosDeriv2_add_nonneg hx
    unfold decayRate at *
    nlinarith
  · have h0 : circleBump t (x : AddCircle (1 : ℝ)) = 0 := by
      rw [circleBump,
        circleBumpProfile_eq_zero (show cosCircle (x : AddCircle (1 : ℝ)) ≤ 0 from hx), mul_zero]
    have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
        (I := 𝓘(ℝ, ℝ)) (LeviCivita AddCircle.flatMetric) AddCircle.flatMetric := by
      simpa only [LeviCivita] using leviCivitaConnectionOfMetric_isMetricCompatible
        AddCircle.flatMetric
    have hmin : IsLocalMin (fun y => circleBump t y - (fun _ => (0 : ℝ)) y)
        (x : AddCircle (1 : ℝ)) := Filter.Eventually.of_forall fun y => by
      simp only [h0, sub_zero]
      exact mul_nonneg he.le (circleBumpProfile_nonneg y)
    have hlap := laplacian_le_of_isLocalMin_sub (LeviCivita AddCircle.flatMetric)
      AddCircle.flatMetric hmc (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ)))
      ((contMDiff_circleBump_slice t).contMDiffAt.of_le (by simp)) contMDiffAt_const hmin
    rw [laplacian_const] at hlap
    rw [h0]
    linarith

/-! ### The punctured circle `U = S¹ ∖ {1/2}` (non-compact) -/

/-- The punctured circle `S¹ ∖ {1/2}`, an open subset of `ℝ/ℤ`. -/
def puncturedCircle : TopologicalSpace.Opens (AddCircle (1 : ℝ)) :=
  ⟨{((1 / 2 : ℝ) : AddCircle (1 : ℝ))}ᶜ, isClosed_singleton.isOpen_compl⟩

instance : SigmaCompactSpace puncturedCircle := by
  have : LocallyCompactSpace puncturedCircle := puncturedCircle.isOpen.locallyCompactSpace
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- The restricted flat metric on the punctured circle, static. -/
abbrev puncturedMetric : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) puncturedCircle :=
  fun _ => AddCircle.flatMetric.restrictOpen puncturedCircle

/-- `u` restricted to the punctured circle. -/
def puncturedBump (t : ℝ) (y : puncturedCircle) : ℝ := circleBump t y

/-- The compact support set `{cos 2πy ≥ 0}` in the punctured circle. -/
def puncturedSupport : Set puncturedCircle := {y | 0 ≤ cosCircle y}

/-- `cos 2π · 1/2 = -1`. -/
theorem cosCircle_half : cosCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -1 := by
  change cos (2 * π * (1 / 2)) = -1
  rw [show 2 * π * (1 / 2 : ℝ) = π by ring, cos_pi]

/-- The support set is compact in the punctured circle: it is closed in the circle and avoids
the puncture. -/
theorem isCompact_puncturedSupport : IsCompact puncturedSupport := by
  have hKC : IsCompact {z : AddCircle (1 : ℝ) | 0 ≤ cosCircle z} :=
    (isClosed_le continuous_const continuous_cosCircle).isCompact
  rw [Subtype.isCompact_iff]
  convert hKC using 1
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hz
    refine ⟨⟨z, ?_⟩, hz, rfl⟩
    change z ∉ ({((1 / 2 : ℝ) : AddCircle (1 : ℝ))} : Set _)
    rintro rfl
    have : (0 : ℝ) ≤ cosCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := hz
    rw [cosCircle_half] at this
    norm_num at this

/-- The restricted `u` vanishes off the support set. -/
theorem puncturedBump_eq_zero (t : ℝ) {y : puncturedCircle} (hy : y ∉ puncturedSupport) :
    puncturedBump t y = 0 := by
  have : cosCircle y ≤ 0 := (not_le.mp hy).le
  rw [puncturedBump, circleBump, circleBumpProfile_eq_zero this, mul_zero]

/-- The restricted `u` is jointly smooth. -/
theorem contMDiff_puncturedBump :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × puncturedCircle => puncturedBump p.1 p.2) :=
  contMDiff_circleBump.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))

/-- Every time slice of the restricted `u` is smooth. -/
theorem contMDiff_puncturedBump_slice (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (puncturedBump t) :=
  (contMDiff_circleBump_slice t).comp contMDiff_subtype_val

/-- The heat operator of the restricted `u` for the restricted metric is that of `u`. -/
theorem heatOperator_puncturedBump (t : ℝ) (y : puncturedCircle) :
    heatOperator puncturedMetric puncturedBump t y =
      heatOperator (fun _ => AddCircle.flatMetric) circleBump t y := by
  unfold DifferentialGeometry.Analysis.Parabolic.heatOperator
  congr 1
  exact laplacian_restrictOpen_of_contMDiffAt AddCircle.flatMetric puncturedCircle
    ((contMDiff_circleBump_slice t).contMDiffAt.of_le (by simp))

/-- **The restricted `u` is non-zero**: it is positive at `0 ∈ S¹ ∖ {1/2}`. -/
theorem puncturedBump_pos (t : ℝ) : 0 < puncturedBump t ⟨((0 : ℝ) : AddCircle (1 : ℝ)), by
    change ((0 : ℝ) : AddCircle (1 : ℝ)) ∉ ({((1 / 2 : ℝ) : AddCircle (1 : ℝ))} : Set _)
    rw [mem_singleton_iff, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
    norm_num⟩ := by
  change 0 < exp (-decayRate * t) * expNegInvGlue (cos (2 * π * 0))
  rw [mul_zero, cos_zero]
  exact mul_pos (exp_pos _) (expNegInvGlue.pos_of_pos one_pos)

/-- **The smooth pairing lemma P on a non-compact manifold with a non-zero compactly supported
smooth subsolution.** On the punctured flat circle, with `v = 1`, `t ↦ ∫ u_t v_t dg_t` is
antitone on `[a, b]`; every hypothesis of `antitoneOn_integral_mul_of_heatOperator_nonpos` is
discharged. -/
theorem puncturedCircle_antitoneOn {a b : ℝ} (hab : a ≤ b) :
    AntitoneOn (fun t => ∫ y, puncturedBump t y * (fun _ _ => (1 : ℝ)) t y
      ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ) puncturedCircle (puncturedMetric t)) (Icc a b) :=
  antitoneOn_integral_mul_of_heatOperator_nonpos (g := puncturedMetric) hab
    (metricFamilySmoothOn_stationary _ _) isCompact_puncturedSupport
    (contMDiff_puncturedBump.of_le (by simp)).contMDiffOn
    (fun t _ => contMDiff_puncturedBump_slice t)
    contMDiff_puncturedBump.continuous.continuousOn
    (fun t _ y hy => puncturedBump_eq_zero t hy)
    (fun t _ y => by rw [heatOperator_puncturedBump]; exact heatOperator_circleBump_nonpos t y)
    (isConjugateHeatOn_one _ a b) (fun _ _ _ _ => zero_le_one)

/-- **The punctured circle is not compact**, so the compact-support hypothesis of P is genuinely
used in `puncturedCircle_antitoneOn`. -/
theorem not_compactSpace_puncturedCircle : ¬ CompactSpace puncturedCircle := by
  intro hU
  have hc : IsCompact (puncturedCircle : Set (AddCircle (1 : ℝ))) := by
    have := (isCompact_univ (X := puncturedCircle)).image continuous_subtype_val
    rwa [image_univ, Subtype.range_coe] at this
  have hopen : IsOpen ({((1 / 2 : ℝ) : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) := by
    have := hc.isClosed.isOpen_compl
    simpa [puncturedCircle] using this
  have hpre := hopen.preimage (AddCircle.continuous_mk' (1 : ℝ))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre (1 / 2) rfl
  have hδ : (1 / 2 + min (ε / 2) (1 / 4) : ℝ) ∈ Metric.ball (1 / 2 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have heq := hball hδ
  change ((1 / 2 + min (ε / 2) (1 / 4) : ℝ) : AddCircle (1 : ℝ)) =
    ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) at heq
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)] at heq
  · have : 0 < min (ε / 2) (1 / 4 : ℝ) := by positivity
    linarith
  · constructor
    · positivity
    · have := min_le_right (ε / 2) (1 / 4 : ℝ)
      linarith
  · constructor <;> norm_num

end RicciFlow.Analysis.Heat.Evolving.LocalPairingCircleExamples
