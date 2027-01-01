/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.LichnerowiczSpectral
import DifferentialGeometry.Analysis.Elliptic.HarmonicRigidity
import DifferentialGeometry.Analysis.Heat.Kernel.Semigroup
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import DifferentialGeometry.Geometry.Curvature.RoundSphere
import Mathlib.Analysis.Normed.Module.Connected

/-! # The scalar spectral gap on the three-dimensional cylinder link

The horizontal trace of the translation-invariant Lichnerowicz equation in
Law's Proposition 3.5 evolves by scalar heat flow on the unit round sphere
after logarithmic time change. We use the spectral resolution and closed-manifold
Lichnerowicz eigenvalue estimate in Ziyang Qin's differential geometry library. -/

noncomputable section
open MeasureTheory Manifold
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantLaw

/-- Ambient four-dimensional Euclidean space for the round link. -/
abbrev LinkAmbient := EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
/-- Unit three-sphere, with its standard smooth structure. -/
abbrev RoundLink := Metric.sphere (0 : LinkAmbient) 1
/-- The unit-curvature metric before parabolic rescaling. -/
abbrev roundLinkMetric := roundMetric (E := LinkAmbient) (n := 3)
private abbrev idx := EigenIdx roundLinkMetric
private local instance : MeasurableSpace RoundLink := borel RoundLink
private local instance : BorelSpace RoundLink := ⟨rfl⟩
/-- Riemannian volume of the unit-curvature link. -/
abbrev roundLinkVolume := riemannianVolumeMeasure (I := 𝓡 3) (M := RoundLink) roundLinkMetric
local notation "g₃" => roundLinkMetric
local notation "ν₃" => roundLinkVolume
private abbrev basis := resolventHilbertEigenbasisSigma g₃

/-- Every positive scalar Laplace eigenvalue of the unit round three-sphere is at least three. -/
theorem round_positive_eigenvalue_ge_three (i : idx) (hi : 0 < EigenIdx.lambda i) :
    3 ≤ EigenIdx.lambda i := by
  have h := lichnerowicz_spectral_eigenvalue_ge_dim_mul_curvature_of_closed g₃
    (by simp) (K := 1) zero_lt_one (by
      intro x X
      rw [ricciTensor_roundSphere]
      simp) i hi
  simpa using h

/-- On the orthogonal complement of the zero eigenspace the actual scalar heat
operator on the unit round three-sphere contracts by `exp (-3t)` in L². -/
theorem round_heat_norm_le_of_orthogonal (u : Lp ℝ 2 ν₃)
    (hu : ∀ i : idx, EigenIdx.lambda i = 0 → ⟪basis i, u⟫_ℝ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖heatSemigroup g₃ t u‖ ≤ Real.exp (-3 * t) * ‖u‖ := by
  let S := heatSemigroup g₃ t
  let q := Real.exp (-3 * t)
  have hc (i : idx) :
      ⟪basis i, S u⟫_ℝ = Real.exp (-EigenIdx.lambda i * t) * ⟪basis i, u⟫_ℝ := by
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (heatSemigroup_isSelfAdjoint g₃ ht)) (basis i) u
    change ⟪basis i, S u⟫_ℝ = _
    change ⟪S (basis i), u⟫_ℝ = ⟪basis i, S u⟫_ℝ at hsym
    rw [← hsym]
    change ⟪heatSemigroup g₃ t (resolventEigenbasisSigma g₃ i), u⟫_ℝ = _
    rw [heatSemigroup_apply_basis g₃ ht, real_inner_smul_left]
    rfl
  have hb (i : idx) : ⟪basis i, S u⟫_ℝ ^ 2 ≤ q ^ 2 * ⟪basis i, u⟫_ℝ ^ 2 := by
    rw [hc, mul_pow]
    rcases (lambda_nonneg i).eq_or_lt with h | h
    · rw [hu i h.symm]
      simp
    · have he : Real.exp (-EigenIdx.lambda i * t) ≤ q :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by linarith [round_positive_eigenvalue_ge_three i h]) ht)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (sq_nonneg _)
  have hsum := (summable_basis_coeff_sq g₃ (S u)).tsum_le_tsum hb
    ((summable_basis_coeff_sq g₃ u).mul_left (q ^ 2))
  rw [tsum_mul_left, parseval_norm_sq, parseval_norm_sq] at hsum
  change ‖S u‖ ≤ q * ‖u‖
  have hq : 0 < q := Real.exp_pos _
  nlinarith [mul_nonneg hq.le (norm_nonneg u), sq_nonneg (‖S u‖ - q * ‖u‖)]

/-- The scalar trace estimate for initial data of vanishing spherical mean. -/
theorem round_heat_norm_le_of_integral_zero (u : Lp ℝ 2 ν₃)
    (hu : ∫ x, u x ∂ν₃ = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖heatSemigroup g₃ t u‖ ≤ Real.exp (-3 * t) * ‖u‖ := by
  have : ConnectedSpace RoundLink := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp [LinkAmbient]) 0 zero_le_one)
  apply round_heat_norm_le_of_orthogonal u _ ht
  intro i hi
  obtain ⟨s, hs, he⟩ := laplacianEigenfunction_smooth_representative g₃ i
  change (fun x : RoundLink => (basis i) x) =ᵐ[ν₃] s.toFun at hs
  change laplacianEigenvalueOf i.1.val = 0 at hi
  obtain ⟨c, hc⟩ := exists_eq_const_of_laplacian_eq_zero g₃ ⟨s.toFun, s.smooth⟩
    (fun x => by simpa only [hi, neg_zero, zero_mul] using he x)
  calc
    ⟪basis i, u⟫_ℝ = ∫ x, c * u x ∂ν₃ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      change inner ℝ ((basis i) x) (u x) = _
      rw [hx]
      rw [show s.toFun x = c from hc x, real_inner_comm, RCLike.inner_apply]
      rfl
    _ = 0 := by rw [integral_const_mul, hu, mul_zero]

private theorem scalarHeatFlow_ae_eq (u : Lp ℝ 2 ν₃) {t : ℝ} (ht : 0 < t) :
    scalarHeatFlow g₃ u t =ᵐ[ν₃] heatSemigroup g₃ t u := by
  simpa only [integral_heatKernel_mul_eq_scalarHeatFlow g₃ u ht] using
    integral_heatKernel_mul_ae_eq_heatSemigroup g₃ u ht

private theorem continuous_round_heat (u : Lp ℝ 2 ν₃) {t : ℝ} (ht : 0 < t) :
    Continuous (scalarHeatFlow g₃ u t) :=
  (scalarHeatFlow_slice_contMDiff g₃ u (a := t / 2) (b := t + 1)
    (by linarith) (half_pos ht) (by constructor <;> linarith)).continuous

/-- A single positive smoothing time maps scalar L² data to bounded functions,
with one bound for every point of the round sphere. -/
theorem exists_round_heat_smoothing_constant :
    ∃ C ≥ 0, ∀ (u : Lp ℝ 2 ν₃) (x : RoundLink), |scalarHeatFlow g₃ u 1 x| ≤ C * ‖u‖ := by
  have : IsFiniteMeasure ν₃ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₃
  let K : C(RoundLink × RoundLink, ℝ) := ⟨fun p => heatKernel g₃ 1 p.1 p.2,
    (continuousOn_heatKernel g₃).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨show (0 : ℝ) < 1 by norm_num, Set.mem_univ _⟩)⟩
  let L : C(RoundLink, ℝ) →L[ℝ] Lp ℝ 2 ν₃ := ContinuousMap.toLp 2 ν₃ ℝ
  refine ⟨‖L‖ * ‖K.curry‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun u x => ?_⟩
  have heq : scalarHeatFlow g₃ u 1 x = ⟪L (K.curry x), u⟫_ℝ := by
    rw [← integral_heatKernel_mul_eq_scalarHeatFlow g₃ u zero_lt_one, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(K.curry x).coeFn_toLp (p := 2) (𝕜 := ℝ) ν₃] with y hy
    change _ = inner ℝ (L (K.curry x) y) (u y)
    rw [show L (K.curry x) y = heatKernel g₃ 1 x y from hy]
    exact mul_comm _ _
  rw [heq]
  apply (abs_real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (K.curry.norm_coe_le_norm x) (norm_nonneg L))

/-- Exponential pointwise decay of the scalar trace with its constant mode removed.
The constant is independent of the initial datum, the point and the final time. -/
theorem exists_round_heat_pointwise_decay :
    ∃ C ≥ 0, ∀ (u : Lp ℝ 2 ν₃), (∫ x, u x ∂ν₃) = 0 →
      ∀ (t : ℝ), 1 ≤ t → ∀ x, |scalarHeatFlow g₃ u t x| ≤
        C * Real.exp (-3 * t) * ‖u‖ := by
  obtain ⟨B, hB, hs⟩ := exists_round_heat_smoothing_constant
  refine ⟨B * Real.exp 3, mul_nonneg hB (Real.exp_pos _).le, fun u hu t ht x => ?_⟩
  have h : 0 ≤ t - 1 := by linarith
  have htpos : 0 < t := by linarith
  let v := heatSemigroup g₃ (t-1) u
  have hsem : heatSemigroup g₃ t u = heatSemigroup g₃ 1 v := by
    rw [show t = 1 + (t-1) by ring] at ⊢
    conv_lhs => rw [heatSemigroup_add g₃ zero_le_one h]
    rfl
  have : roundLinkVolume.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g₃
  have hae := ((scalarHeatFlow_ae_eq u htpos).trans (hsem ▸ (scalarHeatFlow_ae_eq v
    zero_lt_one).symm : (heatSemigroup g₃ t u : RoundLink → ℝ) =ᵐ[ν₃]
      scalarHeatFlow g₃ v 1))
  have heq := roundLinkVolume.eq_of_ae_eq hae (continuous_round_heat u htpos)
    (continuous_round_heat v zero_lt_one)
  rw [show scalarHeatFlow g₃ u t x = scalarHeatFlow g₃ v 1 x from congrFun heq x]
  calc
    _ ≤ B * ‖v‖ := hs v x
    _ ≤ B * (Real.exp (-3 * (t-1)) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (round_heat_norm_le_of_integral_zero u hu h) hB
    _ = _ := by rw [show -3 * (t-1) = 3 + -3 * t by ring, Real.exp_add]; ring

/-- The mean used to choose the Ricci coefficient for the horizontal trace mode. -/
def sphericalMean (w : SmoothScalar g₃) : ℝ :=
  (∫ x, w.toFun x ∂ν₃) / roundLinkVolume.real Set.univ

/-- The mean-zero part of a smooth spherical scalar. -/
def centeredTrace (w : SmoothScalar g₃) : SmoothScalar g₃ :=
  ⟨fun x => w.toFun x - sphericalMean w, w.smooth.sub contMDiff_const⟩

/-- The pointwise estimate also holds for every smooth solution of the scalar
heat equation on a finite time slab, with the mean taken on its initial slice. -/
theorem exists_round_heat_solution_estimate :
    ∃ C ≥ 0, ∀ (w : SmoothScalar g₃) (T : ℝ) (hT : 0 ≤ T) (v : ℝ → RoundLink → ℝ),
      DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
        (RealTimeInterval.closed 0 T hT) g₃ v →
      (∀ x, v 0 x = w.toFun x) → ∀ t ∈ Set.Icc 1 T, ∀ x,
        |v t x - sphericalMean w| ≤ C * Real.exp (-3 * t) * ‖smoothToLp g₃ (centeredTrace w)‖ := by
  obtain ⟨C, hC, he⟩ := exists_round_heat_pointwise_decay
  refine ⟨C, hC, fun w T hT v hv hv₀ t ht x => ?_⟩
  have : IsFiniteMeasure ν₃ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₃
  have : roundLinkVolume.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g₃
  have : Nonempty RoundLink := ⟨⟨EuclideanSpace.single 0 (1 : ℝ), by
    simp [PiLp.norm_single]⟩⟩
  have hmass : roundLinkVolume.real Set.univ ≠ 0 := (ENNReal.toReal_pos
    (isOpen_univ.measure_ne_zero ν₃ Set.univ_nonempty) (measure_ne_top ν₃ Set.univ)).ne'
  have hz : (∫ x, smoothToLp g₃ (centeredTrace w) x ∂ν₃) = 0 := by
    rw [smoothToLp_apply, integral_congr_ae (MemLp.coeFn_toLp (centeredTrace w).memLp_two)]
    change (∫ x, w.toFun x - sphericalMean w ∂ν₃) = 0
    rw [integral_sub (w.smooth.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const, smul_eq_mul]
    unfold sphericalMean
    change _ - roundLinkVolume.real Set.univ * (_ / roundLinkVolume.real Set.univ) = 0
    field_simp
    ring
  have ht₀ : t ∈ Set.Icc 0 T := ⟨le_trans zero_le_one ht.1, ht.2⟩
  rw [scalarHeatFlow_smoothInitial_unique g₃ w hT v hv hv₀ t ht₀ x]
  have hshift := scalarHeatFlow_smoothInitial_shift_const g₃ w hT (-sphericalMean w) ht₀ x
  change scalarHeatFlow g₃ (smoothToLp g₃ (centeredTrace w)) t x =
    scalarHeatFlow g₃ (smoothToLp g₃ w) t x + -sphericalMean w at hshift
  rw [sub_eq_add_neg, ← hshift]
  exact he _ hz t ht.1 x

end BryantLaw
