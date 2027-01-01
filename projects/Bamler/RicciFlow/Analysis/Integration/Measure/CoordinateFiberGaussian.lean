/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.CoordinateFiberAreaContinuous
import RicciFlow.Geometry.Operator.Gradient.CoordinateLocalDiffeomorph
import RicciFlow.Analysis.Inequalities.FiberWeightSums
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.EuclideanGaussian

/-! # Gaussian comparison through the actual full coordinate fibers

The continuous clipped weight replaces the positive-fiber indicator in the final
comparison after `eq_tdw0_small` in Bamler III, arXiv:2009.03243v2. The actual
coordinate Jacobian remains in the source integral.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff BigOperators ENNReal

namespace DifferentialGeometry.Integral.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A center at least one half gives a Gaussian comparison for any nonnegative
continuous compact weight and every measurable finite-volume target set. Actual
coordinate regularity and all integrability are derived from the original data. -/
theorem integral_perelmanDensity_le_coordinate_fiber_comparison
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i))
    (w : M → ℝ) (hw : Continuous w) (hwc : HasCompactSupport w)
    (hw0 : ∀ q, 0 ≤ w q)
    (hgram : ∀ q ∈ tsupport w,
      (∑ i, ∑ j, |g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
        (if i = j then 1 else 0)|) ≤ (1 / 2 : ℝ))
    {B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB : MeasurableSet B) (hBfin : volume B ≠ (⊤ : ℝ≥0∞))
    {m : ℝ} (hm : (1 / 2 : ℝ) ≤ m) :
    let n := Module.finrank ℝ E
    let Y := fun q => WithLp.toLp 2 (fun i => y i q)
    let G : M → Matrix (Fin n) (Fin n) ℝ :=
      fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
    let γ := perelmanDensity n 1 (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2 / 4)
    (∫ z in B, γ z ∂volume) ≤
      (∫ q in Y ⁻¹' B, min 1 (4 * w q) * γ (Y q) * Real.sqrt (G q).det
        ∂riemannianVolumeMeasure I M g) +
      (4 * perelmanDensityPrefactor n 1) *
        ∫ z in B, |(∑ᶠ q : Y ⁻¹' {z}, w q) - m| ∂volume := by
  let n := Module.finrank ℝ E
  let Y := fun q => WithLp.toLp 2 (fun i => y i q)
  let γ := perelmanDensity n 1 (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2 / 4)
  let P := perelmanDensityPrefactor n 1
  let c := fun q => min 1 (4 * w q)
  let F := fun q => c q * γ (Y q)
  let U := fun z => ∑ᶠ q : Y ⁻¹' {z}, w q
  let V := fun z => ∑ᶠ q : Y ⁻¹' {z}, c q
  let G : M → Matrix (Fin n) (Fin n) ℝ :=
    fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
  let J := fun q => Real.sqrt (G q).det
  change (∫ z in B, γ z ∂volume) ≤
    (∫ q in Y ⁻¹' B, F q * J q ∂riemannianVolumeMeasure I M g) +
      (4 * P) * ∫ z in B, |U z - m| ∂volume
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hY : Continuous Y := L.symm.continuous.comp (continuous_pi fun i => (hy i).continuous)
  have hloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Y (tsupport w) :=
    fun q => coordinateMap_isLocalDiffeomorphAt_of_gram_error_le_half g y hy q
      (hgram q q.property)
  have hc : Continuous c := continuous_const.min (continuous_const.mul hw)
  have hcs : Function.support c ⊆ Function.support w := by
    intro q hq hz
    exact hq (by simp only [c, hz, mul_zero, min_eq_right zero_le_one])
  have hcts : tsupport c ⊆ tsupport w := closure_mono hcs
  have hcc : HasCompactSupport c :=
    (hwc : IsCompact (tsupport w)).of_isClosed_subset (isClosed_tsupport c) hcts
  have hcloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Y (tsupport c) :=
    fun q => hloc ⟨q, hcts q.property⟩
  have hγ : Continuous γ :=
    continuous_const.mul ((continuous_norm.pow 2).div_const 4).neg.rexp
  have hP : 0 < P := prefactor_pos n zero_lt_one
  have hγ0 (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ γ z :=
    mul_nonneg hP.le (Real.exp_pos _).le
  have hγP (z : EuclideanSpace ℝ (Fin n)) : γ z ≤ P := by
    have he : Real.exp (-(‖z‖ ^ 2 / 4)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num)))
    exact (mul_le_mul_of_nonneg_left he hP.le).trans_eq (mul_one _)
  have hFc : Continuous F := hc.mul (hγ.comp hY)
  have hFcc : HasCompactSupport F := hcc.mul_right
  have hFloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Y (tsupport F) :=
    fun q => hcloc ⟨q, tsupport_mul_subset_left q.property⟩
  have hU : Continuous U := hw.finsum_fiber_of_isLocalDiffeomorphOn hwc hY hloc
  have hV : Continuous V := hc.finsum_fiber_of_isLocalDiffeomorphOn hcc hY hcloc
  have hUI : Integrable U volume := hU.integrable_of_hasCompactSupport (hwc.finsum_fiber hY)
  have hγVI : Integrable (fun z => γ z * V z) volume :=
    (hγ.mul hV).integrable_of_hasCompactSupport (hcc.finsum_fiber hY).mul_left
  have hOI : IntegrableOn (fun z => |U z - m|) B volume :=
    (hUI.integrableOn.sub (integrableOn_const hBfin)).abs
  have hinj (q : M) (hq : q ∈ tsupport w) :
      ∃ D, IsOpen D ∧ q ∈ D ∧ InjOn Y D := by
    obtain ⟨Φ, hqΦ, hΦ⟩ := hloc ⟨q, hq⟩
    refine ⟨Φ.source, Φ.open_source, hqΦ, ?_⟩
    intro x hx z hz heq
    exact Φ.toOpenPartialHomeomorph.injOn hx hz ((hΦ hx).symm.trans (heq.trans (hΦ hz)))
  have hpoint (z : EuclideanSpace ℝ (Fin n)) :
      γ z ≤ γ z * V z + (4 * P) * |U z - m| := by
    have hh := mul_le_mul_of_nonneg_left
      (Real.one_le_finsum_min_one_four_mul_add_abs
        (hwc.hasFiniteSupport_fiber_of_locally_injective hY hinj z) (fun q => hw0 q) hm)
      (hγ0 z)
    change γ z * 1 ≤ γ z * (V z + 4 * |U z - m|) at hh
    nlinarith [mul_le_mul_of_nonneg_right (hγP z) (abs_nonneg (U z - m))]
  have heq (z : EuclideanSpace ℝ (Fin n)) :
      (∑ᶠ q : Y ⁻¹' {z}, F q) = γ z * V z := by
    calc
      _ = ∑ᶠ q : Y ⁻¹' {z}, c q * γ z := by
        apply finsum_congr
        intro q
        change c q * γ (Y q) = c q * γ z
        rw [show Y q = z from q.property]
      _ = V z * γ z := (finsum_mul _ _).symm
      _ = γ z * V z := mul_comm _ _
  have harea := integral_finsum_coordinate_fiber_eq_of_continuous g y hy F hFc hFcc hFloc hB
  change (∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, F q) ∂volume) =
    ∫ q in Y ⁻¹' B, F q * J q ∂riemannianVolumeMeasure I M g at harea
  simp only [heq] at harea
  calc
    _ ≤ ∫ z in B, (γ z * V z + (4 * P) * |U z - m|) ∂volume :=
      integral_mono (perelmanDensity_euclidean_quadratic_integrable n).integrableOn
        (hγVI.integrableOn.add (hOI.const_mul (4 * P))) hpoint
    _ = (∫ z in B, γ z * V z ∂volume) + (4 * P) * ∫ z in B, |U z - m| ∂volume := by
      rw [integral_add hγVI.integrableOn (hOI.const_mul (4 * P)), integral_const_mul]
    _ = _ := by rw [harea]

end DifferentialGeometry.Integral.Measure
