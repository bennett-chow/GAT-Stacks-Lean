/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.RegularizedSquareEntropy
import RicciFlow.MeasureTheory.Integral.CompactParameter

/-!
# Removing the positive regularizer from the square-entropy majorant

The explicit majorant for a normalized regularized square converges to the
expression involving its original positive square mass. The full scalar
integral is retained until this limit; no local scalar bound is used.
Continuity of `z * log z` includes zero and negative values, so the numerical
limit holds from both sides. Its gradient integral is a fixed real
coefficient: this continuity theorem makes no differentiation or gradient
regularity assertion for a merely continuous original function.

For smooth functions and positive scales the finite-regularizer estimate
then gives the eventual upper bound for actual `W + N`. No exact convergence
of Fisher energy at zeros of the original function is asserted or required.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual regularized-square entropy majorant has a two-sided limit.
Only the original square mass must be positive. The gradient integral is a
fixed real coefficient here, without a claimed gradient regularity theorem.
The full scalar integral and the entropy coefficient `2` are preserved. -/
theorem tendsto_regularized_square_entropy_majorant
    (g : SmoothRiemannianMetric I M) (τ : ℝ)
    {h : M → ℝ} (hh : Continuous h)
    (hmass : 0 < ∫ x, h x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let a := ∫ x, h x ^ 2 ∂μ
    let c := fun ε : ℝ => ∫ x, h x ^ 2 + ε ∂μ
    Tendsto
      (fun ε =>
        (4 * τ / c ε) * (∫ x, normGradSqFun g h x ∂μ) +
          (τ / c ε) * (∫ x, metricScalarAt g x * (h x ^ 2 + ε) ∂μ) -
          (2 / c ε) * (∫ x, (h x ^ 2 + ε) * Real.log (h x ^ 2 + ε) ∂μ) +
          2 * Real.log (c ε) -
          (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi * τ) -
          3 * (Module.finrank ℝ E : ℝ) / 2)
      (𝓝 0)
      (𝓝 ((4 * τ / a) * (∫ x, normGradSqFun g h x ∂μ) +
        (τ / a) * (∫ x, metricScalarAt g x * h x ^ 2 ∂μ) -
        (2 / a) * (∫ x, h x ^ 2 * Real.log (h x ^ 2) ∂μ) +
        2 * Real.log a -
        (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi * τ) -
        3 * (Module.finrank ℝ E : ℝ) / 2)) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let c : ℝ → ℝ := fun ε => ∫ x, h x ^ 2 + ε ∂μ
  have hq : Continuous (fun p : ℝ × M => h p.2 ^ 2 + p.1) :=
    ((hh.comp continuous_snd).pow 2).add continuous_fst
  have hc : Continuous c := continuous_integral_of_compact hq
  have hc0 : c 0 ≠ 0 := by
    simpa only [c, add_zero] using hmass.ne'
  have hR : Continuous (fun ε : ℝ => ∫ x, metricScalarAt g x * (h x ^ 2 + ε) ∂μ) :=
    continuous_integral_of_compact
      (((metricScalar_smooth g).continuous.comp continuous_snd).mul hq)
  have hH : Continuous
      (fun ε : ℝ => ∫ x, (h x ^ 2 + ε) * Real.log (h x ^ 2 + ε) ∂μ) :=
    continuous_integral_of_compact (Real.continuous_mul_log.comp hq)
  have hB : ContinuousAt
      (fun ε =>
        (4 * τ / c ε) * (∫ x, normGradSqFun g h x ∂μ) +
          (τ / c ε) * (∫ x, metricScalarAt g x * (h x ^ 2 + ε) ∂μ) -
          (2 / c ε) * (∫ x, (h x ^ 2 + ε) * Real.log (h x ^ 2 + ε) ∂μ) +
          2 * Real.log (c ε) -
          (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi * τ) -
          3 * (Module.finrank ℝ E : ℝ) / 2) (0 : ℝ) :=
    ((((((continuousAt_const.div hc.continuousAt hc0).mul continuousAt_const).add
      ((continuousAt_const.div hc.continuousAt hc0).mul hR.continuousAt)).sub
      ((continuousAt_const.div hc.continuousAt hc0).mul hH.continuousAt)).add
      (continuousAt_const.mul (hc.continuousAt.log hc0))).sub continuousAt_const).sub
      continuousAt_const
  simpa only [c, add_zero] using hB.tendsto

variable [I.Boundaryless]

/-- At every positive error tolerance, the actual entropy of the normalized
regularized square is eventually at most the original-square majorant plus
that error. The function may have arbitrary zeros or signs; positive square
mass supplies nonemptiness. No local scalar bound is used before the limit. -/
theorem regularized_square_W_add_N_eventually_le
    (g : SmoothRiemannianMetric I M) {τ : ℝ} (hτ : 0 < τ)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hmass : 0 < ∫ x, h x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g)
    {η : ℝ} (hη : 0 < η) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let a := ∫ x, h x ^ 2 ∂μ
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let c := ∫ x, h x ^ 2 + ε ∂μ
      let v := fun x => (h x ^ 2 + ε) / c
      densityWEntropy g τ v + densityNashEntropy g τ v ≤
        (4 * τ / a) * (∫ x, normGradSqFun g h x ∂μ) +
          (τ / a) * (∫ x, metricScalarAt g x * h x ^ 2 ∂μ) -
          (2 / a) * (∫ x, h x ^ 2 * Real.log (h x ^ 2) ∂μ) +
          2 * Real.log a -
          (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi * τ) -
          3 * (Module.finrank ℝ E : ℝ) / 2 + η := by
  have hex : ∃ x, 0 < h x ^ 2 := by
    by_contra! hzero
    exact (not_lt_of_ge (integral_nonpos hzero)) hmass
  let : Nonempty M := ⟨hex.choose⟩
  have hlim := (tendsto_regularized_square_entropy_majorant g τ hh.continuous hmass).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have hupper := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))
  dsimp only
  filter_upwards [hupper, self_mem_nhdsWithin] with ε hεupper hε
  exact (regularized_square_W_add_N_le g hτ hε hh).trans hεupper.le

end DifferentialGeometry.PDE.RicciFlow.Entropy
