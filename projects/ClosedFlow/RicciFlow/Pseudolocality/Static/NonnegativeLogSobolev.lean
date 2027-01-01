/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Static.SmoothLogSobolev
import RicciFlow.Analysis.Manifold.CompactSobolevSmoothing
import RicciFlow.Analysis.Sobolev.GradientEnergyContinuity
import RicciFlow.Analysis.Entropy.WeightedContinuity

/-! # Local logarithmic Sobolev through one common-support smoothing sequence -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Pseudolocality.Static
open RicciFlow.Analysis
open RicciFlow.Analysis.Rearrangement RicciFlow.Analysis.Integration.Measure
open RicciFlow.Geometry.Comparison.Isoperimetry RicciFlow.Geometry.Manifold
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact local logarithmic Sobolev for nonnegative chartwise locally Lipschitz
compact tests. One common-support sequence carries mass, entropy and actual
gradient energy to the limit. No global Lipschitz constant is assumed. -/
theorem local_logSobolev_of_nonneg_locallyLipschitz (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) {U : Set M}
    (hiso : ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I ∞ Ω →
      IsCompact (closure Ω) → closure Ω ⊆ U →
      ENNReal.ofReal K * (riemannianVolumeMeasure (I := I) (M := M) g Ω) ^ n ≤
        boundaryArea g Ω ^ (n + 1))
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) (hU : IsOpen U) (hs : tsupport f ⊆ U)
    (hlo : ∀ x, 0 ≤ f x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    4 * τ * (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂μ) -
      (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ) +
      (∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, f x ^ 2 ∂μ) ≥
      (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 * Real.log (4 * Real.pi * τ) +
        Real.log (K / (euclideanConstant (n + 1)).toReal)) * (∫ x, f x ^ 2 ∂μ) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨S, hS, hSU, hfS, v, hv, huni, hei, hel⟩ :=
    RicciFlow.Analysis.Manifold.exists_nonneg_smooth_compactSupport_uniform_gradient_approx
      g hf hc hlo hU hs
  have hvc (j) : Continuous (v j) := (hv j).1.continuous
  have hvs (j) : tsupport (v j) ⊆ S := (hv j).2.1
  have hfcont : Continuous f := huni.continuous (Eventually.of_forall hvc).frequently
  have hm := (Entropy.integral_weight_mul_continuous_tendsto_of_uniform_compact_support
      (μ := μ) (w := fun _ => (1 : ℝ)) (F := fun z : ℝ => z ^ 2)
      hS continuous_const (continuous_id.pow 2) (by simp) hvc hfcont hvs hfS huni).2.2
  have hent := (Entropy.integral_weight_mul_continuous_tendsto_of_uniform_compact_support
      (μ := μ) (w := fun _ => (1 : ℝ)) (F := fun z : ℝ => z ^ 2 * Real.log (z ^ 2))
      hS continuous_const (Real.continuous_mul_log.comp (continuous_id.pow 2))
      (by simp) hvc hfcont hvs hfS huni).2.2
  have he := (Sobolev.integral_weighted_gradient_energy_tendsto_of_common_support g hS
      (w := fun _ => (1 : ℝ)) continuous_const (Eventually.of_forall (fun _ => zero_le_one))
      (fun j => (hv j).1) hvs hfS hei hel).2.2
  simp only [one_mul] at hm hent he
  have hmasslog := Real.continuous_mul_log.continuousAt.tendsto.comp hm
  apply le_of_tendsto_of_tendsto
    (hm.const_mul (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 *
      Real.log (4 * Real.pi * τ) + Real.log (K / (euclideanConstant (n + 1)).toReal)))
    (((he.const_mul (4 * τ)).sub hent).add hmasslog)
  apply Eventually.of_forall
  intro j
  exact local_logSobolev_of_nonneg_contMDiff g hn hK hτ hiso (hv j).1
    (hS.of_isClosed_subset (isClosed_tsupport _) (hvs j)) ((hvs j).trans hSU) (hv j).2.2

end RicciFlow.Pseudolocality.Static
