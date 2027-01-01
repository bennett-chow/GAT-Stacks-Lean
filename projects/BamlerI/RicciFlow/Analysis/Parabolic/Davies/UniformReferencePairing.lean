/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Davies.DistanceSetPairing
import RicciFlow.Analysis.Integration.Measure.FiniteVolumeMetricComparison

/-! # Uniform reference-volume Davies bounds inside an original time slab -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual Davies set pairing on any inner time pair has a uniform bound
using the original total time gap and actual reference-set volumes. No Ricci,
noncollapsing or kernel upper-bound premise is used. -/
theorem kernel_set_pairing_uniform_reference
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t w v Λ θ δ : ℝ}
    {K : KernelFunction M} (hkernel : IsEvolvingHeatKernel g a b K)
    (hg : LocallySmoothOn g (Icc a b)) (q : SmoothRiemannianMetric I M)
    (hΛ : 0 < Λ) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (has : a ≤ s) (hsw : s ≤ w) (hwv : w < v) (hvt : v ≤ t) (htb : t ≤ b)
    {A B : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsep : ∀ x ∈ B, ∀ y ∈ A, δ ≤ (riemannianEDistOf q x y).toReal)
    (hlower : ∀ r ∈ Ioo s t, ∀ x u, q.inner x u u ≤ Λ * (g r).inner x u u)
    (hupper : ∀ r ∈ Icc s t, ∀ x u, (g r).inner x u u ≤ Λ * q.inner x u u)
    (hvol : ∀ r ∈ Ioo s t, ∀ x, (1 / 2) * traceTimeDerivMetric I g r x ≤ θ) :
    (∫ x in B, ∫ y in A, K x v y w ∂sliceVolume g w ∂sliceVolume g v) ≤
      Real.sqrt (Λ ^ Module.finrank ℝ E) *
        Real.sqrt ((riemannianVolumeMeasure I M q).real A *
          (riemannianVolumeMeasure I M q).real B) *
        Real.exp (θ * (t - s) / 2 - δ ^ 2 / (4 * Λ * (t - s))) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hwt : w ≤ t := le_trans hwv.le hvt
  have hsv : s ≤ v := le_trans hsw hwv.le
  have hh := kernel_set_pairing_le_of_distance_lower_bound hkernel hg q hΛ
    (le_trans has hsw) hwv (le_trans hvt htb) hA hB hδ hsep
    (fun r hr => hlower r ⟨lt_of_le_of_lt hsw hr.1, lt_of_lt_of_le hr.2 hvt⟩)
    (fun r hr => hvol r ⟨lt_of_le_of_lt hsw hr.1, lt_of_lt_of_le hr.2 hvt⟩)
  have hVA := volumeReal_le_of_local_metric_comparison q (g w) hA (by finiteness) hΛ
    (fun x _ => hupper w ⟨hsw, hwt⟩ x)
  have hVB := volumeReal_le_of_local_metric_comparison q (g v) hB (by finiteness) hΛ
    (fun x _ => hupper v ⟨hsv, hvt⟩ x)
  have hprod := mul_le_mul hVA hVB measureReal_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg)
  have hroot := Real.sqrt_le_sqrt hprod
  have hfactor :
      (Real.sqrt (Λ ^ Module.finrank ℝ E) * (riemannianVolumeMeasure I M q).real A) *
        (Real.sqrt (Λ ^ Module.finrank ℝ E) * (riemannianVolumeMeasure I M q).real B) =
      (Real.sqrt (Λ ^ Module.finrank ℝ E)) ^ 2 *
        ((riemannianVolumeMeasure I M q).real A *
          (riemannianVolumeMeasure I M q).real B) := by ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)] at hroot
  have htime : v - w ≤ t - s := by linarith
  have hden : 0 < 4 * Λ * (v - w) := by positivity
  have hquot := div_le_div_of_nonneg_left (sq_nonneg δ) hden
    (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ 4 * Λ))
  have hlin := mul_le_mul_of_nonneg_left htime hθ
  have hexp := Real.exp_le_exp.mpr (show
      θ * (v - w) / 2 - δ ^ 2 / (4 * Λ * (v - w)) ≤
        θ * (t - s) / 2 - δ ^ 2 / (4 * Λ * (t - s)) by linarith)
  exact hh.trans (mul_le_mul hroot hexp (Real.exp_pos _).le
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end RicciFlow.Analysis.Heat.Evolving
