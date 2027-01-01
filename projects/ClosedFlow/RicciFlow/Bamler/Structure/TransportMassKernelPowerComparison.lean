/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelPowerComparisonScaled
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.MeasureTheory.Integral.PowerAverageComparison

/-! # Actual macro-kernel comparison from near-pole transport and reproduction

The two microscopic poles are compared first by the native normalized power
estimate. Averaging over a positive-mass transport slice against the supplied
macro conjugate measure, and the SAME kernel's composition law, then produces
the macro bound. No microscopic-to-macro kernel comparison is an input.
The comparison coefficient precedes the flow, times, set and physical scale.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In four dimensions, transport geometry and positive macro mass on a slice
produce the macro-kernel power bound on the original actual fields. The
scalar floor, second-pole entropy and time ratios are exactly those of the
native normalized two-pole comparison. -/
theorem normalized_kernel_power_bound_of_transport_slice_mass
    (hdim : Module.finrank ℝ E = 4)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (R Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz 4 1 R : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s u v T Tmacro : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsu : s < u) (huv : u ≤ v) (huT : u ≤ T)
    (hvb : v ≤ b) (hTb : T ≤ b) (hvMacro : v < Tmacro) (hMacro : Tmacro ≤ b)
    (p q : M) {B : Set M} (hB : MeasurableSet B)
    (hmass : 0 < (conjugateKernelMeasure S.family.metric K Tmacro p v).real B)
    (hR : ∀ z, R / (u - s) ≤ metricScalarAt (S.family.metric s) z)
    (hL0 : v - u ≤ L0 * (u - s)) (hL1 : T - u ≤ L1 * (u - s))
    (hW : ∀ x ∈ B, (riemannianWassersteinOne (S.family.metric u)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsu.le) huv hvb x)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsu.le) huT hTb q)).toReal
        ≤ D * Real.sqrt (u - s))
    (hN : -Y ≤ pointedNashEntropy S.family.metric K s T q) (z : M) :
    (u - s) ^ 2 * K q T z s ≤ kernelPowerComparisonConstant 4 l R Y D L0 L1 *
      ((u - s) ^ 2 * K p Tmacro z s /
        (conjugateKernelMeasure S.family.metric K Tmacro p v).real B) ^ l := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := conjugateKernelMeasure S.family.metric K Tmacro p v
  let F : M → ℝ := fun x => K x v z s
  have hav : a ≤ v := (has.trans hsu.le).trans huv
  have hsv : s < v := hsu.trans_le huv
  let _ : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hav hvMacro.le hMacro p
  have hFcont : Continuous F :=
    (hK.smooth.contMDiff_spatial has hsv hvb).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hFi : Integrable F μ :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFpos (x : M) : 0 ≤ F x := (hK.positive s v has hsv hvb x z).le
  have hcomp : (∫ x, F x ∂μ) = K p Tmacro z s := by
    rw [← hK.kernelEvolution_eq_integral hav hvMacro.le hMacro p F]
    rw [kernelEvolution, ite_eq_right hvMacro.ne']
    exact (hK.composition s v Tmacro has hsv hvMacro hMacro p z).symm
  have hpoint (x : M) (hx : x ∈ B) :
      (u - s) ^ 2 * K q T z s ≤ kernelPowerComparisonConstant 4 l R Y D L0 L1 *
        ((u - s) ^ 2 * F x) ^ l := by
    have hsmall' : 32 * (l / (1 - l)) *
        (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L1 ≤ 1 := by
      simpa only [hdim] using hsmall
    have hh := normalized_kernel_power_comparison_bound hl0 hl1 R Y D L0 L1 hsmall'
      S hS hK hg hflow hcarrier has hsu huv huT hvb hTb x q hR hL0 hL1 (hW x hx) hN z
    simpa only [hdim, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num,
      Real.rpow_two, F] using hh
  have hh := RicciFlow.MeasureTheory.constant_le_power_average_of_pointwise hB hmass
    hFi hFpos (mul_nonneg (sq_nonneg _) (hK.positive s T has
      (hsu.trans_le huT) hTb q z).le)
    (kernelPowerComparisonConstant_pos 4 l R Y D L0 L1) (sq_nonneg (u - s)) hl0 hpoint
  rw [hcomp] at hh
  exact hh

end RicciFlow.Bamler.Structure
