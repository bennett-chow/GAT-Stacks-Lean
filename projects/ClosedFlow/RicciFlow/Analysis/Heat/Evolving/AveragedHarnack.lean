/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HarnackNonnegative
import RicciFlow.Analysis.Heat.Evolving.KernelComposition
import RicciFlow.MeasureTheory.Information.ExponentialAveraging
/-!
# Sharp averaged power Harnack

EntropyRevision iteration136 prop:averaged-power-harnack. Same K throughout,
actual intermediate probability and actual g_t distance moment. Smooth
nonnegative tests, every real p>1 and t=b Dirac endpoint. No scalar-curvature
lower bound or Perelman energy input is assumed.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Sharp averaged power Harnack for smooth nonnegative tests and every real p>1.
The intermediate time may be the terminal time, where the measure is Dirac. -/
theorem kernelEvolution_averaged_power_harnack
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ y, 0 ≤ φ y)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    {p : ℝ} (hp : 1 < p) (x q : M) :
    kernelEvolution g K s φ t q ≤
      Real.exp ((∫ y, (riemannianEDistOf (g t) q y).toReal ^ 2
        ∂conjugateKernelMeasure g K b x t)/(4 * (t-s) * (p-1))) *
      (kernelEvolution g K s (fun y => (φ y) ^ p) b x) ^ (1/p) := by
  let μ := conjugateKernelMeasure g K b x t
  let := hK.isProbabilityMeasure_conjugate (has.trans hst.le) htb le_rfl x
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hφp : Continuous (fun y => (φ y) ^ p) :=
    hφ.continuous.rpow_const (fun _ => Or.inr hp0.le)
  have hv : Continuous (kernelEvolution g K s (fun y => (φ y) ^ p) t) :=
    (hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ _ hφp).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hst,htb⟩,mem_univ y⟩)
  let := (g t).toPseudoMetricSpace
  have hd : Continuous (fun y => (riemannianEDistOf (g t) q y).toReal ^ 2) := by
    change Continuous (fun y => dist q y ^ 2)
    exact (continuous_const.dist continuous_id).pow 2
  have hu : 0 ≤ kernelEvolution g K s φ t q := by
    rw [hK.kernelEvolution_eq_integral has hst.le htb]
    exact integral_nonneg hpos
  have hv0 (y : M) : 0 ≤ kernelEvolution g K s (fun z => (φ z) ^ p) t y := by
    rw [hK.kernelEvolution_eq_integral has hst.le htb]
    exact integral_nonneg (fun z => Real.rpow_nonneg (hpos z) p)
  have hh := averaged_power_cost (μ := μ) hu hp0
    (kernelEvolution g K s (fun y => (φ y) ^ p) t)
    (fun y => (riemannianEDistOf (g t) q y).toReal ^ 2) hv hd hv0
    (c := 1/(4 * (t-s) * (p-1))) (fun y => by
      have h := kernelEvolution_power_harnack_nonnegative hK hg has hst htb φ hφ hpos hSR hp q y
      convert h using 1
      congr 2
      ring)
  change kernelEvolution g K s φ t q ≤ _ at hh
  rw [hK.integral_kernelEvolution has hst htb le_rfl _ hφp x] at hh
  convert hh using 1
  congr 2
  ring
end RicciFlow.Analysis.Heat.Evolving
