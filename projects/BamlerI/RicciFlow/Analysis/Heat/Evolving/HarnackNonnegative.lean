/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Harnack
/-!
# Sharp power Harnack for nonnegative initial tests

The actual compact parameter-integral limit of phi+epsilon includes vanishing
initial tests and the zero test. No real exponent is restricted to integers.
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
/-- Sharp power Harnack extends to smooth nonnegative tests, including zero. -/
theorem kernelEvolution_power_harnack_nonnegative
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ y, 0 ≤ φ y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {p : ℝ} (hp : 1 < p) (x y : M) :
    (kernelEvolution g K s φ t x) ^ p ≤
      kernelEvolution g K s (fun z => (φ z) ^ p) t y *
        Real.exp (p * (riemannianEDistOf (g t) x y).toReal ^ 2/(4 * (t-s) * (p-1))) := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let := hK.isProbabilityMeasure_conjugate has hst.le htb y
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : Continuous (fun z : ℝ × M => φ z.2+z.1) :=
    (hφ.continuous.comp continuous_snd).add continuous_fst
  have hU : Continuous (fun e : ℝ => kernelEvolution g K s (fun z => φ z+e) t x) := by
    simp_rw [hK.kernelEvolution_eq_integral has hst.le htb]
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous hc (s := univ) isCompact_univ)
  have hV : Continuous (fun e : ℝ => kernelEvolution g K s (fun z => (φ z+e) ^ p) t y) := by
    simp_rw [hK.kernelEvolution_eq_integral has hst.le htb]
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous
        (hc.rpow_const (fun _ => Or.inr hp0.le)) (s := univ) isCompact_univ)
  have hleft := (hU.rpow_const (fun _ => Or.inr hp0.le)).continuousAt (x := (0 : ℝ))
  have hright : ContinuousAt (fun e : ℝ =>
      kernelEvolution g K s (fun z => (φ z+e) ^ p) t y *
        Real.exp (p * (riemannianEDistOf (g t) x y).toReal ^ 2/(4 * (t-s) * (p-1)))) 0 :=
    (hV.mul continuous_const).continuousAt
  have hh := le_of_tendsto_of_tendsto
    (hleft.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (hright.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (Filter.mem_of_superset self_mem_nhdsWithin (fun e he =>
      kernelEvolution_power_harnack hK hg has hst htb (fun z => φ z+e)
        (hφ.add contMDiff_const) (fun z => add_pos_of_nonneg_of_pos (hpos z) he) hSR hp x y))
  simpa only [add_zero,Pi.mul_apply] using hh
end RicciFlow.Analysis.Heat.Evolving
