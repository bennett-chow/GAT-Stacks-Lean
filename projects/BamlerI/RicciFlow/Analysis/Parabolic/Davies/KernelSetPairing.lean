/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Davies.WeightedSetPairing
import Mathlib.Analysis.SpecialFunctions.Exp
import RicciFlow.Analysis.Heat.Evolving.WeightedKernelSquareData
import RicciFlow.Analysis.Heat.Evolving.IntegrableKernelAction

/-! # Actual measurable-set kernel pairing for a separating Lipschitz weight -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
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

/-- A locally Lipschitz weight zero on the source set and at least d on the
target set gives the sharp pre-optimization bound for the original double
kernel integral. Both sets are merely measurable. -/
theorem kernel_set_pairing_le_of_separating_weight
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t k θ d : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) {A B : Set M}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {ψ : M → ℝ}
    (hψ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (ψ ∘ (extChartAt I α).symm))
    (hψA : ∀ x ∈ A, ψ x = 0) (hψB : ∀ x ∈ B, d ≤ ψ x)
    (hgrad : ∀ r ∈ Ioo s t, ∀ᵐ x ∂riemannianVolumeMeasure I M (g r),
      (g r).inner x (gradientFun (g r) ψ x) (gradientFun (g r) ψ x) ≤ k)
    (hvol : ∀ r ∈ Ioo s t, ∀ x, (1 / 2) * traceTimeDerivMetric I g r x ≤ θ) :
    (∫ x in B, ∫ y in A, K x t y s ∂sliceVolume g s ∂sliceVolume g t) ≤
      Real.exp ((k + θ / 2) * (t - s) - d) *
        Real.sqrt ((sliceVolume g s).real A) * Real.sqrt ((sliceVolume g t).real B) := by
  classical
  let μ := sliceVolume g s
  let ν := sliceVolume g t
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  let f : M → ℝ := A.indicator (fun _ => 1)
  have hf : MemLp f 2 μ := (memLp_const (1 : ℝ)).indicator hA
  let u := kernelEvolution g K s f t
  have hc : Continuous u := continuous_kernelEvolution_of_integrable hK hs hst ht
    (hf.integrable (by norm_num))
  have he := kernelEvolution_exponential_energy_le_of_memLp hK hg hs hst ht hf hψ hgrad hvol
  have hmass : (∫ x, Real.exp (2 * ψ x) * f x ^ 2 ∂μ) = μ.real A := by
    have hid : (fun x => Real.exp (2 * ψ x) * f x ^ 2) = f := by
      funext x
      by_cases hx : x ∈ A
      · simp [f, hx, hψA x hx]
      · simp [f, hx]
    rw [hid]
    simp only [f, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  change (∫ x, Real.exp (2 * ψ x) * u x ^ 2 ∂ν) ≤
    Real.exp ((2 * k + θ) * (t - s)) * ∫ x, Real.exp (2 * ψ x) * f x ^ 2 ∂μ at he
  rw [hmass] at he
  have hwi : Integrable (fun x => Real.exp (2 * ψ x) * u x ^ 2) ν :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (Sobolev.continuous_of_chart_locallyLipschitz hψ))).mul (hc.pow 2))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := Parabolic.abs_setIntegral_le_exp_mul_sqrt_energy hB hc.aestronglyMeasurable
    hwi hψB he
  have hu (x : M) : u x = ∫ y in A, K x t y s ∂μ := by
    dsimp only [u, kernelEvolution]
    rw [ite_eq_right hst.ne', ← integral_indicator hA]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ A <;> simp [f, hy]
  have hr : Real.exp (-d) * Real.sqrt (ν.real B) *
      Real.sqrt (Real.exp ((2 * k + θ) * (t - s)) * μ.real A) =
      Real.exp ((k + θ / 2) * (t - s) - d) * Real.sqrt (μ.real A) *
        Real.sqrt (ν.real B) := by
    rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half]
    have hex : Real.exp (-d) * Real.exp (((2 * k + θ) * (t - s)) / 2) =
        Real.exp ((k + θ / 2) * (t - s) - d) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (Real.exp (-d) * Real.exp (((2 * k + θ) * (t - s)) / 2)) *
          Real.sqrt (μ.real A) * Real.sqrt (ν.real B) := by ring
      _ = _ := by rw [hex]
  rw [hr] at hp
  have h := (le_abs_self (∫ x in B, u x ∂ν)).trans hp
  simpa only [hu] using h

end RicciFlow.Analysis.Heat.Evolving
