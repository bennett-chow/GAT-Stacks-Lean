/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.BackgroundTensorAction

/-!
# Eventual background action on the actual source family

Uniform potential-gradient and normalized-density energies, with vanishing
Hessian and acceleration energies, give an explicit eventual upper bound
for actual terminal background action. It is independent of profile scales.
The source and Hamiltonian-divergence hypotheses remain explicit.
-/

namespace AnalyticMMP.TerminalMetric
private theorem background_bound_mono_energy
    {d A p m H c P F : ℝ} (hp : p ≤ P) (hm : m ≤ F) :
    A ^ 2 + 2 * ((1 + d) * H + Real.sqrt m * Real.sqrt (2 * A ^ 2 * (1 + d) * H)) +
      Real.sqrt p * Real.sqrt (4 * A ^ 2 * d * H + 6 * A ^ 4 * m + c) ≤
    A ^ 2 + 2 * ((1 + d) * H + Real.sqrt F * Real.sqrt (2 * A ^ 2 * (1 + d) * H)) +
      Real.sqrt P * Real.sqrt (4 * A ^ 2 * d * H + 6 * A ^ 4 * F + c) := by
  have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm)
    (Real.sqrt_nonneg (2 * A ^ 2 * (1 + d) * H))
  have h2 := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (pow_nonneg (sq_nonneg A) 2))
  have h3 : 4 * A ^ 2 * d * H + 6 * A ^ 4 * m + c ≤
      4 * A ^ 2 * d * H + 6 * A ^ 4 * F + c := by
    nlinarith
  have h4 := mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt h3)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith
end AnalyticMMP.TerminalMetric

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Vanishing source Hessian and acceleration energies give an eventual background-action bound. -/
theorem eventually_background_positive_tensor_le
    {J : Type*} {l : Filter J}
    (g : J → SmoothRiemannianMetric I M) (m : J → M → ℝ)
    (μ : J → Measure M) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i = (riemannianVolumeMeasure I M (g i)).withDensity
      (fun x => ENNReal.ofReal (m i x)))
    (X φ : J → C^∞⟮I, M; ℝ⟯)
    (K : J → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : J → ℕ → C^∞⟮I, M; ℝ⟯)
    (S : J → (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    {A P F : ℝ}
    (hm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (m i))
    (hmpos : ∀ i, ∀ x, 0 < (m i) x)
    (hX : ∀ i, ∀ x, (g i).inner x (gradientFun (g i) (X i) x) (gradientFun (g i) (X i) x) ≤ A ^ 2)
    (hK : ∀ i, ∀ x, (g i).inner x ((K i) x) ((K i) x) ≤ A ^ 2)
    (hKd : ∀ i, ∀ x, divergence (LeviCivita (g i)) (K i) x = 0)
    (hχc : ∀ i, ∀ j, HasCompactSupport ((χ i) j : M → ℝ))
    (hχ0 : ∀ i, ∀ j x, 0 ≤ (χ i) j x)
    (hχ1 : ∀ i, ∀ j x, (χ i) j x ≤ 1)
    (hlim : ∀ i, ∀ᵐ x ∂(μ i), Tendsto (fun j => (χ i) j x) atTop (𝓝 1))
    (he : ∀ i, ∀ j, Integrable
      (fun x => (g i).inner x (gradientFun (g i) ((χ i) j) x) (gradientFun (g i) ((χ i) j) x)) (μ
      i))
    (he0 : ∀ i, Tendsto (fun j => ∫ x,
      (g i).inner x (gradientFun (g i) ((χ i) j) x) (gradientFun (g i) ((χ i) j) x) ∂(μ i)) atTop
      (𝓝 0))
    (hS : ∀ i, ∀ x, ((S i) x).IsPosSemidef)
    (hSB : ∀ i, AEStronglyMeasurable (fun x => (S i) x (gradG (g i) (X i) x) (gradG (g i) (X i)
      x)) (μ i))
    (hidentity : ∀ i, ∀ x, (S i) x (gradG (g i) (X i) x) (gradG (g i) (X i) x) =
      (g i).inner x (gradG (g i) (X i) x) (gradG (g i) (X i) x) -
        2 * metricRicciAt (g i) x (fun _ : Fin 2 => gradG (g i) (X i) x) -
        (hessFun (g i) (φ i) x (gradG (g i) (X i) x) (gradG (g i) (X i) x) + hessFun (g i) (φ i) x
      ((K i) x) ((K i) x)) / 2)
    (htr : ∀ i, Integrable (fun x => LinearMap.trace ℝ (TangentSpace I x)
      ((tangentMetricData (g i) x).metric.sharp.toLinearMap.comp ((S i) x))) (μ i))
    (hRic : ∀ i, Integrable (fun x => metricRicciAt (g i) x (fun _ : Fin 2 => gradG (g i) (X i)
      x)) (μ i))
    (hH : ∀ i, Integrable (fun x => normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x)) (μ i))
    (hmE : ∀ i, Integrable (fun x => (g i).inner x (gradientFun (g i) (m i) x) (gradientFun (g i)
      (m i) x) /
      ((m i) x) ^ 2) (μ i))
    (hφ : ∀ i, Integrable (fun x => (g i).inner x (gradientFun (g i) (φ i) x) (gradientFun (g i)
      (φ i) x)) (μ i))
    (hcB : ∀ i, Integrable (fun x =>
      (g i).inner x ((LeviCivita (g i)).toFun (gradG (g i) (X i)) x (gradG (g i) (X i) x))
        ((LeviCivita (g i)).toFun (gradG (g i) (X i)) x (gradG (g i) (X i) x))) (μ i))
    (hcK : ∀ i, Integrable (fun x => (g i).inner x ((LeviCivita (g i)).toFun (K i) x ((K i) x))
      ((LeviCivita (g i)).toFun (K i) x ((K i) x))) (μ i))
    (hφB : ∀ i, (∫ x, (g i).inner x (gradientFun (g i) (φ i) x)
      (gradientFun (g i) (φ i) x) ∂μ i) ≤ P)
    (hmB : ∀ i, (∫ x, (g i).inner x (gradientFun (g i) (m i) x)
      (gradientFun (g i) (m i) x) / (m i x) ^ 2 ∂μ i) ≤ F)
    (hH0 : Tendsto (fun i => ∫ x, normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x) ∂(μ i)) l (𝓝
      0))
    (hc0 : Tendsto (fun i => (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (gradG (g i) (X i)) x
      (gradG (g i) (X i) x))
      ((LeviCivita (g i)).toFun (gradG (g i) (X i)) x (gradG (g i) (X i) x)) ∂(μ i)) +
      (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (K i) x ((K i) x))
        ((LeviCivita (g i)).toFun (K i) x ((K i) x)) ∂(μ i))) l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ i in l,
      (∫ x, S i x (gradG (g i) (X i) x) (gradG (g i) (X i) x) ∂μ i) ≤
        A ^ 2 + Real.sqrt P * Real.sqrt (6 * A ^ 4 * F) + ε := by
  let Henergy : J → ℝ := fun i => ∫ x, normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x) ∂(μ i)
  let Cenergy : J → ℝ := fun i => (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (gradG (g i) (X
      i)) x (gradG (g i) (X i) x))
      ((LeviCivita (g i)).toFun (gradG (g i) (X i)) x (gradG (g i) (X i) x)) ∂(μ i)) +
      (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (K i) x ((K i) x))
        ((LeviCivita (g i)).toFun (K i) x ((K i) x)) ∂(μ i))
  let d := (Module.finrank ℝ E : ℝ)
  let e : J → ℝ := fun i =>
    A ^ 2 + 2 * ((1 + d) * Henergy i +
      Real.sqrt F * Real.sqrt (2 * A ^ 2 * (1 + d) * Henergy i)) +
      Real.sqrt P * Real.sqrt (4 * A ^ 2 * d * Henergy i + 6 * A ^ 4 * F + Cenergy i)
  have hb (i : J) :
      (∫ x, S i x (gradG (g i) (X i) x) (gradG (g i) (X i) x) ∂μ i) ≤ e i := by
    let ν : Measure M := (riemannianVolumeMeasure I M (g i)).withDensity
      (fun x => ENNReal.ofReal (m i x))
    have hν : μ i = ν := hμ i
    let : IsProbabilityMeasure ν := hν ▸ inferInstance
    have ht := integral_background_positive_tensor_le (g i) (hm i) (hmpos i)
      (X i) (φ i) (K i) (hX i) (hK i) (hKd i)
      (χ i) (hχc i) (hχ0 i) (hχ1 i)
      ((hμ i) ▸ hlim i) ((hμ i) ▸ he i) ((hμ i) ▸ he0 i)
      (S i) (hS i) ((hμ i) ▸ hSB i) (hidentity i)
      ((hμ i) ▸ htr i) ((hμ i) ▸ hRic i) ((hμ i) ▸ hH i)
      ((hμ i) ▸ hmE i) ((hμ i) ▸ hφ i) ((hμ i) ▸ hcB i) ((hμ i) ▸ hcK i)
    have ht0 := ht.2
    simp only [← hμ i] at ht0
    exact ht0.trans (background_bound_mono_energy (hφB i) (hmB i))
  have h₁ := hH0.const_mul (1 + d)
  have h₂ := (hH0.const_mul (2 * A ^ 2 * (1 + d))).sqrt.const_mul (Real.sqrt F)
  have h₃ := (((hH0.const_mul (4 * A ^ 2 * d)).add_const (6 * A ^ 4 * F)).add hc0).sqrt.const_mul
    (Real.sqrt P)
  have helim : Tendsto e l (𝓝 (A ^ 2 + Real.sqrt P * Real.sqrt (6 * A ^ 4 * F))) := by
    simpa only [e, Henergy, Cenergy, mul_zero, Real.sqrt_zero, add_zero, zero_add] using
      (((h₁.add h₂).const_mul 2).const_add (A ^ 2)).add h₃
  intro ε hε
  filter_upwards [helim.eventually_le_const (lt_add_of_pos_right _ hε)] with i hi
  exact (hb i).trans hi
end AnalyticMMP.TerminalMetric
