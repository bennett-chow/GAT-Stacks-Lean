/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.AbsoluteValueEnergy
import RicciFlow.Analysis.Manifold.CompactSobolevSmoothing
import RicciFlow.Analysis.Sobolev.GradientEnergyContinuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Finite actual energy, mass and entropy for compact locally Lipschitz tests -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Chartwise local Lipschitz regularity gives continuity in the original
manifold topology. -/
theorem continuous_of_chart_locallyLipschitz {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hcont := ((hf x).continuousOn.continuousAt
    ((isOpen_extChartAt_target (I := I) x).mem_nhds
      ((extChartAt I x).map_source (mem_extChartAt_source x)))).comp
        (continuousAt_extChartAt (I := I) x)
  apply hcont.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds
    (mem_extChartAt_source x)] with y hy
  exact congrArg f ((extChartAt I x).left_inv hy).symm

/-- A compact chartwise locally Lipschitz real function has finite actual
metric-gradient energy, without completeness or sign restrictions. -/
theorem integrable_gradient_energy_of_chart_locallyLipschitz
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) :
    Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g f x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have ha (α : M) : LocallyLipschitzOn (extChartAt I α).target
      ((fun y => |f y|) ∘ (extChartAt I α).symm) := locallyLipschitzOn_abs (hf α)
  have hca : HasCompactSupport (fun x => |f x|) := hc.comp_left (g := fun z : ℝ => |z|) (by simp)
  obtain ⟨S, hS, _, haS, v, hv, _, hei, hel⟩ :=
    exists_nonneg_smooth_compactSupport_uniform_gradient_approx g ha hca
      (fun x => abs_nonneg (f x)) isOpen_univ (subset_univ _)
  have he := (integral_weighted_gradient_energy_tendsto_of_common_support g hS
    (w := fun _ => (1 : ℝ)) continuous_const (Eventually.of_forall (fun _ => zero_le_one))
    (fun j => (hv j).1) (fun j => (hv j).2.1) haS hei hel).1
  simp only [one_mul] at he
  exact he.congr (ae_gradient_energy_abs_eq g hf)

/-- Compact chartwise locally Lipschitz real tests have finite actual gradient
energy, squared mass and squared entropy, including signed and zero tests. -/
theorem integrable_energy_mass_entropy (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) :
    Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g f x))
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    Integrable (fun x => f x ^ 2) (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfc := continuous_of_chart_locallyLipschitz hf
  refine ⟨integrable_gradient_energy_of_chart_locallyLipschitz g hf hc, ?_, ?_⟩
  · have hs : HasCompactSupport (fun x => f x ^ 2) :=
      hc.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)
    have ht : Continuous (fun x => f x ^ 2) := hfc.pow 2
    exact ht.integrable_of_hasCompactSupport (μ := μ) hs
  · have hs : HasCompactSupport (fun x => f x ^ 2 * Real.log (f x ^ 2)) :=
      hc.comp_left (g := fun z : ℝ => z ^ 2 * Real.log (z ^ 2)) (by norm_num)
    have ht : Continuous (fun x => f x ^ 2 * Real.log (f x ^ 2)) :=
      Real.continuous_mul_log.comp (hfc.pow 2)
    exact ht.integrable_of_hasCompactSupport (μ := μ) hs


end RicciFlow.Analysis.Sobolev
