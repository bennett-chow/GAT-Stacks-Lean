/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CutoffVectorField
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Compactly supported weighted divergence

For the actual measure m dVg with positive smooth m, ordinary geometric
divergence of m v supplies both integrability and vanishing integral.
The manifold need not be complete or compact.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compactly supported fields have integrable weighted divergence of zero integral. -/
theorem integral_weightedDivergence_eq_zero_of_hasCompactSupport
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hv : HasCompactSupport (v : (x : M) → TangentSpace I x)) :
    Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) ∧
    (∫ x, weightedDivergence g m v x
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) = 0 := by
  let mv := multiplySmoothVectorField (⟨m, hm⟩ : C^∞⟮I, M; ℝ⟯) v
  have hmv : HasCompactSupport (mv : (x : M) → TangentSpace I x) := by
    have hvE : HasCompactSupport (fun x : M => (v x : E)) := hv
    have hmE : HasCompactSupport (fun x : M => m x • (v x : E)) :=
      HasCompactSupport.smul_left (f := m) hvE
    exact hmE
  have hid (x : M) : m x * weightedDivergence g m v x = divergenceG g mv x := by
    rw [weightedDivergence_eq_div_smul_div g (hm.mdifferentiable (by simp) x)
      v.mdifferentiableAt (ne_of_gt (hmpos x))]
    rw [mul_div_cancel₀ _ (ne_of_gt (hmpos x))]
    exact divergence_levi_eq g mv x
  have hi : Integrable (divergenceG g mv) (riemannianVolumeMeasure I M g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (divergence_g_contMDiff g mv).continuous (hasCompactSupport_divergence_g g hmv)
  constructor
  · apply (integrable_withDensity_iff hm.continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).2
    simpa only [ENNReal.toReal_ofReal (le_of_lt (hmpos _)), mul_comm,
      hid] using hi
  · rw [integral_withDensity_eq_integral_toReal_smul
      hm.continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (le_of_lt (hmpos _)), smul_eq_mul, hid]
    exact integral_divergence_eq_zero_of_hasCompactSupport g mv hmv

end DifferentialGeometry.Integral.Measure
