/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Dominated continuity of actual moving-volume integrals -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open Bundle DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Integration
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A common fixed-volume majorant gives continuity of a signed integral
against the actual moving metric volume, including any time faces in the set. -/
theorem continuousOn_moving_integral_of_majorant
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ}
    (hg : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (f : ℝ → M → ℝ) (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    {W : M → ℝ} (hW : Integrable W (riemannianVolumeMeasure I M q))
    (hbound : ∀ t ∈ J, ∀ x, riemannianVolumeDensity q (g t) x * |f t x| ≤ W x) :
    ContinuousOn (fun t => ∫ x, f t x ∂riemannianVolumeMeasure I M (g t)) J := by
  let F := fun t x => riemannianVolumeDensity q (g t) x * f t x
  have hF : ContinuousOn (Function.uncurry F) (J ×ˢ univ) :=
    (riemannianVolumeDensity_family_continuousOn q g hg).mul hf
  have hm (t : ℝ) (ht : t ∈ J) :
      AEStronglyMeasurable (F t) (riemannianVolumeMeasure I M q) :=
    (hF.comp_continuous (f := fun x : M => (t, x))
      (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)).aestronglyMeasurable
  have hc : ContinuousOn (fun t => ∫ x, F t x ∂riemannianVolumeMeasure I M q) J :=
    continuousOn_of_dominated (μ := riemannianVolumeMeasure I M q) (F := F) hm
    (fun t ht => Eventually.of_forall fun x => by
      simpa only [F, Real.norm_eq_abs, abs_mul,
        abs_of_pos (riemannianVolumeDensity_pos q (g t) x)] using hbound t ht x) hW
    (Eventually.of_forall fun x => hF.comp (f := fun t : ℝ => (t, x))
      (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => ⟨ht, mem_univ x⟩))
  have heq (t : ℝ) : (∫ x, F t x ∂riemannianVolumeMeasure I M q) =
      ∫ x, f t x ∂riemannianVolumeMeasure I M (g t) := by
    simpa only [F, smul_eq_mul] using
      (integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g t) (f t)).symm
  simpa only [heq] using hc

end RicciFlow.Analysis.Integration
