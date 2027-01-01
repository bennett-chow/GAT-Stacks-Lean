/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SmoothSobolevHodgeEvolution
import RicciFlow.Analysis.Heat.Evolving.SobolevOneFormSolution

/-! Classical one-form heat evolution from arbitrary smooth initial data.
The pointwise equation follows from bounded Sobolev evaluation and the
actual smooth-core Hodge identity. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Sobolev RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Hodge RicciFlow.Geometry.Manifold
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Every smooth covector datum has a classical one-form heat evolution
on the whole prescribed positive-dimensional compact Ricci-flow interval.
Both the initial value and the pointwise rough-minus-Ricci equation refer
to actual smooth sections; no evolution or kernel is assumed. -/
theorem exists_oneForm_heat_solution_from_zero
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ∃ alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
      alpha 0 = η ∧ IsOneFormHeatSolution g 0 b alpha := by
  let q := g 0
  obtain ⟨F, hF0, _, hs, _, hd⟩ :=
    exists_smooth_sobolev_hodge_evolution g hb hg hflow q (compactCovariantTensor q η)
  refine ⟨fun r => compactTensorToCovariant q (F r), ?_,
    isOneFormHeatSolution_of_sobolev g q F hs hd⟩
  change compactTensorToCovariant q (F 0) = η
  rw [hF0, compactTensorToCovariant_compactCovariantTensor]

end RicciFlow.Analysis.Heat.Evolving
