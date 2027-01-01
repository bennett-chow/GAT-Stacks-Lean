/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeL2Row
import RicciFlow.Analysis.Sobolev.CovectorEvaluationRegularity

/-! The actual bounded directional heat evaluation varies smoothly with
the terminal point, measured in the operator norm on the initial L² space. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- Directional evaluation along any smooth source vector field is smooth
in operator norm. The proof uses all-order smoothing of the actual heat
propagator, rather than assuming regularity of a kernel. -/
theorem oneFormHeatEvaluationL2_contMDiff
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiff I 𝓘(ℝ, TensorL2 0 1 (g s) →L[ℝ] ℝ) ∞
      (fun x => oneFormHeatEvaluationL2 g hst hg hflow x (X x)) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have hz (x : M) : oneFormHeatEvaluationL2 g hst hg hflow x (X x) = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
      · exact isClosed_eq (oneFormHeatEvaluationL2 g hst hg hflow x (X x)).continuous
          continuous_const
      · intro S
        rw [oneFormHeatEvaluationL2_toL2,
          RicciFlow.Geometry.Manifold.covector_eq_zero_of_finrank_eq_zero hdim
            (oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) S) x)]
        rfl
    simpa only [hz] using (contMDiff_const (I := I) (c :=
      (0 : TensorL2 0 1 (g s) →L[ℝ] ℝ)))
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  rw [contMDiff_infty]
  intro n
  let k := Module.finrank ℝ E / 2 + 1 + n
  obtain ⟨A, hA, _⟩ := exists_unique_oneFormHeatL2_sobolev_extension
    g hst hg hflow (g t) k
  have he (x : M) : oneFormHeatEvaluationL2 g hst hg hflow x (X x) =
      (covectorHsEvaluation (g t) (k + 1) (by dsimp [k]; omega) X x).comp A := by
    apply ContinuousLinearMap.ext
    intro u
    refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
    · exact isClosed_eq (oneFormHeatEvaluationL2 g hst hg hflow x (X x)).continuous
        ((covectorHsEvaluation (g t) (k + 1) (by dsimp [k]; omega) X x).continuous.comp
          A.continuous)
    · intro S
      rw [oneFormHeatEvaluationL2_toL2, ContinuousLinearMap.comp_apply, hA S,
        covectorHsEvaluation_ccTensorToHs, compactCovariantTensor_apply_unit]
      rfl
  simp only [he]
  exact (covectorHsEvaluation_contMDiff (g t) n X).clm_comp contMDiff_const

end RicciFlow.Analysis.Heat.Evolving
