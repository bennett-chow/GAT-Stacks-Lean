/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeIntervalSobolevSmoothing
import RicciFlow.Analysis.Sobolev.CovectorEvaluation
import RicciFlow.Geometry.Manifold.ZeroDimensionalCovectors

/-! Bounded terminal evaluation of the actual Hodge propagator follows
from its Sobolev smoothing, without using a scalar or bundle heat kernel. -/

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

/-- Directional evaluation of the actual propagator has a unique bounded
extension to initial L² data. The construction uses positive-time Sobolev
smoothing, with a separate proof in dimension zero. -/
theorem exists_unique_oneFormHeatEvaluationL2 (x : M) (v : TangentSpace I x) :
    ∃! Φ : TensorL2 0 1 (g s) →L[ℝ] ℝ, ∀ S : SmoothCcTensor (g s) 0 1,
      Φ (SmoothCcTensor.toL2 S) =
        oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) S) x (fun _ => v) := by
  have hex : ∃ Φ : TensorL2 0 1 (g s) →L[ℝ] ℝ, ∀ S : SmoothCcTensor (g s) 0 1,
      Φ (SmoothCcTensor.toL2 S) =
        oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) S) x (fun _ => v) := by
    by_cases hdim : Module.finrank ℝ E = 0
    · refine ⟨0, fun S => ?_⟩
      rw [RicciFlow.Geometry.Manifold.covector_eq_zero_of_finrank_eq_zero hdim
        (oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) S) x)]
      rfl
    let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x v
    let k := Module.finrank ℝ E / 2
    obtain ⟨A, hA, _⟩ := exists_unique_oneFormHeatL2_sobolev_extension
      g hst hg hflow (g t) k
    refine ⟨(covectorHsEvaluation (g t) (k + 1) le_rfl X x).comp A, fun S => ?_⟩
    rw [ContinuousLinearMap.comp_apply, hA S, covectorHsEvaluation_ccTensorToHs,
      compactCovariantTensor_apply_unit, hX]
    rfl
  obtain ⟨Φ, hΦ⟩ := hex
  refine ⟨Φ, hΦ, fun Ψ hΨ => ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
  · exact isClosed_eq Ψ.continuous Φ.continuous
  · intro S
    rw [hΨ S, hΦ S]

end RicciFlow.Analysis.Heat.Evolving
