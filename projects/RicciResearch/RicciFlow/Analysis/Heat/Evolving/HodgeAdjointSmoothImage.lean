/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeAdjointSobolevSmoothing
import RicciFlow.Analysis.Sobolev.CovariantSmoothRange
import RicciFlow.Analysis.Sobolev.ZeroDimensionalCovectorL2

/-! The actual Hilbert adjoint of the geometric Hodge propagator maps all
terminal L² data to unique smooth one-form representatives at the initial time. -/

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

/-- At every positive time separation, the actual Hilbert adjoint has a
unique smooth covector representative for every terminal L² datum. This
includes zero-dimensional closed manifolds. -/
theorem oneFormHeatL2_adjoint_has_unique_smooth_representative
    (u : TensorL2 0 1 (g t)) :
    ∃! η : Tensor0SField (I := I) (M := M) ∞ 1,
      SmoothCcTensor.toL2 (compactCovariantTensor (g s) η) =
        (oneFormHeatL2 g hst hg hflow).adjoint u := by
  have hex : ∃ η : Tensor0SField (I := I) (M := M) ∞ 1,
      SmoothCcTensor.toL2 (compactCovariantTensor (g s) η) =
        (oneFormHeatL2 g hst hg hflow).adjoint u := by
    by_cases hdim : Module.finrank ℝ E = 0
    · refine ⟨0, ?_⟩
      exact (covectorL2_eq_zero_of_finrank_eq_zero (g s) hdim _).trans
        (covectorL2_eq_zero_of_finrank_eq_zero (g s) hdim _).symm
    let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    have hlift (n : ℕ) : ∃ v : TensorHs (g s) 0 1 ((n + 1 : ℕ) : ℝ),
        tensorHsToL2 (tensorResolventL2_isCompactOperator (g s) 0 1)
          (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) v =
            (oneFormHeatL2 g hst hg hflow).adjoint u := by
      obtain ⟨A, hA, _⟩ := exists_unique_oneFormHeatL2_adjoint_sobolev_lift g hst hg hflow n
      exact ⟨A u, congrArg
        (fun B : TensorL2 0 1 (g t) →L[ℝ] TensorL2 0 1 (g s) => B u) hA⟩
    obtain ⟨S, hS⟩ := exists_smooth_covariant_of_positive_sobolev_lifts (g s) 1
      ((oneFormHeatL2 g hst hg hflow).adjoint u) hlift
    refine ⟨compactTensorToCovariant (g s) S, ?_⟩
    rw [compactCovariantTensor_compactTensorToCovariant]
    exact hS
  obtain ⟨η, hη⟩ := hex
  refine ⟨η, hη, fun ζ hζ => ?_⟩
  have he := SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
    (compactCovariantTensor (g s) ζ) (compactCovariantTensor (g s) η) (hζ.trans hη.symm)
  have h := congrArg (compactTensorToCovariant (g s)) he
  simpa only [compactTensorToCovariant_compactCovariantTensor] using h

end RicciFlow.Analysis.Heat.Evolving
