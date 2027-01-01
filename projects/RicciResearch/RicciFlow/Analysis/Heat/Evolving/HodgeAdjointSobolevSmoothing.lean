/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeAdjointSobolevCoreBound
import RicciFlow.Analysis.Operator.BoundedLinearLift

/-! Bounded all-order Sobolev lifts of the actual Hilbert adjoint on the
whole terminal L² space, constructed by extending its smooth dense core. -/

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
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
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

/-- The actual L² adjoint has a unique bounded lift to every positive
integer Sobolev space at the initial time. The inclusion identifies the
lift with that adjoint on all L² terminal data. -/
theorem exists_unique_oneFormHeatL2_adjoint_sobolev_lift (k : ℕ) :
    ∃! A : TensorL2 0 1 (g t) →L[ℝ] TensorHs (g s) 0 1 ((k + 1 : ℕ) : ℝ),
      (tensorHsToL2 (tensorResolventL2_isCompactOperator (g s) 0 1)
        (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp A =
          (oneFormHeatL2 g hst hg hflow).adjoint := by
  let J := tensorHsToL2 (tensorResolventL2_isCompactOperator (g s) 0 1)
    (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
  let B := (oneFormHeatL2 g hst hg hflow).adjoint
  have hJ : Function.Injective J := tensorHsToL2_injective _
  obtain ⟨C, hC, hbound⟩ :=
    exists_oneFormHeatL2_adjoint_sobolev_core_bound g hst hg hflow k
  obtain ⟨S, hS, _⟩ := ContinuousLinearMap.exists_unique_bounded_lift J
    (B.comp SmoothCcTensor.toL2) hJ hC hbound
  let A := SmoothCcTensor.extendL2 S
  have hA : J.comp A = B := by
    apply ContinuousLinearMap.ext
    intro u
    refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
    · exact isClosed_eq (J.continuous.comp A.continuous) B.continuous
    · intro T
      change J (A (SmoothCcTensor.toL2 T)) = B (SmoothCcTensor.toL2 T)
      rw [SmoothCcTensor.extendL2_apply_toL2]
      exact congrArg (fun Q : SmoothCcTensor (g t) 0 1 →L[ℝ] TensorL2 0 1 (g s) => Q T)
        hS.1
  refine ⟨A, hA, fun R hR => ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply hJ
  exact congrArg (fun Q : TensorL2 0 1 (g t) →L[ℝ] TensorL2 0 1 (g s) => Q u)
    (hR.trans hA.symm)

end RicciFlow.Analysis.Heat.Evolving
