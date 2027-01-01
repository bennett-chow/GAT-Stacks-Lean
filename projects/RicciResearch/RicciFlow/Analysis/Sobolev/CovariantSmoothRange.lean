/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantSmoothReconstruction

/-! A geometric L² covariant tensor with representatives in all positive
integer Sobolev spaces has an actual smooth tensor representative. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Membership in every positive integer spectral Sobolev range yields
an actual smooth covariant tensor with the prescribed geometric L² class.
Compatibility of the separate lifts follows from their common L² value. -/
theorem exists_smooth_covariant_of_positive_sobolev_lifts
    (q : SmoothRiemannianMetric I M) (s : ℕ) (u : TensorL2 0 s q)
    (h : ∀ n : ℕ, ∃ v : TensorHs q 0 s ((n + 1 : ℕ) : ℝ),
      tensorHsToL2 (tensorResolventL2_isCompactOperator q 0 s)
        (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) v = u) :
    ∃ S : SmoothCcTensor q 0 s, SmoothCcTensor.toL2 S = u := by
  choose w hw using h
  let hc := tensorResolventL2_isCompactOperator q 0 s
  let v (n : ℕ) := tensorHsInclusion (g := q) (r := 0) (s := s)
    (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (w n)
  have hcoeff (n : ℕ)
      (i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx q 0 s) :
      (v n).coeff i = tensorL2Coeff hc u i := by
    have he := congrArg (fun z : TensorL2 0 s q => tensorL2Coeff hc z i) (hw n)
    rw [tensorHsToL2_tensorL2Coeff] at he
    exact he
  have hv (n m : ℕ) (hnm : n ≤ m) :
      tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)) (v m) = v n := by
    ext i
    rw [tensorHsInclusion_coeff_apply, hcoeff, hcoeff]
  obtain ⟨S, hS⟩ := exists_smooth_of_compatible_covariant_sobolev q s v hv
  refine ⟨S, ?_⟩
  apply (tensorResolventHilbertEigenbasisSigma hc).repr.injective
  ext i
  change tensorL2Coeff hc (SmoothCcTensor.toL2 S) i = tensorL2Coeff hc u i
  calc
    _ = (ccTensorToHs q s ((0 : ℕ) : ℝ) S).coeff i := by
      rw [ccTensorToHs_coeff]
    _ = (v 0).coeff i := congrArg (fun z : TensorHs q 0 s ((0 : ℕ) : ℝ) => z.coeff i) (hS 0)
    _ = _ := hcoeff 0 i

end RicciFlow.Analysis.Sobolev
