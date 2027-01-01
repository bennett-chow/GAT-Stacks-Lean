/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvatureModelBase

/-! Native model identities used by the complete genuine curvature consumers. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry HermitianCurvatureModels
namespace HermitianCurvatureCandidates
universe uE uM

/-- The derivative of the genuine ramified square map on the one-dimensional model. -/
theorem squareMap_fderiv (z v : Z) :
    fderiv ℝ squareMap z v = (2 * z 0) • v := by
  let A : Z →L[ℂ] Z := (2 * z 0) • ContinuousLinearMap.id ℂ Z
  have hd : HasFDerivAt squareMap A z := by
    apply hasFDerivWithinAt_univ.mp
    apply (hasFDerivWithinAt_piLp 2).mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have he := (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 z (0 : Fin 1)).pow 2
    convert he.hasFDerivWithinAt using 1
    · funext u
      rfl
    · ext u
      simp [A, two_smul, two_mul]
  exact congrArg (fun T : Z →L[ℝ] Z => T v) (hd.restrictScalars ℝ).fderiv

/-- In the original model norm the square-map derivative has its exact quadratic norm. -/
theorem squareMap_fderiv_norm_sq (z v : Z) :
    ‖fderiv ℝ squareMap z v‖^2 = 4 * ‖z‖^2 * ‖v‖^2 := by
  rw [squareMap_fderiv, norm_smul, norm_mul, mul_pow, mul_pow]
  have hz : ‖z‖^2 = ‖z 0‖^2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [hz]
  norm_num

/-- Ramification is retained: the pullback curvature vanishes at zero and is positive away. -/
theorem pullback_model : HermitianLineCurvatureOriginal.PullbackModel := by
  have hs := squareMap_holomorphic.contDiff
  have hφ := q_smooth.comp (fun z =>
    (contMDiffOn_restrict_scalars squareMap_holomorphic.contMDiffOn).contMDiffAt
      (isOpen_univ.mem_nhds (mem_univ z)))
  obtain ⟨R, hR, he⟩ := expMetric_curvature (q ∘ squareMap) hφ
  have hp (z : Z) : R z = (ddC q (squareMap z)).compContinuousLinearMap
      (fderiv ℝ squareMap z) := by
    rw [he]
    exact ddC_pullback isOpen_univ isOpen_univ hs.contDiffOn (mapsTo_univ _ _)
      q_smooth.contDiff.contDiffOn (mem_univ z)
  have heval (z v : Z) : R z ![v, complexJ 1 v] = 8 * ‖z‖^2 * ‖v‖^2 := by
    have hj : fderiv ℝ squareMap z (complexJ 1 v) =
        complexJ 1 (fderiv ℝ squareMap z v) := by
      simp only [squareMap_fderiv, complexJ_apply]
      exact smul_comm _ _ _
    have ht : (fun i => fderiv ℝ squareMap z (![v, complexJ 1 v] i)) =
        ![fderiv ℝ squareMap z v, complexJ 1 (fderiv ℝ squareMap z v)] := by
      funext i
      fin_cases i
      · rfl
      · exact hj
    have hval := congrArg (fun T : RealForm 1 2 => T ![v, complexJ 1 v]) (hp z)
    change R z ![v, complexJ 1 v] =
      ddC q (squareMap z) (fun i => fderiv ℝ squareMap z (![v, complexJ 1 v] i)) at hval
    rw [hval, ht]
    exact (ddC_norm_sq (squareMap z) (fderiv ℝ squareMap z v)).trans (by
      rw [squareMap_fderiv_norm_sq]
      ring)
  refine ⟨R, hR, hp, heval, ?_, ?_⟩
  · apply (hp 0).trans
    apply ContinuousAlternatingMap.ext
    intro t
    change ddC q (squareMap 0) (fun i => fderiv ℝ squareMap 0 (t i)) = 0
    have hz : (fun i => fderiv ℝ squareMap 0 (t i)) = 0 := by
      funext i
      rw [squareMap_fderiv]
      simp
    rw [hz]
    simp
  · intro z hz v hv
    exact (heval z v).symm ▸ (by positivity : 0 < 8 * ‖z‖^2 * ‖v‖^2)
end HermitianCurvatureCandidates
