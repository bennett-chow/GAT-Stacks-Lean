/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CompactGreen
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace

/-! # Ground-state transformation for the weighted connection energy

Writing a test section as `r W` isolates the nonnegative Dirichlet term
`r² |∇W|²` and replaces the other differentiated terms with the scalar potential
`-r Δₚr |W|²`. The identity applies to the global power barrier.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

omit [SigmaCompactSpace M] in
/-- Pointwise polarization of the squared covariant derivative of a scalar multiple. -/
theorem vectorDerivativePairing_smoothSmul (g : SmoothRiemannianMetric I M)
    (r : C^∞⟮I, M; ℝ⟯) (W : Vec) (x : M) :
    vectorDerivativePairing g (smoothSmul r r.contMDiff W) (smoothSmul r r.contMDiff W) x =
      r x ^ 2 * vectorDerivativePairing g W W x +
        g.inner x (gradFun g (r * vectorPairing g W W) x) (gradFun g r x) := by
  classical
  let q := vectorPairing g W W
  let U := smoothSmul (I := I) r r.contMDiff W
  let F := fun i => smoothOrthoFrame g x i x
  let A := (LeviCivita g) W x
  have hU (v : TangentSpace I x) : (LeviCivita g) U x v = r x • A v + mvfderiv I r x v • W x := by
    have hcov := (LeviCivita g).isCovariantDerivativeOnUniv.leibniz W.mdifferentiableAt
      ((r.contMDiff x).mdifferentiableAt (by simp))
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v) hcov
  have hq (v : TangentSpace I x) : mvfderiv I q x v = 2 * g.inner x (A v) (W x) := by
    have hh := (LeviCivita_isMetricCompatible g).mvfderiv_inner v
      W.mdifferentiableAt W.mdifferentiableAt
    change mvfderiv I (fun y => g.inner y (W y) (W y)) x v = _
    rw [hh, g.symm x (W x)]
    change g.inner x (A v) (W x) + g.inner x (A v) (W x) = _
    ring
  have hprod (v : TangentSpace I x) : mvfderiv I (r*q : C^∞⟮I, M; ℝ⟯) x v =
      r x * (2 * g.inner x (A v) (W x)) + q x * mvfderiv I r x v := by
    have hd := ((r.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt.mul
      ((q.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    change mfderiv I 𝓘(ℝ, ℝ) ((r : M → ℝ) * (q : M → ℝ)) x v = _
    rw [hd.mfderiv]
    change r x * mvfderiv I q x v + q x * mvfderiv I r x v = _
    rw [hq]
  change (∑ i, g.inner x ((LeviCivita g) U x (F i)) ((LeviCivita g) U x (F i))) =
    r x ^ 2 * (∑ i, g.inner x (A (F i)) (A (F i))) +
      g.inner x (gradFun g (r*q : C^∞⟮I, M; ℝ⟯) x) (gradFun g r x)
  rw [g_inner_eq_orthonormal_parseval_sum g x _ _ F (smoothOrthoFrame_orthonormal_at_center g x),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hU, inner_gradFun, inner_gradFun_right]
  change _ = r x ^ 2 * g.inner x (A (F i)) (A (F i)) +
    mvfderiv I (r*q : C^∞⟮I, M; ℝ⟯) x (F i) * mvfderiv I r x (F i)
  rw [hprod]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, g.symm x (W x) (A (F i))]
  change _ = _ + (_ + g.inner x (W x) (W x) * _) * _
  ring

/-- The weighted ground-state transform for a compactly supported smooth test field,
as an integral identity without boundary terms. -/
theorem vector_ground_state_transform (g : SmoothRiemannianMetric I M)
    (p r : C^∞⟮I, M; ℝ⟯) (W : Vec) (hW : HasCompactSupport W) :
    ∫ x, Real.exp (-p x) *
      (vectorDerivativePairing g (smoothSmul r r.contMDiff W) (smoothSmul r r.contMDiff W) x -
        r x ^ 2 * vectorDerivativePairing g W W x +
          r x * g.inner x (W x) (W x) * weightedLaplacian g p r x)
      ∂(riemannianVolumeMeasure I M g) = 0 := by
  let q := vectorPairing g W W
  have hu : HasCompactSupport (r * q : C^∞⟮I, M; ℝ⟯) :=
    HasCompactSupport.of_support_subset_isCompact hW fun x hx => by
      by_contra hn
      have hz : W x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hn
      exact hx (by change r x * g.inner x (W x) (W x) = 0; simp [hz])
  rw [← weighted_green_compact_test g p (r*q) r hu]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [vectorDerivativePairing_smoothSmul]
  change _ = Real.exp (-p x) * (r x * g.inner x (W x) (W x) * weightedLaplacian g p r x + _)
  change Real.exp (-p x) * ((r x ^ 2 * vectorDerivativePairing g W W x +
    g.inner x (gradFun g (r * q : C^∞⟮I, M; ℝ⟯) x) (gradFun g r x)) -
      r x ^ 2 * vectorDerivativePairing g W W x +
        r x * g.inner x (W x) (W x) * weightedLaplacian g p r x) = _
  ring

end BryantBlueprint
