/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicLiftDisplacement
import RicciFlow.Geometry.Exponential.IntrinsicShortLoop
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

/-! # Actual density of intrinsic geodesic loop vectors

Join the base point to the exponential image by an actual minimizing radial
geodesic, then lift its reverse from the specified vector. The lifted endpoint
is an actual loop vector within twice the base distance. This is the geometric
density input of Buser–Karcher 2.1.3, with a nonoptimal constant on the sectional
control radius. Neither a covering nor injectivity of the exponential is assumed.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Every vector with enough radial margin lies near an actual geodesic-loop
launch vector. The distance input is the actual intrinsic distance downstairs. -/
theorem exists_intrinsicShortLoop_near
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {v : E} {D : ℝ} (hD : 0 ≤ D)
    (hdist : Manifold.riemannianEDist I p (intrinsicFramedExp g hEnorm p v) ≤
      ENNReal.ofReal D) (hbudget : ‖v‖ + D < R) :
    ∃ a : IntrinsicShortLoop g hEnorm p R,
      ‖(a : E)‖ ≤ ‖v‖ + D ∧ ‖(a : E) - v‖ ≤ 2 * D := by
  change ∀ x : M, ∀ w : TangentSpace I x,
    ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)) at hEnorm
  have hfin : Manifold.riemannianEDist I p (intrinsicFramedExp g hEnorm p v) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist
  obtain ⟨w, hw, hwn⟩ := minExp_of_ne_top g hEnorm p
    (intrinsicFramedExp g hEnorm p v) hfin
  let z : E := (normalFrame g p).symm w
  have hzw : normalFrame g p z = w := (normalFrame g p).apply_symm_apply w
  have hzn : ‖z‖ =
      (Manifold.riemannianEDist I p (intrinsicFramedExp g hEnorm p v)).toReal := by
    rw [← normalFrame_sqrt g p z, hzw]
    exact hwn
  have hzD : ‖z‖ ≤ D := by
    rw [hzn]
    exact ENNReal.toReal_le_of_le_ofReal hD hdist
  have himage : intrinsicFramedExp g hEnorm p v = intrinsicFramedExp g hEnorm p z := by
    exact hw.symm.trans ((intrinsicFrame_apply g hEnorm p z).trans
      (congrArg (expMapIntrinsic g hEnorm p) hzw)).symm
  obtain ⟨η, hc, hη, hp, hb⟩ := exists_smooth_intrinsic_radial_reverse_lift
    g hEnorm hK hsec p hR (show ‖v‖ + ‖z‖ < R by linarith) himage
  let a : IntrinsicShortLoop g hEnorm p R :=
    ⟨η 1, (hb 1 ⟨zero_le_one, le_rfl⟩).trans_lt (by linarith), hp⟩
  refine ⟨a, (hb 1 ⟨zero_le_one, le_rfl⟩).trans (by linarith), ?_⟩
  exact (norm_intrinsic_radial_reverse_lift_sub_le g hEnorm hK hsec p hR hc hη).trans
    (by linarith)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
