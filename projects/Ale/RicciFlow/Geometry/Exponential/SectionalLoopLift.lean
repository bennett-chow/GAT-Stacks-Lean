/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicPathLifting
import RicciFlow.Geometry.Exponential.IntrinsicRadialLength
import RicciFlow.Geometry.Exponential.SectionalRadius
import RicciFlow.Topology.Manifold.LocalDiffeomorph.LiftSmoothExtension

/-! # Closing two exponential branches by a short radial lift

Under the actual sectional bound, reverse the radial geodesic represented by
`z` and lift it starting at a second representative `y`. The endpoint lies over
the center, and the entire lift has radius at most `|y|+|z|`. This is the actual
loop endpoint used by the radial-frame comparison, without a covering assumption.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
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

/-- Sectional pinching produces the actual reverse radial lift and its loop
endpoint from two representatives of the same exponential image. -/
theorem exists_intrinsic_radial_reverse_lift
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {y z : E} (hsum : ‖y‖ + ‖z‖ < R)
    (himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z) :
    ∃ η : ℝ → E,
      isLiftOn (intrinsicFramedExp g hEnorm p)
        (fun t : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - t))
        (Metric.ball (0 : E) R) y 0 1 η ∧
      ContDiffOn ℝ 1 η (Icc (0 : ℝ) 1) ∧
      intrinsicFramedExp g hEnorm p (η 1) = p ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖η t‖ ≤ ‖y‖ + ‖z‖ := by
  let γ : ℝ → M := fun t => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - t)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (0 : ℝ) 1) := by
    apply ((contMDiffOn_univ.mp
      (intrinsicGeodesic_contMDiffOn g hEnorm p (normalFrame g p z))).comp
        (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => 1 - t) from
          (show ContDiff ℝ 1 (fun t : ℝ => 1 - t) by fun_prop).contMDiff)).contMDiffOn
  have hstart : intrinsicFramedExp g hEnorm p y = γ 0 := by
    calc
      intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z := himage
      _ = expMapIntrinsic g hEnorm p (normalFrame g p z) := intrinsicFrame_apply g hEnorm p z
      _ = γ 0 := by simp only [γ, sub_zero, expMapIntrinsic_def]
  have hlen : Manifold.pathELength I γ 0 1 = ENNReal.ofReal ‖z‖ :=
    pathELength_intrinsicRadial_reverse g hEnorm p z
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R) :=
    fun x => (intrinsicFrame_control_of_sectional_bound g hEnorm hK hsec p).2
      ⟨x, Metric.ball_subset_ball hR x.property⟩
  obtain ⟨η, hη, hc, hb⟩ := exists_isLiftOn_intrinsicFramedExp g hEnorm p zero_le_one
    hγ hstart (show Manifold.pathELength I γ 0 1 < ENNReal.ofReal (R - ‖y‖) by
      rw [hlen]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg z)).mpr (by linarith)) hloc
  refine ⟨η, hη, hc, ?_, ?_⟩
  · have h := (hη.2.2 1 ⟨zero_le_one, le_rfl⟩).2
    simpa only [γ, sub_self, intrinsicGeodesic_zero] using h
  · intro t ht
    have hm : Manifold.pathELength I γ 0 t ≤ ENNReal.ofReal ‖z‖ := by
      rw [← hlen]
      exact Manifold.pathELength_mono le_rfl ht.2
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (norm_nonneg z)] at hr
    exact (hb t ht).trans (add_le_add le_rfl hr)

/-- The same reverse radial lifting construction may be represented by a
globally smooth model curve, retaining every interval and endpoint property. -/
theorem exists_smooth_intrinsic_radial_reverse_lift
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {y z : E} (hsum : ‖y‖ + ‖z‖ < R)
    (himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z) :
    ∃ η : ℝ → E, ContDiff ℝ ∞ η ∧
      isLiftOn (intrinsicFramedExp g hEnorm p)
        (fun t : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - t))
        (Metric.ball (0 : E) R) y 0 1 η ∧
      intrinsicFramedExp g hEnorm p (η 1) = p ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖η t‖ ≤ ‖y‖ + ‖z‖ := by
  obtain ⟨η, hη, _, hp, hb⟩ :=
    exists_intrinsic_radial_reverse_lift g hEnorm hK hsec p hR hsum himage
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R) :=
    fun x => (intrinsicFrame_control_of_sectional_bound g hEnorm hK hsec p).2
      ⟨x, Metric.ball_subset_ball hR x.property⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - t)) :=
    (intrinsicGeodesic_contMDiff g hEnorm p (normalFrame g p z)).comp
      (show ContDiff ℝ ∞ (fun t : ℝ => 1 - t) by fun_prop).contMDiff
  obtain ⟨ζ, hζ, heq⟩ := hη.exists_contDiff_extension hloc hγ
  refine ⟨ζ, hζ, ⟨hζ.continuous.continuousOn, ?_, ?_⟩, ?_, ?_⟩
  · exact (heq ⟨le_rfl, zero_le_one⟩).trans hη.2.1
  · intro t ht
    rw [heq ht]
    exact hη.2.2 t ht
  · rw [heq ⟨zero_le_one, le_rfl⟩]
    exact hp
  · intro t ht
    rw [heq ht]
    exact hb t ht

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
