/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.FlatNoncollapsedVolume
import DifferentialGeometry.Geometry.Exponential.RadialFlat
import DifferentialGeometry.Geometry.Curvature.MetricPairing
import RicciFlow.Geometry.Metric.EuclideanModelIdentification
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-!
# A pointed Euclidean identification from flat volume growth

A complete connected flat manifold with positive Euclidean-order volume
growth at one point is globally Euclidean. The volume hypothesis produces
infinite injectivity radius. The actual exponential map, framed by an
orthonormal basis at that point, then supplies the pointed diffeomorphism
and its metric identity. Simple connectedness is not an input.
-/

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Geometry.Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Flatness and positive volume growth at one basepoint produce an actual
global Euclidean metric identification sending that basepoint to the origin.
The coefficient is uniform in radius; no injectivity or topology conclusion
is assumed. -/
theorem exists_pointed_euclidean_diffeomorph_of_flat_volume_growth
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (hflat : ∀ x : M, Tensor0SBundle.normSq0S g x 4 (metricRm04At g x) = 0)
    (p : M) {κ : ℝ} (hκ : 0 < κ)
    (hvol : ∀ r : ℝ, 0 < r → ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r)) :
    ∃ e : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      e p = 0 ∧ Diffeomorph.pullbackMetricCross euclideanMetric e = g := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let : @CompleteSpace M metricSpace.toUniformSpace := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hvol' : ∀ r : ℝ, 0 < r → ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g {y | riemannianEDist I p y < ENNReal.ofReal r} := by
    intro r hr
    simpa only [riemannianBallOf, riemannianEDistOf_eq_riemannianEDist g hEnorm]
      using hvol r hr
  have hinf := intrInjRadius_eq_top_of_flat_volume_growth g hEnorm hflat hκ p hvol'
  have hR : ∀ x (u v w : TangentSpace I x),
      riemannOp (LeviCivita g) x u v w = 0 := by
    intro x u v w
    have hz : metricRm04At g x = 0 :=
      (Tensor0SBundle.normSq0S_eq_zero_iff g x 4 _).mp (hflat x)
    by_contra hn
    have hp := g.pos x (riemannOp (LeviCivita g) x u v w) hn
    have hh := DifferentialGeometry.PDE.RicciFlow.metricRm04At_inner g x u v w
      (riemannOp (LeviCivita g) x u v w)
    rw [hz] at hh
    change 0 = g.inner x (riemannOp (LeviCivita g) x u v w)
      (riemannOp (LeviCivita g) x u v w) at hh
    linarith only [hp, hh]
  let F : E → M := fun z => expMapIntrinsic g hEnorm p (show TangentSpace I p from z)
  have hlocal : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ F :=
    expMapIntrinsic_isLocalDiffeomorph_of_riemannOp_eq_zero g hEnorm hR p
  have hinj : Function.Injective F := by
    intro u v huv
    let a : E := (normalFrame g p).symm u
    let b : E := (normalFrame g p).symm v
    let r := max ‖a‖ ‖b‖ + 1
    have hr : ENNReal.ofReal r < intrinsicInjRadius g hEnorm p := by
      rw [hinf]
      exact ENNReal.ofReal_lt_top
    have ha : a ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (le_max_left _ _).trans_lt (lt_add_one _)
    have hb : b ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (le_max_right _ _).trans_lt (lt_add_one _)
    have heq : intrinsicFramedExp g hEnorm p a = intrinsicFramedExp g hEnorm p b := by
      erw [intrinsicFrame_apply, intrinsicFrame_apply]
      have haU : normalFrame g p a = u := (normalFrame g p).apply_symm_apply u
      have hbV : normalFrame g p b = v := (normalFrame g p).apply_symm_apply v
      rw [haU, hbV]
      exact huv
    exact (normalFrame g p).symm.injective (intrinsicInjOn_ball g hEnorm p hr ha hb heq)
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨v, hv, _⟩ := hopf_rinow_expMapIntrinsic_surjective_minimizing g hEnorm p y
    exact ⟨v, hv⟩
  let d : E ≃ₘ⟮𝓘(ℝ, E), I⟯ M := hlocal.diffeomorphOfBijective ⟨hinj, hsurj⟩
  let A : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := (intrinsicFrameCLE g p).toDiffeomorph
  let e := A.trans d
  have he0 : e 0 = p := by
    change expMapIntrinsic g hEnorm p (intrinsicFrameCLE g p 0) = p
    rw [map_zero]
    exact expMapIntrinsic_zero g hEnorm p
  have hmetric : Diffeomorph.pullbackMetricCross g e = euclideanMetric := by
    rw [show e = A.trans d from rfl, ← Diffeomorph.pullbackMetricCross_trans]
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [Diffeomorph.pullbackMetricCross_inner, Diffeomorph.pullbackMetricCross_inner,
      euclideanMetric_inner]
    have hA (q : TangentSpace 𝓘(ℝ, E) z) :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) A z q = intrinsicFrameCLE g p q := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (intrinsicFrameCLE g p).toContinuousLinearMap z q = _
      rw [ContinuousLinearMap.fderiv]
      rfl
    rw [hA, hA]
    change g.inner (F (A z)) (mfderiv 𝓘(ℝ, E) I F (A z) (normalFrame g p v))
      (mfderiv 𝓘(ℝ, E) I F (A z) (normalFrame g p w)) = inner ℝ v w
    exact (expMapIntrinsic_mfderiv_inner_of_radial_curvature_zero g hEnorm p
      (normalFrame g p z) (normalFrame g p v) (normalFrame g p w)
      (fun t _ X => hR _ X _ _)).trans (normalFrame_inner g p v w)
  refine ⟨e.symm, ?_, Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hmetric⟩
  rw [← he0, e.symm_apply_apply]

end RicciFlow.Geometry.Exponential
