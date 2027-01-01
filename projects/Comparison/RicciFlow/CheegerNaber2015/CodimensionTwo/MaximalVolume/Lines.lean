import RicciFlow.CheegerNaber2015.CodimensionTwo.MaximalVolume.NoCut
import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CorayGradient
import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.BusemannSmooth
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.CurvatureNullity
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

/-! If every tangent vector minimizes from its own center, every direction is
the gradient of a parallel Busemann function. -/
noncomputable section
open Bundle Manifold Metric Set
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Topology
  Exponential Geodesic Variation BonnetMyers

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [ConnectedSpace M] in
/-- All unit geodesics are globally distance preserving when the minimizing domains at
all centers are full. The proof starts the segment at arbitrary real time. -/
theorem isometry_intrinsicGeodesic_of_full_segmentDom (g : SmoothRiemannianMetric I M)
    (hN : IsMetricNorm g) (hdom : ∀ x, SegmentDom g hN x = univ)
    (x : M) {u : TangentSpace I x} (hu : g.inner x u u = 1) :
    Isometry (intrinsicGeodesic g hN x u) := by
  let γ := intrinsicGeodesic g hN x u
  apply Isometry.of_dist_eq
  intro s t
  let w := curveVelocity (I := I) γ s
  let a := t - s
  have hγ : expMapIntrinsic g hN (γ s) (a • w) = γ t := by
    rw [expMapIntrinsic_def, intrinsicGeodesic_smul]
    have he := congrFun (intrinsicGeodesic_continuation g hN x u s) a
    simpa only [γ, w, a, curveVelocity, sub_add_cancel] using he.symm
  have hm : a • w ∈ SegmentDom g hN (γ s) := by rw [hdom]; trivial
  rw [mem_segmentDom, hγ, ← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at hm
  have hspeed : g.inner (γ s) w w = 1 := (intrinsicGeodesic_speedSq_eq g hN x u s).trans hu
  rw [gInner_smul_self, hspeed, mul_one, Real.sqrt_sq_eq_abs] at hm
  exact hm.symm.trans (abs_sub_comm t s)

/-- A complete Ricci-nonnegative manifold with full minimizing domains has zero
curvature, by applying the smooth Busemann splitting theorem in every tangent direction. -/
theorem riemannOp_eq_zero_of_full_segmentDom (g : SmoothRiemannianMetric I M)
    (hN : IsMetricNorm g) (hRic : RicciBoundedBelow g 0)
    (hdom : ∀ x, SegmentDom g hN x = univ) (x : M) (a b v : TangentSpace I x) :
    riemannOp (LeviCivita g) x a b v = 0 := by
  by_cases hv : v = 0
  · rw [hv, map_zero]
  let d := Real.sqrt (g.inner x v v)
  have hd : 0 < d := Real.sqrt_pos.mpr (g.pos x v hv)
  let u := d⁻¹ • v
  have hu : g.inner x u u = 1 := by
    dsimp only [u]
    rw [gInner_smul_self, ← Real.sq_sqrt (g.pos x v hv).le]
    change d⁻¹ ^ 2 * d ^ 2 = 1
    rw [← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
  let γ := intrinsicGeodesic g hN x u
  let c (t : ℝ≥0) := γ t
  let f := busemann c
  have hline : Isometry γ := isometry_intrinsicGeodesic_of_full_segmentDom g hN hdom x hu
  have hc : Isometry c := hline.comp NNReal.isometry_coe
  have hRic' (y : M) (z : TangentSpace I y) : 0 ≤ ricciTensor g y z z := by simpa using hRic y z
  have hs : ContMDiff I 𝓘(ℝ) ∞ f := busemann_contMDiff g hN hRic' hline
  have h0 : c 0 = x := intrinsicGeodesic_zero g hN x u
  have hf0 : f x = 0 := by simpa only [f, h0, NNReal.coe_zero] using busemann_ray hc 0
  have hgrad : gradientFun g f x = u :=
    gradient_busemann_eq_of_calibrated_intrinsic_ray g hN c hc x
      (hs.mdifferentiableAt (by simp)) u hu hc (fun t ht => by
        change f (γ t) = f x + t
        rw [hf0, zero_add]; exact busemann_ray hc ⟨t, ht⟩)
  have hp (y : M) (z : TangentSpace I y) :
      (LeviCivita g).toFun (fun q => gradFun g f q) y z = 0 := by
    let w := (LeviCivita g).toFun (fun q => gradFun g f q) y z
    have he : g.inner y w w = 0 := by
      rw [← hessFun_eq_cov_grad g hs y z w, busemann_hessian_eq_zero g hN hRic' hline y]
      rfl
    by_contra hne
    exact (g.pos y w hne).ne' he
  have hR := riemannOp_apply_eq_zero_of_covApply_eq_smul (LeviCivita g)
    (LeviCivita_torsion_eq_zero g) (Z := fun y => gradFun g f y)
    (gradFun_contMDiff_total_section g hs) (c := 0) (fun y z => by rw [hp, zero_smul]) x a b
  change riemannOp (LeviCivita g) x a b (gradientFun g f x) = 0 at hR
  rw [hgrad] at hR
  have hvu : d • u = v := by simp [u, hd.ne']
  rw [← hvu, map_smul, hR, smul_zero]

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
