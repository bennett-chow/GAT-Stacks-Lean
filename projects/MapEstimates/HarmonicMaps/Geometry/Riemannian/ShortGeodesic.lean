/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The reservation applies only to original additions. This proof uses and adapts
DifferentialGeometry at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
Geometry/Metric/MinimizingLog.lean and Geometry/Metric/ShortGeodesic.lean.
Adapted material remains under Apache License 2.0. See
LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream source is relicensed.
-/
import HarmonicMaps.Geometry.Riemannian.DiagonalExponential
import HarmonicMaps.Geometry.Riemannian.GeodesicVariationBounds
import HarmonicMaps.Geometry.Riemannian.DistanceHessianBounds
import DifferentialGeometry.Geometry.Metric.ShortGeodesic
import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Intrinsic
import HarmonicMaps.Geometry.Riemannian.SectionalJacobiBounds
import DifferentialGeometry.Topology.Manifold.CurveExtension
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Smooth canonical short geodesics and actual endpoint energy bounds

Actual intrinsic injectivity identifies the existing minimizing logarithm with
the local inverse of the diagonal exponential. This yields joint smoothness
of the same canonical short geodesic on a prescribed short-pair window.
Sectional curvature supplies the required nonconjugacy at short speed, and
compactness gives a positive intrinsic-radius window without an optimal value.

A smooth curve realizes arbitrary endpoint tangent vectors inside that window,
so the actual canonical endpoint differential satisfies the weighted Jacobi
bound, including coincident endpoints. For actual smooth endpoint curves, the
same canonical family has transverse integrated energy at most twice the sum
of the endpoint energies at any parameter. Smoothness, speed, integrability,
and endpoint-field identities are derived. No target-valued Sobolev rectangle,
collar extension, or full Luckhaus interpolation is asserted here.
-/

section
noncomputable section
open Bundle Filter Function Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : M → Type _)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- Compactness supplies a positive lower bound for the actual intrinsic
injectivity radius, without selecting an unproved numerical radius. -/
theorem exists_pos_lt_intrinsicInjRadius_of_compact
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : M,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p := by
  obtain ⟨ε, hε, hdiag⟩ := exists_uniform_diagExp_injective g hEnorm
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro p
  have hmem : ENNReal.ofReal ε ∈
      intrinsicInjRadiusSet (I := I) g hEnorm p := by
    change InjOn (intrinsicFramedExp (I := I) g hEnorm p)
      (Metric.eball (0 : E) (ENNReal.ofReal ε))
    rw [Metric.eball_ofReal]
    intro u hu v hv huv
    have hule : Real.sqrt (g.inner p
        (normalFrame (I := I) g p u)
        (normalFrame (I := I) g p u)) ≤ ε := by
      rw [normalFrame_sqrt]
      exact (by simpa only [Metric.mem_ball, dist_zero_right] using hu : ‖u‖ < ε).le
    have hvle : Real.sqrt (g.inner p
        (normalFrame (I := I) g p v)
        (normalFrame (I := I) g p v)) ≤ ε := by
      rw [normalFrame_sqrt]
      exact (by simpa only [Metric.mem_ball, dist_zero_right] using hv : ‖v‖ < ε).le
    have heq : (⟨p, normalFrame (I := I) g p u⟩ :
        TangentBundle I M) = ⟨p, normalFrame (I := I) g p v⟩ := by
      have hpair : diagExp g hEnorm
          (⟨p, normalFrame (I := I) g p u⟩ : TangentBundle I M) =
          diagExp g hEnorm
            (⟨p, normalFrame (I := I) g p v⟩ : TangentBundle I M) :=
        Prod.ext rfl huv
      exact hdiag hule hvle hpair
    apply (normalFrame (I := I) g p).injective
    exact congrArg (fun z : TangentBundle I M => (z.snd : E)) heq
  have hhalf : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)
  exact hhalf.trans_le
    (le_intrInjRadius (I := I) g hEnorm p hmem)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem isOpen_intrinsic_pair_window (ρ : ℝ) :
    IsOpen {y : M × M | riemannianEDist I y.1 y.2 < ENNReal.ofReal ρ} := by
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  change IsOpen {y : M × M | edist y.1 y.2 < ENNReal.ofReal ρ}
  exact isOpen_lt (continuous_fst.edist continuous_snd) continuous_const

omit [T2Space (TangentBundle I M)] in
private theorem injOn_diagExp_of_intrinsic_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {ρ : ℝ} (hinj : ∀ p : M,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p) :
    InjOn (diagExp (I := I) g hEnorm)
      {z : TangentBundle I M | Real.sqrt (g.inner z.proj z.snd z.snd) < ρ} := by
  rintro ⟨p, u⟩ hu ⟨q, v⟩ hv huv
  have hp : p = q := congrArg Prod.fst huv
  subst q
  have hexp : expMap (I := I) g p u = expMap (I := I) g p v := by
    rw [expMap_eq_expMapIntrinsic g hEnorm p]
    exact congrArg Prod.snd huv
  have hvec : u = v :=
    injOn_expMap_ball_of_intrinsicInjRadius g hEnorm p (hinj p) hu hv hexp
  cases hvec
  rfl

/-- On a prescribed intrinsic distance window, the actual minimizing logarithm
is jointly smooth if the actual fiber exponential is nonconjugate on the
corresponding metric-length ball and that ball lies below intrinsic injectivity.
The smooth local inverse is constructed, not supplied. -/
theorem contMDiffOn_minimizingDiagLog_of_intrinsic_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {ρ : ℝ} (hinj : ∀ p : M,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hvertical : ∀ (p : M) (u : TangentSpace I p),
      Real.sqrt (g.inner p u u) < ρ →
      Injective (mfderiv 𝓘(ℝ, E) I
        (fun w : E => expMapIntrinsic (I := I) g hEnorm p w) u)) :
    ContMDiffOn (I.prod I) I.tangent ∞ (minimizingDiagLog g hEnorm)
      {y : M × M | riemannianEDist I y.1 y.2 < ENNReal.ofReal ρ} := by
  intro y hy
  have hfin : riemannianEDist I y.1 y.2 ≠ ⊤ := ne_top_of_lt hy
  let z : TangentBundle I M := minimizingDiagLog g hEnorm y
  have hz : Real.sqrt (g.inner z.proj z.snd z.snd) < ρ := by
    change Real.sqrt (g.inner y.1 (minimizingLog g hEnorm y.1 y.2)
      (minimizingLog g hEnorm y.1 y.2)) < ρ
    rw [minimizingLog_norm g hEnorm hfin]
    exact ENNReal.toReal_lt_of_lt_ofReal hy
  have hzy : diagExp (I := I) g hEnorm z = y := by
    change (y.1, expMapIntrinsic (I := I) g hEnorm y.1
      (minimizingLog g hEnorm y.1 y.2)) = y
    rw [minimizingLog_exp g hEnorm hfin]
  have hloc : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (diagExp (I := I) g hEnorm) z :=
    isLocalDiffeomorphAt_diagExp_of_injective_fiber g hEnorm z.proj z.snd
      (hvertical z.proj z.snd hz)
  let B := hloc.localInverse
  have hB : ContMDiffAt (I.prod I) I.tangent ∞ B y := by
    simpa only [hzy] using hloc.contMDiffAt_localInverse
  have hBz : B y = z := by
    rw [← hzy]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hsmallB : ∀ᶠ y' in 𝓝 y,
      Real.sqrt (g.inner (B y').proj (B y').snd (B y').snd) < ρ := by
    have hnorm : ContinuousAt (fun y' : M × M =>
        Real.sqrt (g.inner (B y').proj (B y').snd (B y').snd)) y :=
      (metricQuad_cont g).sqrt.continuousAt.comp hB.continuousAt
    apply hnorm.eventually (gt_mem_nhds ?_)
    change Real.sqrt (g.inner (B y).proj (B y).snd (B y).snd) < ρ
    rw [hBz]
    exact hz
  have hsmallD : ∀ᶠ y' in 𝓝 y,
      riemannianEDist I y'.1 y'.2 < ENNReal.ofReal ρ :=
    (isOpen_intrinsic_pair_window (I := I) ρ).mem_nhds hy
  have hright : ∀ᶠ y' in 𝓝 y,
      diagExp (I := I) g hEnorm (B y') = y' := by
    simpa only [hzy, Filter.EventuallyEq, Function.comp_apply, id_eq] using
      hloc.localInverse_eventuallyEq_right
  have heq : minimizingDiagLog g hEnorm =ᶠ[𝓝 y] B := by
    filter_upwards [hsmallB, hsmallD, hright] with y' hyB hyD hyr
    have hyfin : riemannianEDist I y'.1 y'.2 ≠ ⊤ := ne_top_of_lt hyD
    apply injOn_diagExp_of_intrinsic_radius g hEnorm hinj
    · change Real.sqrt (g.inner y'.1 (minimizingLog g hEnorm y'.1 y'.2)
        (minimizingLog g hEnorm y'.1 y'.2)) < ρ
      rw [minimizingLog_norm g hEnorm hyfin]
      exact ENNReal.toReal_lt_of_lt_ofReal hyD
    · exact hyB
    · rw [hyr]
      change (y'.1, expMapIntrinsic (I := I) g hEnorm y'.1
        (minimizingLog g hEnorm y'.1 y'.2)) = y'
      rw [minimizingLog_exp g hEnorm hyfin]
  exact (hB.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- The existing endpoint-selected complete geodesic is jointly smooth in both
endpoints and every real time on the prescribed short-pair window. The
conclusion concerns the same canonical choice used by shortGeodesic_zero,
shortGeodesic_one, shortGeodesic_self, and shortGeodesic_speed. -/
theorem contMDiffOn_shortGeodesic_of_intrinsic_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {ρ : ℝ} (hinj : ∀ p : M,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hvertical : ∀ (p : M) (u : TangentSpace I p),
      Real.sqrt (g.inner p u u) < ρ →
      Injective (mfderiv 𝓘(ℝ, E) I
        (fun w : E => expMapIntrinsic (I := I) g hEnorm p w) u)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞
      (fun z : ℝ × (M × M) => shortGeodesic g hEnorm z.2.1 z.2.2 z.1)
      {z : ℝ × (M × M) | riemannianEDist I z.2.1 z.2.2 < ENNReal.ofReal ρ} := by
  have hlog := contMDiffOn_minimizingDiagLog_of_intrinsic_radius g hEnorm hinj hvertical
  let S : ℝ × (M × M) → TangentBundle I M := fun z =>
    TotalSpace.mk' E z.2.1 (z.1 • minimizingLog g hEnorm z.2.1 z.2.2)
  have hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) I.tangent ∞ S
      {z : ℝ × (M × M) | riemannianEDist I z.2.1 z.2.2 < ENNReal.ofReal ρ} :=
    contMDiff_tangent_scaling.comp_contMDiffOn
      (contMDiff_fst.contMDiffOn.prodMk
        (hlog.comp contMDiff_snd.contMDiffOn (fun _ hz => hz)))
  apply ((contMDiff_totalExpMapIntrinsic g hEnorm).comp_contMDiffOn hS).congr
  intro z _
  exact shortGeodesic_eq_exp g hEnorm z.2.1 z.2.2 z.1

omit [T2Space (TangentBundle I M)] in
private theorem injective_exp_fiber_of_short_sectional_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hsmall : K ^ 2 * ρ ^ 2 < (Real.pi / 2) ^ 2)
    (hsec : ∀ (p : M) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    (p : M) (u : TangentSpace I p) (hu : Real.sqrt (g.inner p u u) < ρ) :
    Injective (mfderiv 𝓘(ℝ, E) I
      (fun w : E => expMapIntrinsic (I := I) g hEnorm p w) u) := by
  have hlen : g.inner p u u ≤ ρ ^ 2 := by
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg (g.inner p u u)) hρ.le).mpr hu.le
    rwa [Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g p u)] at hsq
  have hKu : K ^ 2 * g.inner p u u < (Real.pi / 2) ^ 2 :=
    (mul_le_mul_of_nonneg_left hlen (pow_nonneg hK 2)).trans_lt hsmall
  have hdom : u ∈ expDomain (I := I) g p := by
    rw [expDomain_eq_univ_of_completeSpace g hEnorm p]
    exact mem_univ _
  have hinj := injective_mfderiv_expMap_of_curvature_upper_bound g p (u : E) hdom
    hKu (by
      rw [radialCurve_eq_intrinsicGeodesic g hEnorm p u]
      intro t _ Z
      exact (abs_le.mp
        (intrinsicGeodesic_abs_curvature_le_speedSq g hEnorm p u
          (hsec (intrinsicGeodesic (I := I) g hEnorm p u t)) Z)).2)
  have heq : (fun w : E => expMapIntrinsic (I := I) g hEnorm p w) =
      (fun w : E => expMap (I := I) g p w) := by
    funext w
    exact (congrFun (expMap_eq_expMapIntrinsic g hEnorm p) w).symm
  rw [heq]
  exact hinj

/-- Global sectional control and the genuine intrinsic injectivity radius give
smoothness of the actual minimizing logarithm on the requested radius window.
The curvature-length condition includes zero initial vectors and K = 0. -/
theorem contMDiffOn_minimizingDiagLog_of_sectional_intrinsic_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hsmall : K ^ 2 * ρ ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : ∀ p : M,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : M) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2) :
    ContMDiffOn (I.prod I) I.tangent ∞ (minimizingDiagLog g hEnorm)
      {y : M × M | riemannianEDist I y.1 y.2 < ENNReal.ofReal ρ} :=
  contMDiffOn_minimizingDiagLog_of_intrinsic_radius g hEnorm hinj
    (injective_exp_fiber_of_short_sectional_bound g hEnorm hK hρ hsmall hsec)

/-- The canonical short geodesic is smooth on every real time and every pair
with intrinsic distance less than the prescribed radius. The radius is supplied
before the endpoints, with genuine curvature and intrinsic injectivity inputs. -/
theorem contMDiffOn_shortGeodesic_of_sectional_intrinsic_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hsmall : K ^ 2 * ρ ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : ∀ p : M,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : M) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞
      (fun z : ℝ × (M × M) => shortGeodesic g hEnorm z.2.1 z.2.2 z.1)
      {z : ℝ × (M × M) | riemannianEDist I z.2.1 z.2.2 < ENNReal.ofReal ρ} :=
  contMDiffOn_shortGeodesic_of_intrinsic_radius g hEnorm hinj
    (injective_exp_fiber_of_short_sectional_bound g hEnorm hK hρ hsmall hsec)

end DifferentialGeometry.Geometry

end
end

section
noncomputable section
open Bundle Filter Function Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : M → Type _)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- The actual endpoint differential of the canonical short geodesic satisfies
the weighted two-endpoint estimate on the unit time interval. Norms are the
actual metric lengths, written as square roots of the metric quadratic form.
The parameter bound is uniform over the prescribed intrinsic short-pair window;
the proof also covers coincident endpoints without dividing by their distance. -/
theorem shortGeodesic_mfderiv_norm_le_two_endpoint_interpolation
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hshort : K * ρ ≤ 1 / 2)
    (hinj : ∀ p : M,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : M) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    (p q : M) (hpq : riemannianEDist I p q < ENNReal.ofReal ρ)
    (A : TangentSpace I p) (B : TangentSpace I q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (g.inner (shortGeodesic g hEnorm p q t)
      (mfderiv (I.prod I) I
        (fun y : M × M => shortGeodesic g hEnorm y.1 y.2 t) (p, q) (A, B))
      (mfderiv (I.prod I) I
        (fun y : M × M => shortGeodesic g hEnorm y.1 y.2 t) (p, q) (A, B))) ≤
      2 * ((1 - t) * Real.sqrt (g.inner p A A) +
        t * Real.sqrt (g.inner q B B)) := by
  have hKρ : 0 ≤ K * ρ := mul_nonneg hK hρ.le
  have hsq := mul_self_le_mul_self hKρ hshort
  have hsmall : K ^ 2 * ρ ^ 2 < (Real.pi / 2) ^ 2 := by
    have hcap : K ^ 2 * ρ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hsq]
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact hcap.trans_lt
      ((sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (half_pos Real.pi_pos).le).mpr hpi)
  let D : Set (M × M) :=
    {y : M × M | riemannianEDist I y.1 y.2 < ENNReal.ofReal ρ}
  have hD : IsOpen D := by
    let : PseudoEMetricSpace M := .ofRiemannianMetric I M
    change IsOpen {y : M × M | edist y.1 y.2 < ENNReal.ofReal ρ}
    exact isOpen_lt (continuous_fst.edist continuous_snd) continuous_const
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞
      (fun z : ℝ × (M × M) => shortGeodesic g hEnorm z.2.1 z.2.2 z.1)
      (Prod.snd ⁻¹' D) :=
    contMDiffOn_shortGeodesic_of_sectional_intrinsic_radius
      g hEnorm hK hρ hsmall hinj hsec
  obtain ⟨β, hβ, hβD, hβv⟩ :=
    exists_contMDiff_curve_with_velocity_range_subset
      (I := I.prod I) (x := (p, q)) BoundarylessManifold.isInteriorPoint
      (show TangentSpace (I.prod I) (p, q) from (A, B)) (hD.mem_nhds hpq)
  have hβ0 : β 0 = (p, q) := congrArg (fun z : TangentBundle (I.prod I) (M × M) =>
    z.proj) hβv
  have hβ1 : (mfderiv 𝓘(ℝ, ℝ) (I.prod I) β 0 (1 : ℝ) : E × E) = (A, B) := by
    have hv := congrArg
      (fun z : TangentBundle (I.prod I) (M × M) => (z.snd : E × E)) hβv
    change (mfderiv 𝓘(ℝ, ℝ) (I.prod I) β 0 (1 : ℝ) : E × E) = (A, B) at hv
    exact hv
  have hβpoint (s : ℝ) : riemannianEDist I (β s).1 (β s).2 < ENNReal.ofReal ρ :=
    hβD (mem_range_self s)
  let F : ℝ → ℝ → M := fun s r => shortGeodesic g hEnorm (β s).1 (β s).2 r
  have hFsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun z : ℝ × ℝ => F z.1 z.2) := by
    exact hG.comp_contMDiff
      (contMDiff_snd.prodMk (hβ.comp contMDiff_fst)) (fun z => hβpoint z.1)
  have hF : IsSmoothVariation (I := I) F := hFsm.of_le (by norm_num)
  have hgeo (s : ℝ) : IsGeodesic (I := I) g (F s) :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm (β s).1
      (minimizingLog g hEnorm (β s).1 (β s).2)
  have hlen : g.inner (β 0).1 (minimizingLog g hEnorm (β 0).1 (β 0).2)
      (minimizingLog g hEnorm (β 0).1 (β 0).2) ≤ ρ ^ 2 := by
    have hroot : Real.sqrt (g.inner (β 0).1
        (minimizingLog g hEnorm (β 0).1 (β 0).2)
        (minimizingLog g hEnorm (β 0).1 (β 0).2)) < ρ := by
      rw [minimizingLog_norm g hEnorm (ne_top_of_lt (hβpoint 0))]
      exact ENNReal.toReal_lt_of_lt_ofReal (hβpoint 0)
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) hρ.le).mpr hroot.le
    rwa [Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g _ _)] at hs
  have hspeed : ∀ r ∈ Icc (0 : ℝ) 1,
      g.inner (F 0 r) (curveVelocity (I := I) (F 0) r)
        (curveVelocity (I := I) (F 0) r) ≤ ρ ^ 2 := by
    intro r _
    exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm (β 0).1
      (minimizingLog g hEnorm (β 0).1 (β 0).2) r).trans_le hlen
  have hbound := geodesic_variation_norm_le_two_endpoint_interpolation
    g F hF hgeo hK hρ.le hshort (fun r _ => hsec (F 0 r)) hspeed ht
  have hcentral (r : ℝ) : F 0 r = shortGeodesic g hEnorm p q r := by
    change shortGeodesic g hEnorm (β 0).1 (β 0).2 r = _
    rw [hβ0]
  have hJ (r : ℝ) : (varFst (I := I) F 0 r : E) =
      (mfderiv (I.prod I) I
        (fun y : M × M => shortGeodesic g hEnorm y.1 y.2 r) (p, q) (A, B) : E) := by
    have hGr : ContMDiffOn (I.prod I) I ∞
        (fun y : M × M => shortGeodesic g hEnorm y.1 y.2 r) D :=
      hG.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hy => hy)
    have hGr_at : MDifferentiableAt (I.prod I) I
        (fun y : M × M => shortGeodesic g hEnorm y.1 y.2 r) (p, q) :=
      ((hGr (p, q) hpq).contMDiffAt (hD.mem_nhds hpq)).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp_apply_of_eq (0 : ℝ) hGr_at
      (hβ.contMDiffAt.mdifferentiableAt (by simp)) hβ0 (1 : ℝ)
    change (mfderiv 𝓘(ℝ, ℝ) I
        (fun s => shortGeodesic g hEnorm (β s).1 (β s).2 r) 0 (1 : ℝ) : E) =
      (mfderiv (I.prod I) I
        (fun y : M × M => shortGeodesic g hEnorm y.1 y.2 r) (p, q)
        (mfderiv 𝓘(ℝ, ℝ) (I.prod I) β 0 (1 : ℝ)) : E) at hchain
    rw [hβ1] at hchain
    exact hchain
  have hF0 : (fun s : ℝ => F s 0) = Prod.fst ∘ β := by
    funext s
    exact shortGeodesic_zero g hEnorm (β s).1 (β s).2
  have hF1 : (fun s : ℝ => F s 1) = Prod.snd ∘ β := by
    funext s
    exact shortGeodesic_one g hEnorm (ne_top_of_lt (hβpoint s))
  have hJ0 : (varFst (I := I) F 0 0 : E) = (A : E) := by
    change (mfderiv 𝓘(ℝ, ℝ) I (fun s => F s 0) 0 (1 : ℝ) : E) = A
    rw [hF0]
    have hchain := mfderiv_comp_apply_of_eq (0 : ℝ)
      (mdifferentiableAt_fst (I := I) (I' := I) (x := (p, q)))
      (hβ.contMDiffAt.mdifferentiableAt (by simp)) hβ0 (1 : ℝ)
    simpa only [mfderiv_fst, hβ1, ContinuousLinearMap.coe_fst'] using! hchain
  have hJ1 : (varFst (I := I) F 0 1 : E) = (B : E) := by
    change (mfderiv 𝓘(ℝ, ℝ) I (fun s => F s 1) 0 (1 : ℝ) : E) = B
    rw [hF1]
    have hchain := mfderiv_comp_apply_of_eq (0 : ℝ)
      (mdifferentiableAt_snd (I := I) (I' := I) (x := (p, q)))
      (hβ.contMDiffAt.mdifferentiableAt (by simp)) hβ0 (1 : ℝ)
    simpa only [mfderiv_snd, hβ1, ContinuousLinearMap.coe_snd'] using! hchain
  let Q : TangentBundle I M → ℝ := fun z => Real.sqrt (g.inner z.proj z.snd z.snd)
  have hQt : Real.sqrt (g.inner (F 0 t)
      (varFst (I := I) F 0 t) (varFst (I := I) F 0 t)) =
      Real.sqrt (g.inner (shortGeodesic g hEnorm p q t)
        (mfderiv (I.prod I) I
          (fun y : M × M => shortGeodesic g hEnorm y.1 y.2 t) (p, q) (A, B))
        (mfderiv (I.prod I) I
          (fun y : M × M => shortGeodesic g hEnorm y.1 y.2 t) (p, q) (A, B))) := by
    change Q ⟨F 0 t, varFst (I := I) F 0 t⟩ =
      Q ⟨shortGeodesic g hEnorm p q t,
        mfderiv (I.prod I) I
          (fun y : M × M => shortGeodesic g hEnorm y.1 y.2 t) (p, q) (A, B)⟩
    apply congrArg Q
    exact TotalSpace.ext (hcentral t) (heq_of_eq (hJ t))
  have hQ0 : Real.sqrt (g.inner (F 0 0)
      (varFst (I := I) F 0 0) (varFst (I := I) F 0 0)) =
      Real.sqrt (g.inner p A A) := by
    change Q ⟨F 0 0, varFst (I := I) F 0 0⟩ = Q ⟨p, A⟩
    apply congrArg Q
    exact TotalSpace.ext ((hcentral 0).trans (shortGeodesic_zero g hEnorm p q))
      (heq_of_eq hJ0)
  have hQ1 : Real.sqrt (g.inner (F 0 1)
      (varFst (I := I) F 0 1) (varFst (I := I) F 0 1)) =
      Real.sqrt (g.inner q B B) := by
    change Q ⟨F 0 1, varFst (I := I) F 0 1⟩ = Q ⟨q, B⟩
    apply congrArg Q
    exact TotalSpace.ext
      ((hcentral 1).trans (shortGeodesic_one g hEnorm (ne_top_of_lt hpq)))
      (heq_of_eq hJ1)
  rw [hQt, hQ0, hQ1] at hbound
  exact hbound

end DifferentialGeometry.Geometry

end
end

section
noncomputable section
open Bundle Set MeasureTheory Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : M → Type _)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- For actual smooth endpoint curves in the prescribed short-pair window,
the SAME canonical short-geodesic family has transverse integrated energy at
most twice the sum of the two actual endpoint-curve energies. The parameter
s₀ is arbitrary; no pointwise noncoincidence or integrability premise is needed. -/
theorem shortGeodesic_variation_integral_sq_le_two_endpoint_energy
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hshort : K * ρ ≤ 1 / 2)
    (hinj : ∀ p : M,
      ENNReal.ofReal ρ < intrinsicInjRadius (I := I) g hEnorm p)
    (hsec : ∀ (p : M) (v w : TangentSpace I p),
      LinearIndependent ℝ ![v, w] → |sectionalCurvature (I := I) g p v w| ≤ K ^ 2)
    (U V : ℝ → M) (hU : ContMDiff 𝓘(ℝ, ℝ) I ∞ U)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I ∞ V)
    (hUV : ∀ s : ℝ, riemannianEDist I (U s) (V s) < ENNReal.ofReal ρ)
    (s₀ : ℝ) :
    let F : ℝ → ℝ → M := fun s t => shortGeodesic g hEnorm (U s) (V s) t
    (∫ t in Icc (0 : ℝ) 1, g.inner (F s₀ t)
      (varFst (I := I) F s₀ t) (varFst (I := I) F s₀ t)) ≤
      2 * (g.inner (U s₀) (mfderiv 𝓘(ℝ, ℝ) I U s₀ 1)
          (mfderiv 𝓘(ℝ, ℝ) I U s₀ 1) +
        g.inner (V s₀) (mfderiv 𝓘(ℝ, ℝ) I V s₀ 1)
          (mfderiv 𝓘(ℝ, ℝ) I V s₀ 1)) := by
  let F : ℝ → ℝ → M := fun s t => shortGeodesic g hEnorm (U s) (V s) t
  have hKρ : 0 ≤ K * ρ := mul_nonneg hK hρ.le
  have hsq := mul_self_le_mul_self hKρ hshort
  have hsmall : K ^ 2 * ρ ^ 2 < (Real.pi / 2) ^ 2 := by
    have hcap : K ^ 2 * ρ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hsq]
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact hcap.trans_lt
      ((sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (half_pos Real.pi_pos).le).mpr hpi)
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞
      (fun z : ℝ × (M × M) => shortGeodesic g hEnorm z.2.1 z.2.2 z.1)
      {z : ℝ × (M × M) | riemannianEDist I z.2.1 z.2.2 < ENNReal.ofReal ρ} :=
    contMDiffOn_shortGeodesic_of_sectional_intrinsic_radius
      g hEnorm hK hρ hsmall hinj hsec
  have hFsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun z : ℝ × ℝ => F z.1 z.2) := by
    exact hG.comp_contMDiff
      (contMDiff_snd.prodMk
        ((hU.comp contMDiff_fst).prodMk (hV.comp contMDiff_fst)))
      (fun z => hUV z.1)
  have hF : IsSmoothVariation (I := I) F := hFsm.of_le (by norm_num)
  have hgeo (s : ℝ) : IsGeodesic (I := I) g (F s) :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm (U s)
      (minimizingLog g hEnorm (U s) (V s))
  have hlen : g.inner (U s₀) (minimizingLog g hEnorm (U s₀) (V s₀))
      (minimizingLog g hEnorm (U s₀) (V s₀)) ≤ ρ ^ 2 := by
    have hroot : Real.sqrt (g.inner (U s₀)
        (minimizingLog g hEnorm (U s₀) (V s₀))
        (minimizingLog g hEnorm (U s₀) (V s₀))) < ρ := by
      rw [minimizingLog_norm g hEnorm (ne_top_of_lt (hUV s₀))]
      exact ENNReal.toReal_lt_of_lt_ofReal (hUV s₀)
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) hρ.le).mpr hroot.le
    rwa [Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g _ _)] at hs
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (F s₀ t) (curveVelocity (I := I) (F s₀) t)
        (curveVelocity (I := I) (F s₀) t) ≤ ρ ^ 2 := by
    intro t _
    exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm (U s₀)
      (minimizingLog g hEnorm (U s₀) (V s₀)) t).trans_le hlen
  have hbound := geodesic_variation_integral_sq_le_two_endpoint_energy_at
    g F hF hgeo s₀ hK hρ.le hshort (fun t _ => hsec (F s₀ t)) hspeed
  have hF0 : (fun s : ℝ => F s 0) = U := by
    funext s
    exact shortGeodesic_zero g hEnorm (U s) (V s)
  have hF1 : (fun s : ℝ => F s 1) = V := by
    funext s
    exact shortGeodesic_one g hEnorm (ne_top_of_lt (hUV s))
  let Q : (ℝ → M) → ℝ := fun f =>
    g.inner (f s₀) (mfderiv 𝓘(ℝ, ℝ) I f s₀ 1) (mfderiv 𝓘(ℝ, ℝ) I f s₀ 1)
  have hQ0 : g.inner (F s₀ 0) (varFst (I := I) F s₀ 0) (varFst (I := I) F s₀ 0) =
      g.inner (U s₀) (mfderiv 𝓘(ℝ, ℝ) I U s₀ 1) (mfderiv 𝓘(ℝ, ℝ) I U s₀ 1) := by
    exact congrArg Q hF0
  have hQ1 : g.inner (F s₀ 1) (varFst (I := I) F s₀ 1) (varFst (I := I) F s₀ 1) =
      g.inner (V s₀) (mfderiv 𝓘(ℝ, ℝ) I V s₀ 1) (mfderiv 𝓘(ℝ, ℝ) I V s₀ 1) := by
    exact congrArg Q hF1
  rw [hQ0, hQ1] at hbound
  exact hbound

end DifferentialGeometry.Geometry

end
end
