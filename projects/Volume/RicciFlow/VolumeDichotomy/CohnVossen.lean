/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PublishedCohnVossen
import RicciFlow.VolumeDichotomy.PositiveSurfacePlane
import RicciFlow.VolumeDichotomy.SurfaceConvexConformalDisk
import RicciFlow.VolumeDichotomy.SurfaceConvexPullback
import RicciFlow.VolumeDichotomy.SurfaceDiskExtension
import RicciFlow.VolumeDichotomy.SurfaceConformalFactor
import RicciFlow.VolumeDichotomy.SurfaceDiskUniformization
import RicciFlow.VolumeDichotomy.SurfaceRegularConvexLevel
import RicciFlow.VolumeDichotomy.SurfaceFilledConvexDisk
import RicciFlow.VolumeDichotomy.SurfaceOuterDisk
import RicciFlow.VolumeDichotomy.ConvexDiskBoundary
import DifferentialGeometry.Geometry.Metric.CompletenessPullback

/-! # Convex exhaustion for the Cohn–Vossen inequality

Chow–Lu–Ni, *Hamilton's Ricci Flow*, GSM 77, Chapter 9, equation (9.5)
(`yah Cohn Vossen`), uses scalar curvature, so the target constant is
`4 * Real.pi`. Here the entire positive scalar-curvature mass is realized as
the supremum of the masses of compact totally convex domains in one smooth
planar metric. The equality is in the extended nonnegative reals.
-/

noncomputable section
open Set MeasureTheory Filter InnerProductSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

open DifferentialGeometry.Topology.Morse (MorseModel)

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (MorseModel 2) N]
  [IsManifold 𝓘(ℝ, MorseModel 2) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Realize the whole curvature measure of the surface on a single plane.
The exhaustion and the complete positive planar metric are constructed from
the given metric. This equality also applies to an infinite total mass. -/
theorem exists_convex_plane_exhaustion_scalar_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ, MorseModel 2) N)
    (hcomplete : RiemannianMetricComplete g) (hpos : ∀ x, 0 < metricScalarAt g x)
    (hnoncompact : ¬ IsCompact (univ : Set N)) :
    ∃ (e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, MorseModel 2)⟯ N) (K : CompactExhaustion ℂ),
      let g' := Diffeomorph.pullbackMetricCross g e
      RiemannianMetricComplete g' ∧ (∀ z, 0 < metricScalarAt g' z) ∧
        (∀ n, SurfaceTotallyConvex g' (K n)) ∧
        positiveScalarCurvatureMeasure g univ = ⨆ n, positiveScalarCurvatureMeasure g' (K n) := by
  have hd : Module.finrank ℝ (MorseModel 2) = 2 := by simp [MorseModel]
  let : NeZero (Module.finrank ℝ (MorseModel 2)) := ⟨by rw [hd]; decide⟩
  let : NeZero (Module.finrank ℝ ℂ) := ⟨by rw [Complex.finrank_real_complex]; decide⟩
  obtain ⟨_, φ, _⟩ := positive_surface_diffeomorph_plane g hd hcomplete hpos hnoncompact
  let A : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let e := A.toDiffeomorph.trans φ.symm
  let g' := Diffeomorph.pullbackMetricCross g e
  have hcomp : RiemannianMetricComplete g' :=
    Geometry.Metric.riemannianMetricComplete_pullbackMetricCross hcomplete e
  have hpos' (z : ℂ) : 0 < metricScalarAt g' z := by
    rw [show metricScalarAt g' z = metricScalarAt g (e z) from
      CheegerGromovCompactness.metricScalar_cross g e z]
    exact hpos (e z)
  obtain ⟨K, hK⟩ := positive_surface_totallyConvex_compactExhaustion g'
    Complex.finrank_real_complex hcomp hpos' (noncompact_univ ℂ)
  refine ⟨e, K, hcomp, hpos', hK, ?_⟩
  calc
    positiveScalarCurvatureMeasure g univ = positiveScalarCurvatureMeasure g' univ := by
      rw [show positiveScalarCurvatureMeasure g' = _ from
        positiveScalarCurvatureMeasure_pullback g e]
      exact (Measure.map_apply_of_aemeasurable e.symm.continuous.aemeasurable
        MeasurableSet.univ).symm
    _ = _ := by
      rw [← (OrderHomClass.mono K).measure_iUnion, K.iUnion_eq]

section Disk

variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NeZero (Module.finrank ℝ F)]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P]
  [T2Space P] [SigmaCompactSpace P]

private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩

/-- Scalar mass of the image of a disk in local conformal coordinates.
The signed geodesic curvature is integrated with the Riemannian line element. -/
theorem scalar_mass_image_conformal_disk_of_boundary_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) P)
    (e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, F)⟯ P)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hconformal : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
      (Diffeomorph.pullbackMetricCross g e).inner z v w =
        (Geometry.conformalEuclideanMetric f hf).inner z v w)
    (hscalar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ metricScalarAt g (e z))
    (hboundary : 0 ≤ ∫ θ in -Real.pi..Real.pi,
      let z := Complex.polarCoord.symm (1, θ)
      Geometry.conformalCircleGeodesicCurvature f hf z *
        Real.sqrt ((Geometry.conformalEuclideanMetric f hf).inner z
          (Complex.I * z) (Complex.I * z))) :
    positiveScalarCurvatureMeasure g (e '' Metric.closedBall (0 : ℂ) 1) ≤
      ENNReal.ofReal (4 * Real.pi) := by
  let : NeZero (Module.finrank ℝ ℂ) := ⟨by rw [Complex.finrank_real_complex]; decide⟩
  let g' := Diffeomorph.pullbackMetricCross g e
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hcl : Metric.closedBall (0 : ℂ) 1 ⊆ closure (U : Set ℂ) := by
    change _ ⊆ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball (0 : ℂ) one_ne_zero]
  have hmass := localConformalDisk_scalar_mass_le_four_pi g' hf U hcl hconformal
    (fun z hz => (CheegerGromovCompactness.metricScalar_cross g e z).symm ▸ hscalar z hz) hboundary
  rw [show positiveScalarCurvatureMeasure g' = _ from positiveScalarCurvatureMeasure_pullback g e,
    Measure.map_apply e.symm.continuous.measurable measurableSet_closedBall] at hmass
  have himage : e '' Metric.closedBall (0 : ℂ) 1 = e.symm ⁻¹' Metric.closedBall 0 1 :=
    e.toEquiv.image_eq_preimage_symm _
  rwa [himage]

/-- A smooth disk on the surface has scalar mass at most `4π` if its chart
is conformal in the interior and its boundary is a regular level of a
function with nonnegative covariant Hessian and positive outward derivative. -/
theorem scalar_mass_image_conformal_disk_le_four_pi
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) P)
    (e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, F)⟯ P)
    {f ρ : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (hconformal : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
      (Diffeomorph.pullbackMetricCross g e).inner z v w =
        (Geometry.conformalEuclideanMetric f hf).inner z v w)
    (hscalar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ metricScalarAt g (e z))
    {c : ℝ} (hlevel : ∀ z : ℂ, ‖z‖ = 1 → ρ z = c)
    (hout : ∀ z : ℂ, ‖z‖ = 1 → 0 < fderiv ℝ ρ z z)
    (hess : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
      0 ≤ Geometry.Connection.abstractHessian (Geometry.conformalEuclideanMetric f hf) ρ z v v) :
    positiveScalarCurvatureMeasure g (e '' Metric.closedBall (0 : ℂ) 1) ≤
      ENNReal.ofReal (4 * Real.pi) := by
  apply scalar_mass_image_conformal_disk_of_boundary_integral g e hf hconformal hscalar
  apply intervalIntegral.integral_nonneg_of_forall (by linarith [Real.pi_pos])
  intro θ
  let z := Complex.polarCoord.symm (1, θ)
  have hz : ‖z‖ = 1 := by simp [z]
  exact mul_nonneg
    (conformalCircleGeodesicCurvature_nonneg_of_convex_defining_function hf hρ hlevel hz
      (hout z hz) (hess z hz)) (Real.sqrt_nonneg _)

end Disk

/-- An injective disk parametrization smooth and locally invertible up to its
boundary admits an ambient extension. Pointwise conformality in the interior
gives a smooth conformal factor on the ambient plane. -/
theorem exists_conformal_disk_chart_extension
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (φ : ℂ → ℂ)
    (hinj : InjOn φ (Metric.closedBall (0 : ℂ) 1))
    (hloc : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ a : ℝ, ∀ v w : ℂ,
      g.inner (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w) = a * inner ℝ v w) :
    ∃ (e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f),
      EqOn (e : ℂ → ℂ) φ (Metric.closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
        (Diffeomorph.pullbackMetricCross g e).inner z v w =
          (Geometry.conformalEuclideanMetric f hf).inner z v w := by
  obtain ⟨e, he⟩ := exists_diffeomorph_eqOn_closedBall_of_injOn_of_localDiffeomorph
    zero_lt_one hinj hloc
  let g' := Diffeomorph.pullbackMetricCross g e
  refine ⟨e, surfaceConformalLogFactor g', surfaceConformalLogFactor_contDiff g', he, ?_⟩
  apply surfaceConformalLogFactor_metric_eqOn
  intro z hz
  obtain ⟨a, ha⟩ := hconf z hz
  have hlocal : (e : ℂ → ℂ) =ᶠ[𝓝 z] φ :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
      (fun _ hy => he (Metric.ball_subset_closedBall hy))
  refine ⟨a, fun v w => ?_⟩
  rw [Diffeomorph.pullbackMetricCross_inner, mfderiv_eq_fderiv]
  change g.inner (e z) (fderiv ℝ (e : ℂ → ℂ) z v) (fderiv ℝ (e : ℂ → ℂ) z w) = _
  rw [hlocal.fderiv_eq]
  exact (hlocal.self_of_nhds.symm ▸ ha v w)

/-- A geometric sufficiency criterion for the original statement in every
universe. Only intrinsically totally convex compact sets of metrics on
the ordinary complex plane have to be enclosed by the indicated disks. -/
theorem cohnVossenSurfaceStatement_of_cofinal_conformal_disks
    (hdisks : ∀ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ, RiemannianMetricComplete g →
      (∀ z, 0 < metricScalarAt g z) → ∀ K : Set ℂ, IsCompact K → SurfaceTotallyConvex g K →
      ∃ (e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f),
        K ⊆ e '' Metric.closedBall (0 : ℂ) 1 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
          (Diffeomorph.pullbackMetricCross g e).inner z v w =
            (Geometry.conformalEuclideanMetric f hf).inner z v w) ∧
        0 ≤ ∫ θ in -Real.pi..Real.pi,
          let z := Complex.polarCoord.symm (1, θ)
          Geometry.conformalCircleGeodesicCurvature f hf z *
            Real.sqrt ((Geometry.conformalEuclideanMetric f hf).inner z
              (Complex.I * z) (Complex.I * z))) : CohnVossenSurfaceStatement.{u} := by
  intro M _ _ _ _ _ _ g hcomplete hpos hnoncompact
  obtain ⟨φ, K, hcomp, hsc, hconv, hmass⟩ :=
    exists_convex_plane_exhaustion_scalar_mass g hcomplete hpos hnoncompact
  change positiveScalarCurvatureMeasure g univ ≤ _
  rw [hmass]
  apply iSup_le
  intro n
  let g' := Diffeomorph.pullbackMetricCross g φ
  obtain ⟨e, f, hf, hsub, heq, hboundary⟩ :=
    hdisks g' hcomp hsc (K n) (K.isCompact n) (hconv n)
  let : NeZero (Module.finrank ℝ ℂ) := ⟨by rw [Complex.finrank_real_complex]; decide⟩
  exact (measure_mono hsub).trans
    (scalar_mass_image_conformal_disk_of_boundary_integral g' e hf heq
      (fun z _ => (hsc (e z)).le) hboundary)

/-- It suffices to enclose every intrinsically totally convex compact set of
a positively curved complete plane by a smooth, intrinsically totally convex
disk with conformal interior coordinates. The signed boundary term and the
curvature integral follow from this geometric condition. -/
theorem cohnVossenSurfaceStatement_of_cofinal_totallyConvex_disks
    (hdisks : ∀ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ, RiemannianMetricComplete g →
      (∀ z, 0 < metricScalarAt g z) → ∀ K : Set ℂ, IsCompact K → SurfaceTotallyConvex g K →
      ∃ φ : ℂ → ℂ, InjOn φ (Metric.closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z) ∧
        K ⊆ φ '' Metric.closedBall (0 : ℂ) 1 ∧
        SurfaceTotallyConvex g (φ '' Metric.closedBall (0 : ℂ) 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ a : ℝ, ∀ v w : ℂ,
          g.inner (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w) = a * inner ℝ v w) :
    CohnVossenSurfaceStatement.{u} := by
  apply cohnVossenSurfaceStatement_of_cofinal_conformal_disks
  intro g hcomplete hpos K hK hconvex
  obtain ⟨φ, hinj, hloc, hsub, hconv, hconf⟩ := hdisks g hcomplete hpos K hK hconvex
  obtain ⟨e, f, hf, he, heq⟩ := exists_conformal_disk_chart_extension g φ hinj hloc hconf
  rw [← he.image_eq] at hsub hconv
  refine ⟨e, f, hf, hsub, heq, ?_⟩
  have hcomp := Geometry.Metric.riemannianMetricComplete_pullbackMetricCross hcomplete e
  let : NeZero (Module.finrank ℝ ℂ) := ⟨by rw [Complex.finrank_real_complex]; decide⟩
  have hpre : SurfaceTotallyConvex (Diffeomorph.pullbackMetricCross g e)
      (Metric.closedBall (0 : ℂ) 1) := by
    rw [← Set.preimage_image_eq (Metric.closedBall (0 : ℂ) 1) e.injective]
    exact surfaceTotallyConvex_preimage_diffeomorph g hcomplete e hconv
  apply intervalIntegral.integral_nonneg_of_forall (by linarith [Real.pi_pos])
  intro θ
  let z := Complex.polarCoord.symm (1, θ)
  have hz : ‖z‖ = 1 := by simp [z]
  exact mul_nonneg
    (conformalCircleGeodesicCurvature_nonneg_of_complete_convex_disk _ hcomp hpre hf heq hz)
    (Real.sqrt_nonneg _)

/-- Every compact subset of a complete positively curved plane lies in a
smooth totally convex disk with isothermal coordinates in its interior. -/
theorem exists_cofinal_totallyConvex_isothermal_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (hcomplete : RiemannianMetricComplete g)
    (hpos : ∀ z, 0 < metricScalarAt g z) {K : Set ℂ} (hK : IsCompact K) :
    ∃ B : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      K ⊆ B '' Metric.closedBall (0 : ℂ) 1 ∧
      SurfaceTotallyConvex g (B '' Metric.closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ a : ℝ, 0 < a ∧ ∀ v w : ℂ,
        g.inner (B z) (fderiv ℝ B z v) (fderiv ℝ B z w) = a * inner ℝ v w := by
  obtain ⟨O, U, H, r, hO, hconn, hcompact, hKO, hconv, hU, hclU, hH, hfront, hinside, hreg⟩ :=
    exists_totallyConvex_regular_domain_plane g hcomplete hpos hK
  obtain ⟨e, hsub, hboundary⟩ :=
    exists_enclosing_disk_of_regular_domain_plane hO hconn hcompact hU hclU hH hfront hinside hreg
  have he : SurfaceTotallyConvex g (e '' Metric.closedBall (0 : ℂ) 1) :=
    surfaceTotallyConvex_disk_of_boundary_subset g hconv e
      (hboundary.trans frontier_subset_closure) hsub
  obtain ⟨B, himage, hconf⟩ := exists_isothermal_parametrization_image_closed_disk g e
  refine ⟨B, ?_, ?_, hconf⟩
  · rw [himage]
    exact hKO.trans (subset_closure.trans hsub)
  · rw [himage]
    exact he

/-- Cohn–Vossen's inequality for scalar curvature on complete connected
noncompact positively curved surfaces, in every universe. -/
theorem cohnVossenSurface : CohnVossenSurfaceStatement.{u} := by
  apply cohnVossenSurfaceStatement_of_cofinal_totallyConvex_disks
  intro g hcomplete hpos K hK _
  obtain ⟨B, hsub, hconv, hconf⟩ := exists_cofinal_totallyConvex_isothermal_disk g hcomplete hpos hK
  refine ⟨B, B.injective.injOn, fun z _ => B.isLocalDiffeomorph z, hsub, hconv, ?_⟩
  intro z hz
  obtain ⟨a, _, ha⟩ := hconf z hz
  exact ⟨a, ha⟩

end RicciFlow.VolumeDichotomy
