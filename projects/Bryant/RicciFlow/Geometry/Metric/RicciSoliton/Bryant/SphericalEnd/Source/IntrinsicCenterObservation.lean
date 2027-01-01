/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedHeatCenterFamily
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenterModelInput

/-! # Localization along a smooth locus inside a proper ambient metric space -/

open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator BryantLaw
noncomputable section
namespace BryantBlueprint.MarkedCenterLimits
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {X : Type*} [MetricSpace X] [ProperSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [LocallyPathConnectedSpace X] {z : ℝ → M} {c : ℝ → ℝ} {k : ℝ}

/-- The ambient collar topology and the identity of the regular distances suffice to
recenter the smooth limits at every regular point escaping in the ambient manifold. -/
theorem observing_parameters_of_ambient_collars (H : MarkedCenterLimits g z c k) (j : M → X)
    (hball : ∀ x s, riemannianBallOf g x s = j ⁻¹' ball (j x) s)
    (hs : gradientRicciSoliton g (-f) 0) {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    (R F : X → ℝ) (hRc : Continuous R) (hR : ∀ x, 0 < R x) (hF : Continuous F)
    (hEpos : 0 < E) (hmark : ∀ x, IsLocalExtr F x → R x = E)
    (htransfer : ∀ {x : M} {r L b η : ℝ}, PinchedLevelNeck g f x r L b η →
      SweepingLevelCollar R F (j x) r L b η) (hc : Continuous c) {a : ℝ}
    (hover : ∀ᶠ i in atTop, ∀ᶠ l in 𝓝 i,
      (ball (j (z i)) (a / c i) ∩ ball (j (z l)) (a / c l)).Nonempty) :
    ∃ B : ℝ, ∀ p : ℕ → M, Tendsto p atTop (comap j (cocompact X)) →
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ᶠ n in atTop, p n ∈ riemannianBallOf g (z (t n)) (B / c (t n)) := by
  obtain ⟨d,hd,hD⟩ := exists_finite_round_link_distance_bound
    (scaleMetric k H.link_pos roundLinkMetric)
  let r := 2 * (d+2) + |a| + 1
  let b := 12*r + 2
  let A := d + (b+1) + 1
  let η := fun i => (6/k + 1) * c i ^ 2
  have hr : 2*(d+2) < r := by dsimp [r]; linarith [abs_nonneg a]
  have har : a ≤ r := by dsimp [r]; linarith [le_abs_self a]
  have hb : 12*r < b := by dsimp [b]; linarith
  have hwidth : 1 < b+1/4 := by dsimp [b]; linarith
  have hA : d+(b+1) < A := lt_add_one _
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η,zero_pow two_ne_zero,mul_zero] using
      (H.scale_tendsto_zero.pow 2).const_mul (6/k + 1)
  have hN := H.eventually_pinchedLevelNecks hs hE hd hD hr hb hA
  refine ⟨2*A,?_⟩
  intro p hp
  obtain ⟨t,ht,hobs⟩ := exists_observing_times_of_level_collars R F hRc hR hF hEpos hmark
    (j ∘ z) hc H.eventually_scale_pos hη (show 0 < r by linarith) har hwidth hover
    (hN.mono fun _ hn => hn.elim fun N => ⟨htransfer N⟩) (tendsto_comap_iff.mp hp)
  refine ⟨t,ht,?_⟩
  exact hobs.mono fun n hn => (hball _ _).symm.subset hn

end BryantBlueprint.MarkedCenterLimits


open Bundle Set Filter Metric Manifold Function Topology
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle BryantLaw
namespace BryantBlueprint.MarkedCenterLimits
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [MetricSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M] [LocallyPathConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I₄ x)] [IsRiemannianManifold I₄ M]
  [IsContinuousRiemannianBundle Cart (fun x : M ↦ TangentSpace I₄ x)] [CompleteSpace M]
  [ProperSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {z : ℝ → M} {c : ℝ → ℝ} {k : ℝ}


/-- Center-only convergence and local overlap of concentration balls imply original
scalar-normalized cylindrical charts at every spatially escaping sequence. -/
theorem observing_parameters_of_center_overlap (H : MarkedCenterLimits g z c k)
    (hg : IsMetricNorm (I := I₄) (M := M) g)
    (hball : ∀ x s, riemannianBallOf g x s = ball x s)
    (hs : gradientRicciSoliton g (-f) 0) {B : ℝ} (hB : 0 < B)
    (he : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 < metricScalarAt g x)
    (hc : Continuous c) {a : ℝ}
    (hover : ∀ᶠ i in atTop, ∀ᶠ j in 𝓝 i,
      (ball (z i) (a / c i) ∩ ball (z j) (a / c j)).Nonempty) :
    ∃ L : ℝ, ∀ p : ℕ → M, Tendsto p atTop (cocompact M) →
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ᶠ n in atTop, p n ∈ riemannianBallOf g (z (t n)) (L / c (t n)) := by
  have hlocal := H.observing_parameters_of_ambient_collars id (fun x s => hball x s) hs he
    (metricScalarAt g) f (metricScalar_smooth g).continuous hR f.contMDiff.continuous
    (sq_pos_of_pos hB) (fun _ hx => scalar_eq_hamiltonConstant_of_localExtr g f he hx)
    (fun {x r L b η} N => by
      refine ⟨N.collar,N.openEmbedding,N.short.trans (hball _ _).subset,
        (hball _ _).symm.subset.trans N.capture,N.observed.trans (hball _ _).subset,
        N.scalar,N.level,?_⟩
      intro hsep
      exact compact_side_of_pinched_level_collar g hg f hs hB.le he (fun x => (hR x).le)
        N.collar N.openEmbedding hsep (by norm_num : (0 : ℝ) < 1 / 4) N.level N.side N.pinched)
    hc hover
  simpa only [comap_id] using hlocal

end BryantBlueprint.MarkedCenterLimits

open Bundle Set Filter Manifold Function Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle BryantLaw
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

namespace OverlappingMarkedCenterLimits
variable (D : OverlappingMarkedCenterLimits g)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
include D in
/-- The physical all-center conclusion of the localization argument for a smooth
steady singularity model. Scalar positivity is deduced from the marked limit. -/
theorem exists_observing_parameters (H : SmoothCylindricalModel g f) :
    ∃ L : ℝ, ∀ p : ℕ → M, Tendsto p atTop (cocompact M) →
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ᶠ n in atTop, p n ∈ riemannianBallOf g (D.center (t n)) (L / D.scale (t n)) := by
  let _ : ConnectedSpace M := H.connected
  let _ : NoncompactSpace M := H.noncompact
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Cart M
  let _ : IsManifold I₄ 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let _ : RiemannianBundle (fun x : M => TangentSpace I₄ x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle Cart (fun x : M => TangentSpace I₄ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₄ M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := H.complete.complete
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I₄) (M := M)
  let _ : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g H.complete
  have hnorm : IsMetricNorm g := fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hball (x : M) (s : ℝ) : riemannianBallOf g x s = ball x s := by
    ext y
    change riemannianEDistOf g x y < ENNReal.ofReal s ↔ dist y x < s
    rw [dist_comm, HopfRinow.riemMetric_dist_eq (I := I₄)]
    exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)) ▸
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg
  obtain ⟨a,ha⟩ := D.overlap
  simp_rw [hball] at ha
  obtain ⟨_,_,C,_⟩ := D.convergence.subseq (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := C.eventually_positive_center_scalar.exists
  have hR := H.scalar_positive_of_positive_at hn
  obtain ⟨E,hE⟩ := constant_hamiltonEnergy H.steady
  have hpos : 0 < E := by
    rw [← hE (C.chart n (C.angle,0))]
    exact add_pos_of_pos_of_nonneg hn (metric_inner_self_nonneg g _ _)
  exact D.convergence.observing_parameters_of_center_overlap hnorm hball H.steady
    (Real.sqrt_pos.mpr hpos) (fun x => (hE x).trans (Real.sq_sqrt hpos.le).symm) hR
    D.continuous_scale ha

end OverlappingMarkedCenterLimits

end BryantBlueprint
