/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Basic
import HarmonicMaps.Geometry.Riemannian.NormalExponentialCurvature
import HarmonicMaps.Geometry.Riemannian.ExponentialParallelComparison
import HarmonicMaps.Geometry.Riemannian.LocalParallelTransport
import HarmonicMaps.Geometry.Riemannian.MetricExponentialParallel
import HarmonicMaps.Geometry.Riemannian.RadialCurveLocal

/-! # Exponential-coordinate directions under sectional curvature bounds

The framed exponential preserves the initial metric norm. Its actual radial
Jacobi equation supplies the speed-squared factor in the curvature error.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Exponential-coordinate directions differ from their radial parallel
transports by at most two fifths of the actual sectional speed-squared error. -/
theorem mfderiv_framedExpMap_sub_parallel_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hsec : ∀ q ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (z : E) (hz : z ∈ Metric.ball (0 : E) R) (w : E)
    (P : ∀ t : ℝ, TangentSpace I
      (radialCurve (I := I) g p (normalFrame g p z) t))
    (hPdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p (normalFrame g p z)) P t) t)
    (hPpar : ∀ t ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := I) g (radialCurve (I := I) g p (normalFrame g p z)) P t = 0)
    (hP0 : (P 0 : E) = normalFrame g p w) :
    let D := mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w
    let Q : TangentSpace I (framedExpMap g p z) := show E from P 1
    Real.sqrt (g.inner (framedExpMap g p z) (D - Q) (D - Q)) ≤
      (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2) * ‖w‖ := by
  have hzn : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  let v : TangentSpace I p := normalFrame g p z
  have hv : v ∈ expDomain g p := exp_dom_of_inj g p hinj hz
  have hlen : Real.sqrt (g.inner p v v) < R := by
    simpa only [v, normalFrame_sqrt] using hzn
  have h := mfderiv_expMap_sub_parallel_le_of_sectional_bound g p hsmall hsec
    v (show TangentSpace I p from normalFrame g p w) hv hlen P hPdiff hPpar hP0
  dsimp only at h ⊢
  rw [normalFrame_sqrt g p w] at h
  simpa only [mfderiv_framedExpMap g p hv, ContinuousLinearMap.comp_apply,
    framedExpMap, v, normalFrame_normSq, mul_assoc] using! h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Construct the actual radial parallel field and compare its endpoint with
the exponential-coordinate direction on the same sectional-curvature window. -/
theorem exists_parallel_framedExpMap_comparison_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hsec : ∀ q ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (z : E) (hz : z ∈ Metric.ball (0 : E) R) (w : E) :
    ∃ P : ∀ t : ℝ, TangentSpace I
        (radialCurve (I := I) g p (normalFrame g p z) t),
      (P 0 : E) = normalFrame g p w ∧
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
        (chartRepAt (I := I) (radialCurve (I := I) g p (normalFrame g p z)) P t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        covDerivAlong (I := I) g (radialCurve (I := I) g p (normalFrame g p z)) P t = 0) ∧
      (let D := mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w
       let Q : TangentSpace I (framedExpMap g p z) := show E from P 1
       Real.sqrt (g.inner (framedExpMap g p z) (D - Q) (D - Q)) ≤
         (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2) * ‖w‖) := by
  let v : TangentSpace I p := normalFrame g p z
  have hv : v ∈ expDomain g p := exp_dom_of_inj g p hinj hz
  let γ := radialCurve (I := I) g p (show E from v)
  let U : Set ℝ := {t | (show TangentSpace I p from t • (v : E)) ∈ expDomain g p}
  have hU : IsOpen U := (isOpen_expDomain g p).preimage
    (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => (v : E))))
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U := by
    intro t ht
    exact ((contMDiffAt_expMap (I := I) g p ht).comp t
      (contMDiff_id.smul contMDiff_const).contMDiffAt).contMDiffWithinAt.of_le
        (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  obtain ⟨P, hP0, hPdiff, hPpar⟩ := exists_parallel_transport_on_Icc_of_contMDiffOn
    g γ hγ hU zero_le_one (fun t ht => smul_mem_expDomain hv ht)
    (show TangentSpace I (γ 0) from (normalFrame g p w : E))
  exact ⟨P, hP0, hPdiff, hPpar,
    mfderiv_framedExpMap_sub_parallel_le_of_sectional_bound
      g p hinj hsmall hsec z hz w P hPdiff hPpar hP0⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

/-! # One orthogonal endpoint map along a fixed actual framed radial curve -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The fixed radial curve chooses its orthogonal frame transition before
all transported vectors. Its endpoints are the actual exponential endpoints. -/
theorem exists_parallel_transport_isometry_framed_radialCurve
    (g : SmoothRiemannianMetric I M) (x : M) (z : E)
    (hz : normalFrame g x z ∈ expDomain g x) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ w : E,
      ∃ P : ∀ t : ℝ, TangentSpace I
        (radialCurve (I := I) g x (normalFrame g x z) t),
        (P 0 : E) = normalFrame g x w ∧
        (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g x (normalFrame g x z)) P t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          covDerivAlong (I := I) g (radialCurve (I := I) g x (normalFrame g x z)) P t = 0) ∧
        (P 1 : E) = normalFrame g (framedExpMap g x z) (A w) := by
  let γ := radialCurve (I := I) g x (normalFrame g x z)
  obtain ⟨hT, hseg, hγ, _⟩ := radialCurve_local_data g x (normalFrame g x z) hz
  obtain ⟨A, hA⟩ := exists_parallel_transport_isometry_on_Icc_of_contMDiffOn
    g γ hγ hT zero_le_one hseg
  refine ⟨A, ?_⟩
  intro w
  obtain ⟨P, hP0, hPD, hPpar, hP1⟩ := hA w
  let F : M → E → E := fun y v => normalFrame g y v
  let pp : ℝ → E := fun t => P t
  have hγ0 : γ 0 = x := radialCurve_zero g x (normalFrame g x z)
  have hγ1 : γ 1 = framedExpMap g x z := radialCurve_one g x (normalFrame g x z)
  refine ⟨P, ?_, hPD, hPpar, ?_⟩
  · change pp 0 = F (γ 0) w at hP0
    rw [hγ0] at hP0
    exact hP0
  · change pp 1 = F (γ 1) (A w) at hP1
    rw [hγ1] at hP1
    exact hP1

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

/-! # Uniqueness for a supplied normal chart

Actual radial provenance identifies the same retained isometry before
fine scales, maps, planes and weights. The totalized curve need only be
smooth near its actual closed segment.

Source: Chow--Jiang--Naber, Chapter6,
c:reifenberg:intrinsic_full_old_mass, working revision V201.
-/

noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Variation CovariantDerivativeAlong Exponential VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Two radial transports with the existing genuine normal-chart provenance
are the same isometry. The chart source and its inverse identify one radial
curve; no global equality of totalized charts is asserted. -/
theorem normal_chart_parallel_transport_isometry_eq
    (g : SmoothRiemannianMetric I M) (x y : M)
    (F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {r : ℝ}
    (hsrc : F.source = Metric.ball (0 : E) r)
    (hF : F.toFun = framedExpMap g x) (hy : y ∈ F.target)
    (A B : E ≃ₗᵢ[ℝ] E)
    (hA : ∀ w : E,
      ∃ P : ∀ t : ℝ, TangentSpace I
          (radialCurve (I := I) g x (normalFrame g x (F.symm y)) t),
        (P 0 : E) = normalFrame g x w ∧
        (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
          (chartRepAt (I := I)
            (radialCurve (I := I) g x (normalFrame g x (F.symm y))) P t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g
          (radialCurve (I := I) g x (normalFrame g x (F.symm y))) P t = 0) ∧
        (P 1 : E) = normalFrame g y (A w))
    (hB : ∀ w : E,
      ∃ P : ∀ t : ℝ, TangentSpace I
          (radialCurve (I := I) g x (normalFrame g x (F.symm y)) t),
        (P 0 : E) = normalFrame g x w ∧
        (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
          (chartRepAt (I := I)
            (radialCurve (I := I) g x (normalFrame g x (F.symm y))) P t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g
          (radialCurve (I := I) g x (normalFrame g x (F.symm y))) P t = 0) ∧
        (P 1 : E) = normalFrame g y (B w)) : A = B := by
  have hinj : InjOn (framedExpMap g x) (Metric.ball (0 : E) r) := by
    rw [← hsrc, ← hF]
    exact F.injOn
  have hz : F.symm y ∈ Metric.ball (0 : E) r := hsrc ▸ F.map_target hy
  have hv := exp_dom_of_inj g x hinj hz
  let γ := radialCurve (I := I) g x (normalFrame g x (F.symm y))
  obtain ⟨hT, hseg, hγ, _⟩ := radialCurve_local_data g x
    (normalFrame g x (F.symm y)) hv
  have hzero : γ 0 = x := radialCurve_zero g x _
  have hFone : framedExpMap g x (F.symm y) = y := by
    rw [← hF]
    exact F.right_inv hy
  have hone : γ 1 = y :=
    (radialCurve_one (I := I) g x (normalFrame g x (F.symm y) : E)).trans hFone
  apply parallel_transport_isometry_eq_of_local_provenance g γ
    (hγ.of_le (by norm_num)) hT zero_le_one hseg A B
  · intro w
    obtain ⟨P, hP0, hPd, hPp, hP1⟩ := hA w
    refine ⟨P, ?_, hPd, hPp, ?_⟩
    · change (P 0 : E) = normalFrame g (γ 0) w
      exact hP0.trans (congrArg (fun q => (normalFrame g q w : E)) hzero).symm
    · change (P 1 : E) = normalFrame g (γ 1) (A w)
      exact hP1.trans (congrArg (fun q => (normalFrame g q (A w) : E)) hone).symm
  · intro w
    obtain ⟨P, hP0, hPd, hPp, hP1⟩ := hB w
    refine ⟨P, ?_, hPd, hPp, ?_⟩
    · change (P 0 : E) = normalFrame g (γ 0) w
      exact hP0.trans (congrArg (fun q => (normalFrame g q w : E)) hzero).symm
    · change (P 1 : E) = normalFrame g (γ 1) (B w)
      exact hP1.trans (congrArg (fun q => (normalFrame g q (B w) : E)) hone).symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
