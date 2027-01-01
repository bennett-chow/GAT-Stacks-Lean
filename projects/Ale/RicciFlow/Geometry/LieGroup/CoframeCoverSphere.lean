/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoframeCoverLog
import RicciFlow.Geometry.Metric.CoframeShortPath

/-! # Small logarithms detected by the actual coframe quotient

A short path to the identity fiber is first lifted through the given covering
and then through the group exponential from the prescribed sphere point.
Every resulting endpoint is an actual small logarithm of the fiber subgroup;
no injectivity radius or selection of subgroup logarithms is assumed.
-/

noncomputable section
open DifferentialGeometry Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- An actual coframe quotient of radius less than r/8 supplies small subgroup
logarithms approximating every point on the radius-r/2 sphere. The coefficient
norm is the original Lie-group model norm, and the distance is that of the
actual coframe metric. Discreteness and connectedness are not needed here. -/
theorem small_log_sphere_approximation_of_coframe_cover
    (p : G → M) (hp : ContMDiff I J ∞ p) (hcover : IsCoveringMap p)
    (omega : ∀ q : M, TangentSpace J q ≃L[ℝ] E)
    (homega : ContMDiff J (J.prod 𝓘(ℝ, P →L[ℝ] E)) ∞
      (fun q => (⟨q, (omega q).toContinuousLinearMap⟩ : Bundle.TotalSpace (P →L[ℝ] E)
        (fun q => TangentSpace J q →L[ℝ] E))))
    (hcoframe : ∀ g : G,
      (omega (p g)).toContinuousLinearMap.comp (mfderiv I J p g) =
        (leftTranslateTangentEquiv (I := I) g).symm.toContinuousLinearMap)
    (Γ : Subgroup G) (hfiber : ∀ g : G, g ∈ Γ ↔ p g = p 1)
    {r D : ℝ} (hr : 0 < r)
    (hbracket : ‖tangentBracket (I := I) (G := G)‖ * r ≤ 1 / 4)
    (hdiam : ∀ q : M,
      riemannianEDistOf (SmoothRiemannianMetric.ofCoframe omega homega) q (p 1) ≤
        ENNReal.ofReal D)
    (hD : D < r / 8) :
    ∀ x : E, ‖x‖ = r / 2 →
      ∃ y : E, ‖y‖ < r ∧ exp (I := I) (G := G) y ∈ Γ ∧ ‖x - y‖ < r / 4 := by
  intro x hx
  have hdist :
      riemannianEDistOf (SmoothRiemannianMetric.ofCoframe omega homega)
        (p (exp (I := I) (G := G) x)) (p 1) < ENNReal.ofReal (r / 8) :=
    (hdiam _).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hD)
  obtain ⟨γ, hγ0, hγ1, hγ, _, hv, hlen⟩ :=
    SmoothRiemannianMetric.exists_short_coframe_path omega homega hdist
  let length : ℝ := ∫ t in (0 : ℝ)..1,
    ‖omega (γ t) (mfderiv 𝓘(ℝ, ℝ) J γ t (1 : ℝ))‖
  have hlength : length < r / 8 := hlen
  have hbudget : ‖x‖ + 2 * length < r := by rw [hx]; linarith only [hlength, hr]
  obtain ⟨y, hy, hpy, hxy⟩ := exists_log_endpoint_of_short_coframe_path
    p hp hcover omega hcoframe hbracket x γ hγ hγ0.symm hv hbudget
  refine ⟨y, hy, (hfiber _).mpr (hpy.trans hγ1), ?_⟩
  rw [norm_sub_rev] at hxy
  have hbound : ‖x - y‖ ≤ 2 * length := hxy
  linarith only [hbound, hlength]

end LieGroup
