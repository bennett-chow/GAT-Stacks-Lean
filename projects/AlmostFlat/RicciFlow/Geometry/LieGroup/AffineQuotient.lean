/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.NilpotentMetrics
import RicciFlow.Geometry.Metric.DescentBounds
import RicciFlow.Geometry.Metric.CompactDiameter
import RicciFlow.Geometry.Metric.AlmostFlat
import RicciFlow.Analysis.InnerProductSpace.FiniteDimensionalCore

/-! # Small-curvature metrics on actual affine quotients

The action is an actual group action by translations followed by elements of a
fixed finite smooth automorphism group. No splitting of the acting group is
assumed. Freeness and proper discontinuity give the existing smooth quotient;
the invariant metrics are descended by that construction.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Γ : Type*} [Group Γ] {Δ : Type*} [Group Δ] [MulAction Δ G]

/-- Smoothness of each action map follows from its actual affine formula. -/
theorem contMDiffConstSMul_of_affine (ρ : Γ →* MulAut G)
    (hρ : ∀ b, ContMDiff I I ∞ (ρ b))
    (haff : ∀ γ : Δ, ∃ a : G, ∃ b : Γ, ∀ x : G, γ • x = a * ρ b x) :
    ContMDiffConstSMul I ∞ Δ G := by
  constructor
  intro γ
  obtain ⟨a, b, hab⟩ := haff γ
  have heq : (fun x : G => γ • x) = fun x => a * ρ b x := funext hab
  rw [heq]
  exact contMDiff_const.mul (hρ b)

variable [FiniteDimensional ℝ E] [T2Space G] [LocallyCompactSpace G]
  [ProperlyDiscontinuousSMul Δ G] [ContinuousConstSMul Δ G] [IsCancelSMul Δ G]
  [ContMDiffConstSMul I ∞ Δ G]

/-- Affine invariance gives precisely the fiber compatibility used by the
existing metric descent construction. -/
theorem metricFiberCompatible_quotientMk_of_affineInvariant
    (ρ : Γ →* MulAut G)
    (haff : ∀ γ : Δ, ∃ a : G, ∃ b : Γ, ∀ x : G, γ • x = a * ρ b x)
    (metric : SmoothRiemannianMetric I G)
    (hinv : ∀ (a : G) (b : Γ) (g : G) (v w : TangentSpace I g),
      metric.inner (a * ρ b g)
        (mfderiv I I (fun h : G => a * ρ b h) g v)
        (mfderiv I I (fun h : G => a * ρ b h) g w) = metric.inner g v w) :
    metricFiberCompatible metric
      (Quotient.mk'' : G → MulAction.orbitRel.Quotient Δ G)
      (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (n := ∞) I) := by
  apply metricFiberCompatible_quotientMk_of_invariant
  intro γ
  apply SmoothRiemannianMetric.ext_inner
  intro g v w
  rw [Diffeomorph.pullbackMetric_inner]
  change metric.inner (γ • g) (mfderiv I I (fun h : G => γ • h) g v)
    (mfderiv I I (fun h : G => γ • h) g w) = metric.inner g v w
  obtain ⟨a, b, hab⟩ := haff γ
  have heq : (fun x : G => γ • x) = fun x => a * ρ b x := funext hab
  exact (congrArg (fun f : G → G =>
    metric.inner (f g) (mfderiv I I f g v) (mfderiv I I f g w)) heq).trans (hinv a b g v w)

variable [I.Boundaryless] [Finite Γ]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
variable [LieRing.IsNilpotent (GroupLieAlgebra I G)]

/-- Actual smooth quotient metrics with arbitrarily small sectional curvature,
all bounded above by one fixed descended reference metric. -/
theorem exists_small_sectionalCurvature_metrics_affineQuotient
    (ρ : Γ →* MulAut G) (hρ : ∀ b, ContMDiff I I ∞ (ρ b))
    (haff : ∀ γ : Δ, ∃ a : G, ∃ b : Γ, ∀ x : G, γ • x = a * ρ b x)
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G)) :
    ∃ reference : SmoothRiemannianMetric I (MulAction.orbitRel.Quotient Δ G),
      ∀ ε : ℝ, 0 < ε →
      ∃ metric : SmoothRiemannianMetric I (MulAction.orbitRel.Quotient Δ G),
        (∀ x v, metric.inner x v v ≤ reference.inner x v v) ∧
        (∀ x v w, LinearIndependent ℝ ![v, w] → |sectionalCurvature metric x v w| ≤ ε) := by
  let q : G → MulAction.orbitRel.Quotient Δ G := Quotient.mk''
  let hq : IsLocalDiffeomorph I I ∞ q :=
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul I
  have hsurj : Function.Surjective q := Quotient.mk''_surjective
  obtain ⟨reference, hrefinv, hmetrics⟩ :=
    exists_affineInvariant_small_sectionalCurvature_metrics ρ hρ c
  have href := metricFiberCompatible_quotientMk_of_affineInvariant ρ haff reference hrefinv
  refine ⟨descendedMetric reference q hq hsurj href, ?_⟩
  intro ε hε
  obtain ⟨metric, hinv, horder, hsec⟩ := hmetrics ε hε
  have hcompat := metricFiberCompatible_quotientMk_of_affineInvariant ρ haff metric hinv
  refine ⟨descendedMetric metric q hq hsurj hcompat, ?_, ?_⟩
  · exact descendedMetric_inner_self_le metric reference q hq hsurj hcompat href horder
  · exact abs_sectionalCurvature_descendedMetric_le metric q hq hsurj hcompat hsec

variable [ConnectedSpace G] [CompactSpace (MulAction.orbitRel.Quotient Δ G)]

/-- On a compact connected affine quotient the small-curvature metrics have one
finite diameter bound, chosen before the curvature tolerance. -/
theorem exists_boundedDiameter_smallCurvature_metrics_affineQuotient
    (ρ : Γ →* MulAut G) (hρ : ∀ b, ContMDiff I I ∞ (ρ b))
    (haff : ∀ γ : Δ, ∃ a : G, ∃ b : Γ, ∀ x : G, γ • x = a * ρ b x)
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G)) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε →
      ∃ metric : SmoothRiemannianMetric I (MulAction.orbitRel.Quotient Δ G),
        riemannianEDiamOf metric Set.univ ≤ ENNReal.ofReal D ∧
        (∀ x v w, LinearIndependent ℝ ![v, w] → |sectionalCurvature metric x v w| ≤ ε) := by
  obtain ⟨reference, hmetrics⟩ :=
    exists_small_sectionalCurvature_metrics_affineQuotient ρ hρ haff c
  obtain ⟨D, hD, href⟩ := exists_pos_riemannianEDiamOf_univ_le reference
  refine ⟨D, hD, ?_⟩
  intro ε hε
  obtain ⟨metric, horder, hsec⟩ := hmetrics ε hε
  exact ⟨metric, (riemannianEDiamOf_mono_metric metric reference horder Set.univ).trans href,
    hsec⟩

/-- The independent almost-flat converse for an actual compact affine quotient.
The curvature bound times the square of the actual Riemannian diameter is
arbitrarily small; finiteness of the extended diameter is explicit. -/
theorem exists_almostFlat_metric_affineQuotient
    (ρ : Γ →* MulAut G) (hρ : ∀ b, ContMDiff I I ∞ (ρ b))
    (haff : ∀ γ : Δ, ∃ a : G, ∃ b : Γ, ∀ x : G, γ • x = a * ρ b x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ metric : SmoothRiemannianMetric I (MulAction.orbitRel.Quotient Δ G),
      riemannianEDiamOf metric Set.univ ≠ ⊤ ∧
      ∃ K : ℝ, 0 < K ∧
        (∀ x v w, LinearIndependent ℝ ![v, w] → |sectionalCurvature metric x v w| ≤ K) ∧
        K * (riemannianDiamOf metric Set.univ) ^ 2 < ε := by
  obtain ⟨D, hD, hmetrics⟩ :=
    exists_boundedDiameter_smallCurvature_metrics_affineQuotient ρ hρ haff
      (FiniteDimensional.innerProductCore (V := GroupLieAlgebra I G))
  let K := ε / (2 * D ^ 2)
  have hK : 0 < K := div_pos hε (mul_pos (by norm_num) (sq_pos_of_pos hD))
  obtain ⟨metric, hdiam, hsec⟩ := hmetrics K hK
  refine ⟨metric, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiam, K, hK, hsec, ?_⟩
  have hd := riemannianDiamOf_le_of_ediam_le metric Set.univ hD.le hdiam
  have hd0 : 0 ≤ riemannianDiamOf metric Set.univ := ENNReal.toReal_nonneg
  have hs : (riemannianDiamOf metric Set.univ) ^ 2 ≤ D ^ 2 := by nlinarith
  have hprod : K * D ^ 2 = ε / 2 := by
    dsimp only [K]
    field_simp
  calc
    K * (riemannianDiamOf metric Set.univ) ^ 2 ≤ K * D ^ 2 := mul_le_mul_of_nonneg_left hs hK.le
    _ = ε / 2 := hprod
    _ < ε := by linarith

/-- The constructed metric satisfies the public almost-flat metric contract. -/
theorem exists_almostFlatBound_affineQuotient
    (ρ : Γ →* MulAut G) (hρ : ∀ b, ContMDiff I I ∞ (ρ b))
    (haff : ∀ γ : Δ, ∃ a : G, ∃ b : Γ, ∀ x : G, γ • x = a * ρ b x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ metric : SmoothRiemannianMetric I (MulAction.orbitRel.Quotient Δ G),
      metric.AlmostFlatBound ε := by
  obtain ⟨metric, hfinite, K, hK, hsec, hsmall⟩ :=
    exists_almostFlat_metric_affineQuotient ρ hρ haff hε
  exact ⟨metric, hfinite, K, hK.le, hsec, hsmall⟩

/-- A manifold diffeomorphic to the actual affine quotient inherits the
constructed almost-flat metrics by smooth pullback. -/
theorem exists_almostFlatBound_of_diffeomorph_affineQuotient
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
    (ρ : Γ →* MulAut G) (hρ : ∀ b, ContMDiff I I ∞ (ρ b))
    (haff : ∀ γ : Δ, ∃ a : G, ∃ b : Γ, ∀ x : G, γ • x = a * ρ b x)
    (Φ : M ≃ₘ⟮J, I⟯ MulAction.orbitRel.Quotient Δ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ metric : SmoothRiemannianMetric J M, metric.AlmostFlatBound ε := by
  obtain ⟨metric, hmetric⟩ := exists_almostFlatBound_affineQuotient ρ hρ haff hε
  exact ⟨Diffeomorph.pullbackMetricCross metric Φ, hmetric.pullback Φ⟩

end LieGroup
