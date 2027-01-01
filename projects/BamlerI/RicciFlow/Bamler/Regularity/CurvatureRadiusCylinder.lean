/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Curvature bounds on expanding normalized cylinders

The normalized sequence in the proof of Theorem 10.2 of Bamler I,
arXiv:2008.07093v3, has a positive curvature-radius lower bound on
terminal open balls and closed backward time intervals. This produces
one explicit curvature bound, independent of both exhaustion parameters.
Each fixed closed cylinder is eventually contained in the original one.

This is a source-hypothesis producer, not a point-selection, rescaling,
compactness, or regularity theorem. No Ricci equation is needed to evaluate
the actual curvature-radius condition at its own center and time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

/-- Any positive radius strictly below the actual curvature radius bounds
the intrinsic curvature at the same point and time, including time endpoints. -/
theorem curvDerivNorm_zero_le_of_lt_curvatureRadius
    (S : SolutionOn (I := I) (M := M) D) {x : M} {t r : ℝ}
    (ht : t ∈ D.carrier) (hr : 0 < r)
    (h : ENNReal.ofReal r < curvatureRadius S x t) :
    curvDerivNorm 0 (S.base.metric t) x ≤ r⁻¹ ^ 2 := by
  have hb := isCurvatureRadius_of_lt S hr h
  change Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) x 4
    (S.base.rm04 t x)) ≤ r⁻¹ ^ 2
  exact hb.2 t ht (by simpa only [sub_self, abs_zero] using sq_nonneg r) x
    (by simpa only [riemannianEDistOf_self] using ENNReal.ofReal_pos.mpr hr)

end DifferentialGeometry.PDE.RicciFlow

namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem eventually_cylinder_margin {A : ℕ → ℝ}
    (hA : Tendsto A atTop atTop) (R T : ℝ) :
    ∀ᶠ j in atTop, R < A j ∧ T ≤ (A j) ^ 2 := by
  filter_upwards [hA.eventually_ge_atTop (max (R + 1) (T + 1))] with j hj
  have hR : R + 1 ≤ A j := (le_max_left _ _).trans hj
  have hTA : T + 1 ≤ A j := (le_max_right _ _).trans hj
  refine ⟨by linarith only [hR], ?_⟩
  nlinarith only [hTA, sq_nonneg (A j - 1 / 2)]

/-- A positive lower curvature radius on terminal open expanding cylinders
produces eventual closed-slab admission and an explicit intrinsic curvature
bound on every fixed terminal closed cylinder. The coefficient
`((r₀ / 2)⁻¹)²` is chosen before both spatial and temporal radii.
No flow is assumed ancient and no curvature estimate is supplied. -/
theorem eventually_curvature_bounds_of_expanding_curvatureRadius
    (X : PointedRiemannianSeq.{u, uE, uH} I) (D : ℕ → RealTimeInterval)
    (S : ∀ j, SolutionOn (I := I) (M := (X.obj j).M) (D j))
    (A : ℕ → ℝ) (hA : Tendsto A atTop atTop)
    (hcarrier : ∀ j, Icc (-((A j) ^ 2)) 0 ⊆ (D j).carrier)
    (hregular : ∀ j, Ioo (-((A j) ^ 2)) 0 ⊆ (D j).regular)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hradius : ∀ j, ∀ t ∈ Icc (-((A j) ^ 2)) 0,
      ∀ x ∈ riemannianBallOf ((S j).base.metric 0) (X.obj j).basepoint (A j),
        ENNReal.ofReal r₀ ≤ curvatureRadius (S j) x t) :
    (∀ T : ℝ, 0 < T → ∀ᶠ j in atTop,
      Icc (-T) 0 ⊆ (D j).carrier ∧ Ioo (-T) 0 ⊆ (D j).regular) ∧
    (∀ R T : ℝ, 0 ≤ R → 0 < T → ∀ᶠ j in atTop,
      ∀ t ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        curvDerivNorm 0 ((S j).base.metric t) x ≤ (r₀ / 2)⁻¹ ^ 2 ∧
        curvDerivNormSq 0 ((S j).base.metric t) x ≤ ((r₀ / 2)⁻¹ ^ 2) ^ 2) := by
  constructor
  · intro T _hT
    filter_upwards [eventually_cylinder_margin hA 0 T] with j hj
    constructor
    · intro t ht
      exact hcarrier j ⟨by linarith only [ht.1, hj.2], ht.2⟩
    · intro t ht
      exact hregular j ⟨by linarith only [ht.1, hj.2], ht.2⟩
  · intro R T hR _hT
    filter_upwards [eventually_cylinder_margin hA R T] with j hj
    intro t ht x hx
    have htA : t ∈ Icc (-((A j) ^ 2)) 0 :=
      ⟨by linarith only [ht.1, hj.2], ht.2⟩
    have hxA : x ∈ riemannianBallOf ((S j).base.metric 0)
        (X.obj j).basepoint (A j) := by
      rw [hterminal]
      exact hx.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (hR.trans_lt hj.1)).mpr hj.1)
    have hrhalf : 0 < r₀ / 2 := half_pos hr₀
    have hlt : ENNReal.ofReal (r₀ / 2) < curvatureRadius (S j) x t :=
      ((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (by linarith only [hr₀])).trans_le
        (hradius j t htA x hxA)
    have hb := curvDerivNorm_zero_le_of_lt_curvatureRadius
      (S j) (hcarrier j htA) hrhalf hlt
    exact ⟨hb, (Real.sqrt_le_iff.mp hb).2⟩

end RicciFlow.Bamler.Regularity
