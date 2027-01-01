/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Strict-radius bounds for the actual Riemann tensor

The original solution and its full actual time interval are retained. The
export includes both sides of the pole and intersects only with the source
carrier; no past truncation or replacement metric is used.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Regularity

/-- A lower bound for the original two-sided curvature radius controls the
actual metric Riemann tensor on every strictly smaller two-sided cylinder. -/
theorem riemann_norm_le_of_curvatureRadius_lower_bound
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    {p : M} {T η : ℝ} (hη : 0 < η)
    (hR : ENNReal.ofReal η ≤ curvatureRadius S p T)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 η) {s : ℝ} (hs : s ∈ J.carrier)
    (hst : s ∈ Icc (T - ρ ^ 2) (T + ρ ^ 2)) {y : M}
    (hy : y ∈ riemannianBallOf (S.base.metric T) p ρ) :
    Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric s) y 4
      (metricRm04At (S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  have hradius : ENNReal.ofReal ρ < curvatureRadius S p T :=
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hρ.2).trans_le hR
  have hcurv := isCurvatureRadius_of_lt S hρ.1 hradius
  have htime : |s - T| ≤ ρ ^ 2 :=
    abs_le.mpr ⟨by linarith only [hst.1], by linarith only [hst.2]⟩
  simpa only [SolutionFamily.rm04, metricRm04_apply] using hcurv.2 s hs htime y hy

end RicciFlow.Bamler.Regularity
