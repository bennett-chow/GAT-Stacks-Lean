/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DirichletEstimate
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CorrectedField

/-! # Comparison between compact Dirichlet exhaustions

Two solutions with the same inhomogeneous term differ by a drift-harmonic
field. Bochner's identity and compact sublevel comparison give a direct
Cauchy estimate for the corrections constructed in Zhao–Zhu, Lemma 3.2.
-/

noncomputable section
open Bundle Filter Set Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- Equal forcing on a sublevel bounds the metric distance of two smooth sections
at every point by their largest boundary discrepancy. -/
theorem NormalizedSmoothSoliton.vector_dirichlet_comparison (h : NormalizedSmoothSoliton g f)
    (U V : Vec) {t D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ y, f y < t →
      weightedVectorLaplacian g (-f) U y = weightedVectorLaplacian g (-f) V y)
    (hbd : ∀ y, f y = t → Real.sqrt (g.inner y (U y - V y) (U y - V y)) ≤ D)
    (x : M) (hx : f x ≤ t) : Real.sqrt (g.inner x (U x - V x) (U x - V x)) ≤ D := by
  let W : Vec := U + (-1 : ℝ) • V
  have hW (y : M) : W y = U y - V y := by simp [W, sub_eq_add_neg]
  let u := vectorPairing g W W
  have hΔ (y : M) (hy : f y < t) : 0 ≤ weightedLaplacian g (-f) u y := by
    have hz : weightedVectorLaplacian g (-f) W y = 0 := by
      rw [show W = U + (-1 : ℝ) • V from rfl, weightedVectorLaplacian_add_smul, hQ y hy]
      simp
    have hpos : 0 ≤ vectorDerivativePairing g W W y :=
      Finset.sum_nonneg fun i _ => metric_inner_self_nonneg g y _
    change 0 ≤ weightedLaplacian g (-f) (vectorPairing g W W) y
    rw [weightedLaplacian_vectorPairing, hz]
    simpa only [map_zero, zero_apply, zero_add] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos
  have hb (y : M) (hy : f y = t) : u y ≤ D ^ 2 := by
    change g.inner y (W y) (W y) ≤ _
    rw [hW]
    exact (Real.sqrt_le_left hD).mp (hbd y hy)
  apply (Real.sqrt_le_left hD).mpr
  simpa only [u, vectorPairing, ContMDiffMap.coeFn_mk, hW] using
    le_of_weightedLaplacian_nonneg_on_sublevel g (-f) f u (h.compact_sublevels t)
      (fun y _ => (normalized_weightedLaplacian_potential h y).symm ▸ zero_lt_one) hΔ hb x hx

/-- Quantitative Cauchy bound on nested sublevels. The estimate holds all the way
to the smaller boundary; the bound tends to zero as that boundary tends to infinity. -/
theorem NormalizedSmoothSoliton.vector_exhaustion_comparison (h : NormalizedSmoothSoliton g f)
    (U V : Vec) {s t e a B : ℝ} (hst : s ≤ t) (he : 0 < e)
    (ha : 2 * (1 + 2 * e) ≤ a) (hB : 0 ≤ B)
    (hQ : ∀ y, f y < s →
      weightedVectorLaplacian g (-f) V y = weightedVectorLaplacian g (-f) U y)
    (hF : ∀ y, f y < t →
      Real.sqrt (g.inner y (weightedVectorLaplacian g (-f) V y)
        (weightedVectorLaplacian g (-f) V y)) ≤ B * (a + f y) ^ (-e - 1))
    (hU : ∀ y, f y = s → U y = 0) (hV : ∀ y, f y = t → V y = 0)
    (x : M) (hx : f x ≤ s) :
    Real.sqrt (g.inner x (V x - U x) (V x - U x)) ≤ (2 * B / e) * (a + s) ^ (-e) := by
  have hpos : 0 < a + s := by linarith [h.toChart.potential_nonneg x]
  apply h.vector_dirichlet_comparison V U
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hB) he.le)
      (Real.rpow_pos_of_pos hpos _).le) hQ _ x hx
  intro y hy
  rw [hU y hy, sub_zero, ← hy]
  exact h.vector_dirichlet_decay V he ha hB hF hV y (hy ▸ hst)

end BryantBlueprint
