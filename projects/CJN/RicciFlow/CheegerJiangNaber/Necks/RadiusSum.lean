/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.EllipsoidCoveringSum
import RicciFlow.CheegerJiangNaber.Transformation.FamilyInverseBounds
import RicciFlow.CheegerJiangNaber.Necks.EllipsoidCovering

/-! Radius-content consequences of the actual normalized-family covering. -/

noncomputable section
open Set Manifold Matrix
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers

/-- The covering coefficient has a dimension-only lower bound when the
original splitting error is at most one and its rank is at most the dimension. -/
theorem dimensional_radius_content_coefficient {n k : ℕ} (hkn : k ≤ n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 / 16 : ℝ) ^ n ≤ ((1 + δ) ^ k)⁻¹ * (1 / 8) ^ k := by
  have hL : 0 < 1 + δ := by linarith
  have hi : (2 : ℝ)⁻¹ ≤ (1 + δ)⁻¹ := inv_anti₀ hL (by linarith)
  have hb : (1 / 16 : ℝ) ≤ (1 + δ)⁻¹ * (1 / 8) := by norm_num at hi ⊢; linarith
  calc
    _ ≤ (1 / 16 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
    _ ≤ ((1 + δ)⁻¹ * (1 / 8)) ^ k := pow_le_pow_left₀ (by norm_num) hb k
    _ = _ := by rw [mul_pow, inv_pow]

section Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual chosen families and covering imply a radius-content lower
bound. The endpoint initial radius one is permitted by open-ball containment. -/
theorem radius_sum_lower_of_family_cover
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {δ ε : ℝ} (h : IsHarmonicSplittingOnBall g u p 2 δ)
    {ι : Type*} [Countable ι] (c : ι → M) (ρ : ι → ℝ)
    (F : ∀ i, PositiveNormalizedSplittingFamily g u (c i) (ρ i) ε)
    (hcenters : ∀ i, riemannianEDistOf g (c i) p ≤ ENNReal.ofReal 1)
    (hcover : Metric.ball (coordinateValue u p) (1 / 8) ⊆
      ⋃ i, ((F i).matrix (ρ i)).inverseEllipsoid (coordinateValue u (c i)) (ρ i)) :
    ENNReal.ofReal (((1 + δ) ^ k)⁻¹ * (1 / 8) ^ k) ≤
      ∑' i, ENNReal.ofReal (ρ i ^ k) := by
  apply Matrix.radius_sum_lower_of_inverseEllipsoid_cover
    (fun i => (F i).matrix (ρ i)) (fun i => coordinateValue u (c i)) ρ
    (fun i => (F i).radius_pos) (inv_pos.mpr (pow_pos (by linarith [h.tolerance_pos]) k))
    (by norm_num) _ (coordinateValue u p) hcover
  intro i
  apply (F i).det_lower_of_subset h le_rfl (F i).radius_le_one
  exact riemannianBallOf_subset_of_edist_add_radius_le g (by norm_num)
    (F i).radius_pos.le (hcenters i) (by linarith [(F i).radius_le_one])

end Intrinsic

section Geometric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The explicit geometric density input implies a quantitative radius sum,
using the proved actual covering and intrinsic determinant bounds. -/
theorem radius_sum_lower_of_coordinate_density
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ ε ℓ : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ) (hkn : k ≤ Module.finrank ℝ E)
    {ι : Type*} [Countable ι] (c : ι → M) (ρ : ι → ℝ)
    (F : ∀ i, PositiveNormalizedSplittingFamily g u (c i) (ρ i) ε)
    (i₀ : ι) (hbase : c i₀ = p)
    (hcenters : ∀ i, riemannianEDistOf g (c i) p ≤ ENNReal.ofReal 1)
    (hℓ : 0 < ℓ) (hfloor : ∀ i, ℓ ≤ ρ i)
    (hδ : δ ≤ coarseNormalizationTolerance (Module.finrank ℝ E) k (1 / 4) 1)
    (hsmall : ε ≤ ellipsoidDescentTolerance (Module.finrank ℝ E))
    (hdensity : HasNormalizedCoordinateDensity u p c ρ F) :
    ENNReal.ofReal (((1 + δ) ^ k)⁻¹ * (1 / 8) ^ k) ≤
      ∑' i, ENNReal.ofReal (ρ i ^ k) :=
  radius_sum_lower_of_family_cover h c ρ F hcenters
    (inverseEllipsoids_cover_of_coordinate_density hg hκ hκ1 hRic h hkn c ρ F i₀
      hbase hℓ hfloor hδ hsmall hdensity)

/-- A dimension-only radius-content lower bound from the same explicit
density input. This does not prove the geometric density or family existence. -/
theorem dimensional_radius_sum_lower_of_coordinate_density
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ ε ℓ : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ) (hkn : k ≤ Module.finrank ℝ E)
    {ι : Type*} [Countable ι] (c : ι → M) (ρ : ι → ℝ)
    (F : ∀ i, PositiveNormalizedSplittingFamily g u (c i) (ρ i) ε)
    (i₀ : ι) (hbase : c i₀ = p)
    (hcenters : ∀ i, riemannianEDistOf g (c i) p ≤ ENNReal.ofReal 1)
    (hℓ : 0 < ℓ) (hfloor : ∀ i, ℓ ≤ ρ i)
    (hδ1 : δ ≤ 1)
    (hδ : δ ≤ coarseNormalizationTolerance (Module.finrank ℝ E) k (1 / 4) 1)
    (hsmall : ε ≤ ellipsoidDescentTolerance (Module.finrank ℝ E))
    (hdensity : HasNormalizedCoordinateDensity u p c ρ F) :
    ENNReal.ofReal ((1 / 16 : ℝ) ^ Module.finrank ℝ E) ≤
      ∑' i, ENNReal.ofReal (ρ i ^ k) :=
  (ENNReal.ofReal_le_ofReal
    (dimensional_radius_content_coefficient hkn h.tolerance_pos.le hδ1)).trans
      (radius_sum_lower_of_coordinate_density hg hκ hκ1 hRic h hkn c ρ F i₀ hbase
        hcenters hℓ hfloor hδ hsmall hdensity)

end Geometric
end CheegerJiangNaber
