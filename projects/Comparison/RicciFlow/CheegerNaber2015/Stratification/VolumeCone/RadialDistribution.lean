/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialLaplacian

/-! Distributional Laplacian comparison for the original truncated radial energy. -/

noncomputable section

open Bundle Manifold Filter Set MeasureTheory
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Squared radial distance capped at R². Its complement to R² is a compact radial cutoff on
a complete manifold. -/
def cappedSquaredDistance (g : SmoothRiemannianMetric I M) (o : M) (R : ℝ) (x : M) : ℝ :=
  (min R (riemannianEDistOf g o x).toReal) ^ 2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_lipschitz_cappedSquaredDistance (g : SmoothRiemannianMetric I M)
    (o : M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, ∀ x y, edist (cappedSquaredDistance g o R x) (cappedSquaredDistance g o R y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let f := fun x : M => min R (dist o x)
  have hf : LipschitzWith 1 f := (LipschitzWith.dist_right o).const_min R
  have hp : ContDiff ℝ ∞ (fun t : ℝ => t ^ 2) := contDiff_id.pow 2
  obtain ⟨L, hL⟩ := hp.contDiffOn.exists_lipschitzOnWith (by simp) (convex_Icc (0 : ℝ) R)
    isCompact_Icc
  have hmem (x : M) : f x ∈ Icc 0 R := ⟨le_min hR dist_nonneg, min_le_left _ _⟩
  refine ⟨L, fun x y => (hL (hmem x) (hmem y)).trans (mul_le_mul' (le_refl (L : ℝ≥0∞)) ?_)⟩
  rw [← SmoothRiemannianMetric.toPseudoMetricSpace_edist g]
  simpa only [ENNReal.coe_one, one_mul] using hf x y

/-- The cap contributes a nonpositive boundary measure. On the entire manifold the original
capped square satisfies Δu ≤ 2n + 2(n−1)qR in distributions. -/
theorem isLaplacianLEDistributionalOn_cappedSquaredDistance (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hRic : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    IsLaplacianLEDistributionalOn g (cappedSquaredDistance g o R)
      (fun _ => 2 * (Module.finrank ℝ E : ℝ) + 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q * R)
      univ := by
  obtain ⟨L, hL⟩ := exists_lipschitz_cappedSquaredDistance g o hR
  apply isLaplacianLEDistributionalOn_of_lipschitz_lower_tests g hL isOpen_univ
  intro x _ ψ hψ hm
  let r := fun y => (riemannianEDistOf g o y).toReal
  by_cases hx : r x ≤ R
  · have he : cappedSquaredDistance g o R x = r x ^ 2 := by
      change (min R (r x)) ^ 2 = _
      rw [min_eq_right hx]
    have hle (y : M) : cappedSquaredDistance g o R y ≤ r y ^ 2 :=
      pow_le_pow_left₀ (le_min hR ENNReal.toReal_nonneg) (min_le_right _ _) 2
    have hmin : IsLocalMin (fun y => r y ^ 2 - ψ y) x := by
      filter_upwards [hm] with y hy
      exact (show r x ^ 2 - ψ x ≤ cappedSquaredDistance g o R y - ψ y by
        rwa [← he]).trans (sub_le_sub_right (hle y) _)
    exact (laplacian_lower_test_squared_distance_le g hg hq hRic hψ hmin).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hx (by positivity)) _)
  · have he : cappedSquaredDistance g o R x = R ^ 2 := by
      change (min R (r x)) ^ 2 = _
      rw [min_eq_left (le_of_not_ge hx)]
    have hle (y : M) : cappedSquaredDistance g o R y ≤ R ^ 2 :=
      pow_le_pow_left₀ (le_min hR ENNReal.toReal_nonneg) (min_le_left _ _) 2
    have hmax : ∀ᶠ y in 𝓝 x, ψ y ≤ ψ x := by
      filter_upwards [hm] with y hy
      change cappedSquaredDistance g o R x - ψ x ≤ cappedSquaredDistance g o R y - ψ y at hy
      linarith [hle y]
    have HH := Geometry.Topology.laplacian_le_of_smooth_upper_support g hψ
      (contMDiffAt_const (c := ψ x)) rfl hmax
    rw [laplacian_const] at HH
    exact HH.trans (by positivity)

end DifferentialGeometry
