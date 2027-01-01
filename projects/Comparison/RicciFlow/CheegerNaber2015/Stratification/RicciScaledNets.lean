/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.ConeSplittingAtScale
import RicciFlow.CheegerNaber2015.Stratification.RicciConeSplitting
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! Uniform original-ball nets on all small length scales from the original Ricci lower bound. -/

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
open Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A single net bound, depending only on dimension, κ and relative mesh, covers B_{3r}
at every radius 0<r≤1. The argument scales the genuine Riemannian metric. -/
theorem hasBallNet_scaled_of_ricci_lower (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (p : M) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(κ ^ 2))))
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hr₁ : r ≤ 1) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    HasBallNet p (3 * r) (s * r) (ricciUnitScaleCoverBound (Module.finrank ℝ E) κ s) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let m : MetricSpace M := .ofT0PseudoMetricSpace M
  let a := r⁻¹ ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hr)
  let g' := scaleMetric a ha g
  let d' : MetricSpace M := by
    let : PseudoMetricSpace M := g'.toPseudoMetricSpace
    exact .ofT0PseudoMetricSpace M
  let K := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(κ ^ 2))
  have hK : K ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr (sq_nonneg _))
  have hRic' : RicciBoundedBelow g' K := by
    intro x v
    change K * (scaleMetric a ha g).inner x v v ≤ ricciTensor (scaleMetric a ha g) x v v
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    have hpos : 0 ≤ g.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos x v hv).le
    have h₁ : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr₁
    have h₂ : 1 ≤ a := one_le_pow₀ h₁
    exact (mul_le_mul_of_nonpos_left (le_mul_of_one_le_left hpos h₂) hK).trans (hRic x v)
  have H := hasBallNet_of_ricci_lower g' (hg.scaleMetric _ _) p hκ hRic' hs
  have he (x y : M) : @dist M m.toDist x y = r * @dist M d'.toDist x y := by
    change (riemannianEDistOf g x y).toReal = r * (riemannianEDistOf g' x y).toReal
    rw [show riemannianEDistOf g' x y = ENNReal.ofReal (Real.sqrt a) * riemannianEDistOf g x y
      from edistOf_scale a ha g x y, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_pos.mpr hr).le, mul_inv_cancel_left₀ hr.ne']
  exact @HasBallNet.map_similarity M M d' m p 3 s _ H (Equiv.refl M) r hr he _ _
    (mul_comm _ _) (mul_comm _ _)

end DifferentialGeometry
