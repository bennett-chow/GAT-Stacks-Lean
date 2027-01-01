/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSqrtLipschitz
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthTimeRatio
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedDensityTails
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The spacetime window and the volume seen from a reduced-distance center

A low-cost center at backward time one controls the scalar curvature on fixed
spatial balls over the half-time interval. A radius chosen before the ancient
flow or the center contains all but a prescribed amount of reduced mass.
-/

noncomputable section

open Set MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped ContDiff ENNReal

namespace RicciFlow.ReducedCenter

/-- At time one the scalar part of the axial reduced cost on the pictured
cylinder integrates to `1 - π / 4`, using the square-root time parameter. -/
theorem cylinder_axial_cost_time_one (z : ℝ) :
    (∫ u in (0 : ℝ)..1, (1 - (1 + u ^ 2)⁻¹)) + z ^ 2 / 4 =
      1 - Real.pi / 4 + z ^ 2 / 4 := by
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const,
    integral_inv_one_add_sq, Real.arctan_zero, Real.arctan_one]
  · simp
  · exact intervalIntegrable_const
  · apply Continuous.intervalIntegrable
    apply (continuous_const.add (continuous_id.pow 2)).inv₀
    intro u
    change 1 + u ^ 2 ≠ 0
    positivity

universe u

private abbrev ThreeModel := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))
private abbrev AncientFlow := PointedFlowData.{u, 0, 0} (I := ThreeModel) ancientTimeInterval

private local instance (F : AncientFlow.{u}) : TopologicalSpace F.M := F.topology
private local instance (F : AncientFlow.{u}) : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M :=
  F.charted
private local instance (F : AncientFlow.{u}) : IsManifold ThreeModel ∞ F.M := F.smooth
private local instance (F : AncientFlow.{u}) : T2Space F.M := F.t2
private local instance (F : AncientFlow.{u}) : SigmaCompactSpace F.M := F.sigmaCompact
private local instance (F : AncientFlow.{u}) : MeasurableSpace F.M := borel F.M
private local instance (F : AncientFlow.{u}) : BorelSpace F.M := ⟨rfl⟩

/-- One fixed ball at backward time one controls the actual reduced distances
and the actual scalar curvatures for all backward times from one half to one. -/
theorem half_window (F : AncientFlow.{u}) {κ : ℝ} (hF : IsAncientKappaSolution κ F)
    (p q x : F.M) {D A : ℝ} (hD : 0 ≤ D) (hq : redLength F.S 0 p q 1 ≤ A)
    (hd : riemannianEDistOf (F.S.base.metric (-1)) q x ≤ ENNReal.ofReal D)
    {τ : ℝ} (hτ : τ ∈ Icc (1 / 2 : ℝ) 1) :
    let L := (Real.sqrt A + Real.sqrt 3 / 2 * D) ^ 2
    redLength F.S 0 p x τ ≤ 4 * L ∧ F.S.scalar (-τ) x ≤ 24 * L := by
  have hτpos : 0 < τ := by linarith [hτ.1]
  have hscaled : riemannianEDistOf
      (scaleMetric (1 : ℝ)⁻¹ (inv_pos.mpr one_pos) (F.S.base.metric (-1))) q x ≤
        ENNReal.ofReal D := by simpa only [edistOf_scale, inv_one, Real.sqrt_one,
          ENNReal.ofReal_one, one_mul] using hd
  have horig := redLength_le_of_rescaled_distance_le F hF p q x one_pos hD hq hscaled
  have hratio := ancient_redLength_le_mul_sq_time_ratio_of_le F hF p x hτpos hτ.2
  have hone : 1 / τ ≤ 2 := (div_le_iff₀ hτpos).mpr (by linarith [hτ.1])
  have hpow : (1 / τ) ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hone 2
  let L := (Real.sqrt A + Real.sqrt 3 / 2 * D) ^ 2
  have hL : 0 ≤ L := sq_nonneg _
  have hred : redLength F.S 0 p x τ ≤ 4 * L := by
    calc
      _ ≤ _ := hratio.trans (mul_le_mul_of_nonneg_left horig (sq_nonneg _))
      _ ≤ _ := by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
          (mul_le_mul_of_nonneg_right hpow hL)
  refine ⟨hred, ?_⟩
  have hR := scalar_le_three_mul_redLength_div_of_ancient F hF p x hτpos
  apply hR.trans ((div_le_iff₀ hτpos).mpr ?_)
  change 3 * redLength F.S 0 p x τ ≤ 24 * L * τ
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hτ.1)]

/-- Every point has a quadratic reduced-distance lower bound relative to the
same mark on the tested time slice. The mark only needs a cost upper bound. -/
theorem gaussian_cost_floor (F : AncientFlow.{u}) {κ : ℝ} (hF : IsAncientKappaSolution κ F)
    (p q x : F.M) {τ B : ℝ} (hτ : 0 < τ) (hq : redLength F.S 0 p q τ ≤ B) :
    ((riemannianEDistOf (F.S.base.metric (-τ)) q x).toReal) ^ 2 / (9216 * τ) - 1 - B ≤
      redLength F.S 0 p x τ := by
  have h := ancientKappa_reducedCost_two_point_between F hF p q x hτ
  change (1 / (576 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) + 1) ^ 2)) *
      _ / τ - 1 - redLength F.S 0 p q τ ≤ redLength F.S 0 p x τ at h
  norm_num at h
  have hid (d : ℝ) : d ^ 2 / (9216 * τ) = (1 / 9216 : ℝ) * d ^ 2 / τ := by ring
  rw [hid]
  linarith

/-- In normalized time the tightness radius is chosen once for all the ancient
flows, all low-cost marks and every interior time of the half window. -/
theorem uniform_half_window_tail {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (F : AncientFlow.{u}) {κ : ℝ}, IsAncientKappaSolution κ F →
      ∀ p q : F.M, redLength F.S 0 p q 1 ≤ 3 / 2 → ∀ τ ∈ Icc (1 / 2 : ℝ) 1,
        (∫⁻ x in {x : F.M | (N : ℝ) ≤ (riemannianEDistOf (F.S.base.metric (-τ)) q x).toReal},
          ENNReal.ofReal (redDensity F.S 0 p x τ) ∂riemannianVolumeMeasure ThreeModel F.M
            (F.S.base.metric (-τ))) < ε := by
  obtain ⟨N, hN⟩ := exists_uniform_ancient_redDensity_tail_bound.{u, 0, 0} (I := ThreeModel)
    (a := 1 / 2) (b := 1) (B := 6) (by norm_num) (by norm_num) hε
  refine ⟨N, ?_⟩
  intro F κ hF p q hq τ hτ
  apply hN F hF p q hτ
  have hpos : 0 < τ := by linarith [hτ.1]
  have hc := ancient_redLength_le_mul_sq_time_ratio_of_le F hF p q hpos hτ.2
  have h2 : 1 / τ ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith [hτ.1])
  have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / τ) h2 2
  calc
    _ ≤ _ := hc.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
    _ ≤ _ := by nlinarith

end RicciFlow.ReducedCenter

end
