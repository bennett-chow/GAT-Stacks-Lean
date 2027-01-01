/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Regularity.CurvatureRadiusContinuity
import RicciFlow.VolumeDichotomy.ClosedMovingBallCurvatureTransfer

/-! # The actual curvature tensor is controlled by the actual capped radius -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

/-- Every positive finite cap of the native extended radius is genuinely
admissible on the original intersected time window, including its endpoints. -/
theorem closedPast_capped_curvatureRadius_admissible
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    (hD : D.carrier.OrdConnected) {t r : ℝ} (ht : t ∈ D.carrier) (hr : 0 < r) (x : M) :
    IsCurvatureRadius S x t (min (curvatureRadius S x t) (ENNReal.ofReal r)).toReal := by
  let R := min (curvatureRadius S x t) (ENNReal.ofReal r)
  have hp : 0 < R := lt_min (curvatureRadius_pos S hS ht x) (ENNReal.ofReal_pos.mpr hr)
  have hnt : R ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top)
  have hreal : 0 < R.toReal := ENNReal.toReal_pos hp.ne' hnt
  apply isParabolicBoundRadius_of_forall_lt hD ht hreal
    (fun y => hS.continuousOn_riemannNorm_time y)
  intro ρ hρ hρR
  have hlt : ENNReal.ofReal ρ < R := by
    have hh := (ENNReal.ofReal_lt_ofReal_iff hreal).2 hρR
    simpa only [ENNReal.ofReal_toReal hnt] using hh
  exact isCurvatureRadius_of_lt S hρ (hlt.trans_le (min_le_left _ _))

/-- The actual curvature weight is bounded by the actual capped inverse
radius weight. Infinity of the untruncated radius is harmless. -/
theorem closedPast_curvature_weight_le_capped_radius
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    (hD : D.carrier.OrdConnected) {t r ε : ℝ} (ht : t ∈ D.carrier)
    (hr : 0 < r) (hε : ε < 1) (x : M) :
    ENNReal.ofReal (riemannNorm (S.base.metric t) x ^ (2-ε)) ≤
      (min (curvatureRadius S x t) (ENNReal.ofReal r)) ^ (-(4-2*ε)) := by
  let R := min (curvatureRadius S x t) (ENNReal.ofReal r)
  have hp : 0 < R := lt_min (curvatureRadius_pos S hS ht x) (ENNReal.ofReal_pos.mpr hr)
  have hnt : R ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top)
  have hreal : 0 < R.toReal := ENNReal.toReal_pos hp.ne' hnt
  have hadm := closedPast_capped_curvatureRadius_admissible S hS hD ht hr x
  have hcenter := hadm.2 t ht (by simp only [sub_self,abs_zero]; positivity) x
    (by
      change riemannianEDistOf (S.base.metric t) x x < ENNReal.ofReal R.toReal
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hreal)
  change riemannNorm (S.base.metric t) x ≤ R.toReal⁻¹^2 at hcenter
  have hn : 0 ≤ riemannNorm (S.base.metric t) x := Real.sqrt_nonneg _
  have hpow := Real.rpow_le_rpow hn hcenter (by linarith : 0 ≤ 2-ε)
  have hid : (R.toReal⁻¹^2)^(2-ε) = R.toReal^(-(4-2*ε)) := by
    have he : R.toReal⁻¹^2 = R.toReal^(-2 : ℝ) := by
      simp only [Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
    rw [he,← Real.rpow_mul hreal.le]
    congr 1
    ring
  calc
    ENNReal.ofReal (riemannNorm (S.base.metric t) x ^ (2-ε)) ≤
        ENNReal.ofReal (R.toReal^(-(4-2*ε))) := ENNReal.ofReal_le_ofReal (hid ▸ hpow)
    _ = R^(-(4-2*ε)) := by
      rw [← ENNReal.ofReal_rpow_of_pos hreal, ENNReal.ofReal_toReal hnt]

end RicciFlow.VolumeDichotomy
