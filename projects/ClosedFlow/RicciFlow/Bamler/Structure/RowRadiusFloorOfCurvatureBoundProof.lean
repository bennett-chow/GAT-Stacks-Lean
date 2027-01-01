/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastRadiusFloorProof
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime

/-! # A curvature radius floor from a curvature bound

Proof of `RowRadiusFloorOfCurvatureBoundStatement` (child B of
`CentredPastRadiusFloorProof.lean`). Generic Ricci flow: Bamler arXiv:2008.07093v3
Definition 10.1 (`r_Rm`) and local distance distortion under a Ricci bound.

Let `n = dim E`, `C = n² |K|` and `ρ = min (1/8) (min (|K| + 1)⁻¹ (e^{-C}))`. For `x` with
`d_{t₀}(p, x) < R` and `s ∈ [t₀, t₀ + 1/16]`, the time-`t₀` ball `B(x, 1)` lies in
`B(p, R + 1)`, where `|Ric| ≤ n² |Rm| ≤ C` over `[t₀ - 1/16, t₀ + 3/32]`. The sharp local
ball containment `ball_subset_of_local_ricci_norm` (first exit under a local Ricci bound)
gives `B_{g(s)}(x, e^{-3C/32}) ⊆ B_{g(t₀)}(x, 1)`. Hence every point of the parabolic
neighbourhood of radius `ρ` at `(x, s)` has `|Rm| ≤ K < ρ⁻²`, so `ρ ≤ r_Rm(x, s)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The time displacement of the enlarged window from its reference time. -/
theorem timeDisplacementSup_rowWindow (t₀ : ℝ) :
    Real.timeDisplacementSup (t₀ - 1 / 16) (t₀ + 3 / 32) t₀ = 3 / 32 := by
  rw [Real.timeDisplacementSup_eq_max (by linarith)]
  rw [show t₀ - 1 / 16 - t₀ = -(1 / 16) by ring, show t₀ + 3 / 32 - t₀ = 3 / 32 by ring,
    abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)]
  norm_num

/-- **`RowRadiusFloorOfCurvatureBoundStatement`.** -/
theorem rowRadiusFloorOfCurvatureBound : RowRadiusFloorOfCurvatureBoundStatement.{u} E := by
  intro K
  set C : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * |K|
  have hC : 0 ≤ C := by positivity
  set ρ : ℝ := min (1 / 8) (min (|K| + 1)⁻¹ (Real.exp (-C)))
  have hρ : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (Real.exp_pos _))
  have hρ8 : ρ ≤ 1 / 8 := min_le_left _ _
  have hρK : ρ ≤ (|K| + 1)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hρe : ρ ≤ Real.exp (-C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ, ?_⟩
  intro X p t₀ R hreg hK x hx s hs
  have hR : 0 < R := ENNReal.ofReal_pos.mp (zero_le.trans_lt hx)
  have hslab : Icc (t₀ - 1 / 16) (t₀ + 3 / 32) ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  have hreg' : Ioo (t₀ - 1 / 16) (t₀ + 3 / 32) ⊆ X.domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hRic : ∀ r ∈ Icc (t₀ - 1 / 16) (t₀ + 3 / 32), ∀ z,
      riemannianEDistOf (X.data.S.base.metric t₀) x z < ENNReal.ofReal 1 →
        Real.sqrt (normSq0S (X.data.S.base.metric r) z 2 (X.data.S.ricciAt r z)) ≤ C := by
    intro r hr z hz
    have hpz : riemannianEDistOf (X.data.S.base.metric t₀) p z < ENNReal.ofReal (R + 1) :=
      calc
        _ ≤ riemannianEDistOf (X.data.S.base.metric t₀) p x +
            riemannianEDistOf (X.data.S.base.metric t₀) x z :=
          riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal R + ENNReal.ofReal 1 := ENNReal.add_lt_add hx hz
        _ = ENNReal.ofReal (R + 1) := (ENNReal.ofReal_add hR.le zero_le_one).symm
    have h2 := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
      X.data.S.base.metric X.domain r z
    have h3 : Real.sqrt (normSq0S (X.data.S.base.metric r) z 2 (X.data.S.ricciAt r z)) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (X.data.S.base.metric r) z 4 (X.data.S.base.rm04 r z)) := h2
    have hb := (hK z hpz r hr).trans (le_abs_self K)
    exact h3.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have hsW : s ∈ Icc (t₀ - 1 / 16) (t₀ + 3 / 32) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub := ball_subset_of_local_ricci_norm X.data.S X.data.isSolution
    (a := t₀ - 1 / 16) (b := t₀ + 3 / 32) (K := C) (t := s) (t₀ := t₀) (R := 1) hC x
    hslab hreg' hRic hsW ⟨by linarith, by linarith⟩
  rw [timeDisplacementSup_rowWindow] at hsub
  have hρball : ρ ≤ Real.exp (-(C * (3 / 32))) * 1 := by
    rw [mul_one]
    exact hρe.trans (Real.exp_le_exp.mpr (by nlinarith))
  apply IsParabolicBoundRadius.le_radius
  refine ⟨hρ, ?_⟩
  intro s' _ hss' y hy
  have hy' : riemannianEDistOf (X.data.S.base.metric s) x y < ENNReal.ofReal ρ := hy
  have hxy : riemannianEDistOf (X.data.S.base.metric t₀) x y < ENNReal.ofReal 1 :=
    hsub (lt_of_lt_of_le hy' (ENNReal.ofReal_le_ofReal hρball))
  have hpy : riemannianEDistOf (X.data.S.base.metric t₀) p y < ENNReal.ofReal (R + 1) :=
    calc
      _ ≤ riemannianEDistOf (X.data.S.base.metric t₀) p x +
          riemannianEDistOf (X.data.S.base.metric t₀) x y :=
        riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal R + ENNReal.ofReal 1 := ENNReal.add_lt_add hx hxy
      _ = ENNReal.ofReal (R + 1) := (ENNReal.ofReal_add hR.le zero_le_one).symm
  have hρ2 : ρ ^ 2 ≤ 1 / 64 := by nlinarith
  have habs := abs_le.mp hss'
  have hs'W : s' ∈ Icc (t₀ - 1 / 16) (t₀ + 3 / 32) :=
    ⟨by linarith [hs.1, habs.1, hρ2], by linarith [hs.2, habs.2, hρ2]⟩
  have hbound := hK y hpy s' hs'W
  have hinv : |K| + 1 ≤ ρ⁻¹ := (le_inv_comm₀ hρ (by positivity)).mp hρK
  have hinv1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr (by linarith)
  have hsq : ρ⁻¹ ≤ ρ⁻¹ ^ 2 := by nlinarith
  change Real.sqrt (normSq0S (X.data.S.base.metric s') y 4 (X.data.S.base.rm04 s' y)) ≤ ρ⁻¹ ^ 2
  linarith [le_abs_self K, hbound, hinv, hsq]

end RicciFlow.Bamler.Structure
