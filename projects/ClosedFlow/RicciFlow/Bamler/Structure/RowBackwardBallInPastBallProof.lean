/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitCoreChildren
import RicciFlow.Bamler.Structure.RowRadiusFloorOfCurvatureBoundProof

/-! # Backward balls stay in the enlarged past ball

Proof of `RowBackwardBallInPastBallStatement` (child 3 of
`CentredPastFlatLimitCoreChildren.lean`). Generic Ricci flow: local distance distortion under
a Ricci bound and first exit.

Let `n = dim E`, `C = n² |K|` and `σ = min (1/16) (e^{-C})`. For `x` with `d_{t₀}(p, x) < R`
and `s ∈ [t₀, t₀ + 1/16]`, the time `s - σ²` lies in `[t₀ - 1/16, t₀ + 3/32]`, and the
time-`t₀` ball `B(x, 1)` lies in `B(p, R + 1)`, where `|Ric| ≤ n² |Rm| ≤ C` over the window.
The sharp local ball containment `ball_subset_of_local_ricci_norm` gives
`B_{g(s - σ²)}(x, e^{-3C/32}) ⊆ B_{g(t₀)}(x, 1)`, and `σ ≤ e^{-3C/32}`; the triangle
inequality concludes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`RowBackwardBallInPastBallStatement`.** -/
theorem rowBackwardBallInPastBall : RowBackwardBallInPastBallStatement.{u} E := by
  intro K
  set C : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * |K|
  have hC : 0 ≤ C := by positivity
  set σ : ℝ := min (1 / 16) (Real.exp (-C))
  have hσ : 0 < σ := lt_min (by norm_num) (Real.exp_pos _)
  have hσ16 : σ ≤ 1 / 16 := min_le_left _ _
  have hσe : σ ≤ Real.exp (-C) := min_le_right _ _
  refine ⟨σ, hσ, hσ16, ?_⟩
  intro X p t₀ R hreg hK x hx s hs y hy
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
  have hσ2 : σ ^ 2 ≤ 1 / 256 := by nlinarith
  have hsW : s - σ ^ 2 ∈ Icc (t₀ - 1 / 16) (t₀ + 3 / 32) :=
    ⟨by linarith [hs.1], by nlinarith [hs.2]⟩
  have hsub := ball_subset_of_local_ricci_norm X.data.S X.data.isSolution
    (a := t₀ - 1 / 16) (b := t₀ + 3 / 32) (K := C) (t := s - σ ^ 2) (t₀ := t₀) (R := 1) hC x
    hslab hreg' hRic hsW ⟨by linarith, by linarith⟩
  rw [timeDisplacementSup_rowWindow] at hsub
  have hσball : σ ≤ Real.exp (-(C * (3 / 32))) * 1 := by
    rw [mul_one]
    exact hσe.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hxy : riemannianEDistOf (X.data.S.base.metric t₀) x y < ENNReal.ofReal 1 :=
    hsub (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hσball))
  calc
    _ ≤ riemannianEDistOf (X.data.S.base.metric t₀) p x +
        riemannianEDistOf (X.data.S.base.metric t₀) x y :=
      riemannianEDistOf_triangle _ _ _ _
    _ < ENNReal.ofReal R + ENNReal.ofReal 1 := ENNReal.add_lt_add hx hxy
    _ = ENNReal.ofReal (R + 1) := (ENNReal.ofReal_add hR.le zero_le_one).symm

end RicciFlow.Bamler.Structure
