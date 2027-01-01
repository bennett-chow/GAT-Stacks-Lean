/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatUnderFloorProof
import RicciFlow.Geometry.Flow.RicciFlow.LocalInteriorShi
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeBridge
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric

/-! # Shi bounds on a backward parabolic ball

Proof of `RowBackwardShiBoundStatement` (child 2 of `centredPastFlatUnderFloor_of_children`,
Bamler III, arXiv:2009.03243v2, proof of `Lem_improve_rrm_10`).

* Distortion: `|Ric| ≤ n² |Rm| ≤ n² σ⁻²` on `B_{g(s-σ²)}(x, σ) × [s - σ², s]`, so the sharp local
  ball containment `ball_subset_of_local_ricci_norm` (with its first-exit argument) puts the
  `g(s)`-ball of radius `h = e^{-n²} σ / 4` inside `B_{g(s-σ²)}(x, σ/4)`.
* Shi: `localInteriorShi` with `t₀ = s`, `T = σ²`, `K = σ⁻²`, `r = σ/2` on the window
  `[s - 2σ², s + σ²]` bounds `|∇^k Rm|(·, s)` on the closed `g(s-σ²)`-ball of radius `σ/4`
  by `localInteriorShiConst n k σ⁻² (σ/2) σ²`; `C` is the sum of these over `k ≤ m`. The
  norm bridge is `nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq`.
* In dimension `0` every curvature tensor has norm `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Flow.LocalInteriorShi
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In dimension zero every curvature derivative of a row metric has norm zero. -/
theorem rowCurvDerivNorm_eq_zero_of_finrank_eq_zero (hE : Module.finrank ℝ E = 0)
    (X : ClosedUnitRicciSource.{u} E) (k : ℕ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) X.data.M) (y : X.data.M) :
    curvDerivNorm k g y = 0 := by
  have hx : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) = 0 := hE
  let b := Module.finBasis ℝ (TangentSpace 𝓘(ℝ, E) y)
  rw [hx] at b
  have h0 : curvDerivNormSq k g y = 0 := by
    rw [curvDerivNormSq, normSq0S_eq_coord g y (k + 4) b (basisInvMetric g y b)
      (basisInvMetric_isInverse g y b)]
    refine Finset.sum_eq_zero (fun I0 _ => Finset.sum_eq_zero (fun J0 _ => ?_))
    exact Fin.elim0 (I0 ⟨0, by omega⟩)
  rw [curvDerivNorm, h0, Real.sqrt_zero]

/-- **`RowBackwardShiBoundStatement`, proved**: local interior Shi estimates plus sharp local
distance distortion. See the module docstring. -/
theorem rowBackwardShiBound : RowBackwardShiBoundStatement.{u} E := by
  intro m σ hσ
  have hK : 0 < σ⁻¹ ^ 2 := by positivity
  have hσ2 : 0 < σ ^ 2 := by positivity
  refine ⟨∑ k ∈ Finset.range (m + 1),
      localInteriorShiConst (Module.finrank ℝ E) k (σ⁻¹ ^ 2) (σ / 2) (σ ^ 2),
    Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * σ⁻¹ ^ 2 * σ ^ 2)) * (σ / 4),
    by positivity, ?_⟩
  intro X x s hwin hcurv y hy
  have hslab : Icc (s - σ ^ 2) s ⊆ X.domain.carrier := fun t ht =>
    X.domain.regular_subset (hwin ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hreg : Ioo (s - σ ^ 2) s ⊆ X.domain.regular := fun t ht =>
    hwin ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hRic : ∀ r ∈ Icc (s - σ ^ 2) s, ∀ z : X.data.M,
      riemannianEDistOf (X.data.S.base.metric (s - σ ^ 2)) x z < ENNReal.ofReal (σ / 4) →
        Real.sqrt (normSq0S (X.data.S.base.metric r) z 2 (X.data.S.ricciAt r z)) ≤
          (Module.finrank ℝ E : ℝ) ^ 2 * σ⁻¹ ^ 2 := by
    intro r hr z hz
    have h2 := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
      X.data.S.base.metric X.domain r z
    have h3 : Real.sqrt (normSq0S (X.data.S.base.metric r) z 2 (X.data.S.ricciAt r z)) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (X.data.S.base.metric r) z 4 (X.data.S.base.rm04 r z)) := h2
    have h4 := hcurv r hr z (hz.trans ((ENNReal.ofReal_lt_ofReal_iff hσ).2 (by linarith)))
    exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hsup : Real.timeDisplacementSup (s - σ ^ 2) s (s - σ ^ 2) = σ ^ 2 := by
    rw [Real.timeDisplacementSup_eq_max (by linarith), sub_self, abs_zero,
      show s - (s - σ ^ 2) = σ ^ 2 by ring, abs_of_pos hσ2]
    exact max_eq_right hσ2.le
  have hball := ball_subset_of_local_ricci_norm X.data.S X.data.isSolution
    (t := s) (t₀ := s - σ ^ 2) (by positivity) x hslab hreg hRic
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  rw [hsup] at hball
  have hy' : riemannianEDistOf (X.data.S.base.metric (s - σ ^ 2)) x y <
      ENNReal.ofReal (σ / 4) := hball hy
  refine ⟨hy'.trans ((ENNReal.ofReal_lt_ofReal_iff hσ).2 (by linarith)), fun k hk => ?_⟩
  have hCk : localInteriorShiConst (Module.finrank ℝ E) k (σ⁻¹ ^ 2) (σ / 2) (σ ^ 2) ≤
      ∑ j ∈ Finset.range (m + 1),
        localInteriorShiConst (Module.finrank ℝ E) j (σ⁻¹ ^ 2) (σ / 2) (σ ^ 2) :=
    Finset.single_le_sum (fun j _ => localInteriorShiConst_nonneg _ j hK.le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn | hn
  · rw [rowCurvDerivNorm_eq_zero_of_finrank_eq_zero hn X k]
    exact (localInteriorShiConst_nonneg _ k hK.le).trans hCk
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  refine le_trans ?_ hCk
  have hshi := localInteriorShi 𝓘(ℝ, E) X.data.M X.data.S X.data.isSolution
    (a := s - 2 * σ ^ 2) (b := s + σ ^ 2) (t₀ := s) (T := σ ^ 2) (K := σ⁻¹ ^ 2)
    (r := σ / 2) hK (by positivity) hσ2 (by linarith) (by linarith)
    (fun t ht => X.domain.regular_subset (hwin ht))
    (fun t ht => hwin (Ioo_subset_Icc_self ht)) x
    ((isClosed_le (Geometry.Riemannian.continuous_riemannianEDist _ _)
      continuous_const).isCompact)
    (fun s' hs' z hz => hcurv s' hs' z
      (hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hσ).2 (by linarith))))
    k s ⟨by linarith, le_rfl⟩ y
    (by rw [show σ / 2 / 2 = σ / 4 by ring]; exact hy'.le)
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq] at hshi
  exact hshi

end RicciFlow.Bamler.Structure
