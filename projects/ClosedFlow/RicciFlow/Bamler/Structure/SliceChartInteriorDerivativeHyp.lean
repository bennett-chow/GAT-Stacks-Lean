/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartInteriorDerivativeChildren
import RicciFlow.Bamler.Structure.SliceChartOscillationDerivative
import RicciFlow.Bamler.Structure.SliceChartCoordinateBound
import RicciFlow.Bamler.Structure.SplittingLinearActionHeat

/-! # The transformed coordinates satisfy the hypotheses of the interior estimate

At a pole `(q, t)` of an actual closed row with `s` at most the curvature radius, and
`|ŷ| ≤ C₀ s` on `d_t(q, ·) < 3s/10`, `|t' - t| ≤ h₀ s²` (the slice-chart coordinate
bound), every point `z` with `d_t(q, z) < s/4` is the center of a backward cylinder
`P(z; r, -r²)`, `r = c s`, on which the hypotheses `Bamler.StdParabolic.HypB` of the
interior standard parabolic estimate hold:

* `|Rm| ≤ r⁻²` from the curvature radius at `(q, t)`, since `B_t(z, r) ⊆ B_t(q, s/2)`;
* `ŷ = B (y - y(q, t))` solves the heat equation on `[t - r², t + r²]`, inside the
  original splitting band of `y` (`t + s² ≤ splittingEnd 0 δ 1`);
* `|ŷ| ≤ C₀ s` on the cylinder, from the coordinate bound, as `c² ≤ h₀`, `c ≤ 1/20`.

The volume constant is `0`. The times `(t - r², t]` are regular times of the flow and
of the heat solution.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open Bamler.StdParabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The interior-estimate hypotheses for one transformed coordinate on the cylinder
`P(z; c s, -(c s)²)` about any point of the time-`t` ball of radius `s / 4`. -/
theorem sliceChart_hypB {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} {y : Fin 2 → ℝ → X.data.M → ℝ}
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {q : X.data.M} {t η s : ℝ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (ht : t ≤ 0) (hη : η ∈ Ioc (0 : ℝ) 1) (hs : 0 < s)
    (hkst : X.kernelStart ≤ splittingStart t η s)
    (hst0 : splittingStart 0 δ 1 ≤ splittingStart t η s)
    (hend : t + s ^ 2 ≤ splittingEnd 0 δ 1)
    (hrad : ENNReal.ofReal s ≤ curvatureRadius X.data.S q t)
    {C₀ h₀ c : ℝ}
    (hcoord : ∀ i (t' : ℝ) (x : X.data.M), t' ∈ Icc (t - h₀ * s ^ 2) (t + h₀ * s ^ 2) →
      riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (3 / 10 * s) →
      |splittingLinearAction B (poleShiftedCoordinates y t q) i t' x| ≤ C₀ * s)
    (hc : 0 < c) (hc20 : c ≤ 1 / 20) (hch : c ^ 2 ≤ h₀) (i : Fin 2) {z : X.data.M}
    (hz : riemannianEDistOf (X.data.S.base.metric t) q z < ENNReal.ofReal (s / 4)) :
    ∃ Du : RealTimeInterval,
      HypB X.data.S Du (splittingLinearAction B (poleShiftedCoordinates y t q) i) z t (c * s)
        ((c * s) ^ 2) (C₀ * s) 0 ∧
      Ioc (t - (c * s) ^ 2) t ⊆ X.domain.regular ∧ Ioc (t - (c * s) ^ 2) t ⊆ Du.regular := by
  set g := X.data.S.base.metric with hg
  set r := c * s with hr
  have hr0 : 0 < r := mul_pos hc hs
  have hs2 : 0 < s ^ 2 := by positivity
  have hcs : c * s ≤ s / 20 := by nlinarith only [mul_le_mul_of_nonneg_right hc20 hs.le]
  have hc2 : c ^ 2 ≤ 1 / 400 := by nlinarith only [hc, hc20]
  have hrs : r ^ 2 ≤ s ^ 2 / 400 := by
    rw [hr, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hc2 hs2.le]
  have hηinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη.1).mpr hη.2
  have hηs : s ^ 2 ≤ η⁻¹ * s ^ 2 := le_mul_of_one_le_left hs2.le hηinv
  have hkst' : X.kernelStart ≤ t - η⁻¹ * s ^ 2 := hkst
  have hst0' : splittingStart 0 δ 1 ≤ t - η⁻¹ * s ^ 2 := hst0
  have hlow : X.kernelStart ≤ t - r ^ 2 := by linarith only [hkst', hηs, hrs, hs2]
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hr2 : 0 < r ^ 2 := by positivity
  -- the cylinder lies in the ball where the coordinate bound and the curvature bound hold
  have hdist : ∀ w, riemannianEDistOf (g t) z w < ENNReal.ofReal r →
      riemannianEDistOf (g t) q w < ENNReal.ofReal (3 / 10 * s) := by
    intro w hw
    calc riemannianEDistOf (g t) q w
        ≤ riemannianEDistOf (g t) q z + riemannianEDistOf (g t) z w :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (s / 4) + ENNReal.ofReal r := ENNReal.add_lt_add hz hw
      _ = ENNReal.ofReal (s / 4 + r) := (ENNReal.ofReal_add (by positivity) hr0.le).symm
      _ ≤ ENNReal.ofReal (3 / 10 * s) := ENNReal.ofReal_le_ofReal (by linarith only [hcs])
  have hwin : uIcc t (t + -r ^ 2) = Icc (t - r ^ 2) t := by
    rw [uIcc_of_ge (by linarith only [hr2])]
    ring_nf
  -- the transformed coordinate solves the heat equation on the original band
  set a := splittingStart 0 δ 1 with ha
  set b := splittingEnd 0 δ 1 with hb
  have hshift_smooth : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (poleShiftedCoordinates y t q j)) (Icc a b ×ˢ univ) := by
    intro j
    change ContMDiffOn _ _ ∞ (fun p : ℝ × X.data.M => Function.uncurry (y j) p - y j t q) _
    exact (hy.smooth j).sub contMDiffOn_const
  have hshift_heat : ∀ j σ, σ ∈ Icc a b → ∀ x,
      HasDerivWithinAt (fun σ' => poleShiftedCoordinates y t q j σ' x)
        (sliceLaplacian g σ (poleShiftedCoordinates y t q j σ) x) (Icc a b) σ := by
    intro j σ hσ x
    have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j σ) :=
      splitting_component_contMDiff (hy.smooth j) hσ
    have hl : sliceLaplacian g σ (poleShiftedCoordinates y t q j σ) x =
        sliceLaplacian g σ (y j σ) x :=
      DifferentialGeometry.Geometry.Operator.laplacian_sub_const (LeviCivita (g σ)) (g σ)
        (y j t q) (fun w => hsm.mdifferentiableAt (by simp)) x
    rw [hl]
    exact (hy.heat j σ hσ x).sub_const (y j t q)
  obtain ⟨hus, huh⟩ := splittingLinearAction_smooth_heatWithin g (Icc a b) 2
    (poleShiftedCoordinates y t q) B hshift_smooth hshift_heat
  have hab1 : a ≤ t - r ^ 2 := by linarith only [hst0', hηs, hrs, hs2]
  have hab2 : t + r ^ 2 < b := by linarith only [hend, hrs, hs2]
  have hsubIcc : Icc (t - r ^ 2) (t + r ^ 2) ⊆ Icc a b := Icc_subset_Icc hab1 hab2.le
  have hDu : t - r ^ 2 ≤ t + r ^ 2 := by linarith only [hr2]
  refine ⟨RealTimeInterval.closed (t - r ^ 2) (t + r ^ 2) hDu, ?_, ?_, ?_⟩
  · exact
      { r_pos := hr0
        tau_pos := hr2
        tau_le := le_rfl
        isCompact_closure := isClosed_closure.isCompact
        volume_ge := by simp
        carrier := fun σ hσ => hcarrier ⟨hlow.trans hσ.1, hσ.2.trans ht⟩
        regular := fun σ hσ => hJ ⟨hlow.trans hσ.1.le, hσ.2.le.trans ht⟩
        curvature := by
          rintro ⟨σ, w⟩ ⟨hσ, hw⟩
          rw [hwin] at hσ
          have hrad' : IsCurvatureRadius X.data.S q t (s / 2) :=
            isCurvatureRadius_of_lt X.data.S (by linarith only [hs])
              (((ENNReal.ofReal_lt_ofReal_iff hs).mpr (by linarith only [hs])).trans_le hrad)
          have hqw : riemannianEDistOf (g t) q w < ENNReal.ofReal (s / 2) :=
            (hdist w hw).trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hs]))
          have hσt : |σ - t| ≤ (s / 2) ^ 2 := by
            rw [abs_le]
            constructor <;> nlinarith only [hσ.1, hσ.2, hrs, hs2]
          have hbd := hrad'.2 σ (hcarrier ⟨hlow.trans hσ.1, hσ.2.trans ht⟩) hσt w hqw
          change Real.sqrt (normSq0S (g σ) w 4 (X.data.S.base.rm04 σ w)) ≤ (r ^ 2)⁻¹
          refine hbd.trans ?_
          rw [inv_pow]
          exact inv_anti₀ hr2 (by nlinarith only [hrs, hs2])
        heat := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact (hus i).mono (prod_mono (Ioo_subset_Icc_self.trans hsubIcc) subset_rfl)
          · exact (hus i).continuousOn.mono (prod_mono hsubIcc subset_rfl)
          · intro σ hσ
            exact splitting_component_contMDiff (hus i) (hsubIcc hσ)
          · intro σ hσ x
            have hσ' : σ ∈ Ioo a b := ⟨hab1.trans_lt hσ.1, hσ.2.trans hab2⟩
            have hd := (huh i σ (Ioo_subset_Icc_self hσ') x).hasDerivAt
              (Icc_mem_nhds hσ'.1 hσ'.2)
            simp only [zero_mul, add_zero]
            exact hd
        heat_carrier := fun σ hσ => ⟨hσ.1, hσ.2.trans (by linarith only [hr2])⟩
        heat_regular := fun σ hσ => ⟨hσ.1, hσ.2.trans (by linarith only [hr2])⟩
        bound := by
          rintro ⟨σ, w⟩ ⟨hσ, hw⟩
          rw [hwin] at hσ
          have hcs2 : r ^ 2 ≤ h₀ * s ^ 2 := by
            rw [hr, mul_pow]
            exact mul_le_mul_of_nonneg_right hch hs2.le
          exact hcoord i σ w ⟨by linarith only [hσ.1, hcs2],
            by nlinarith only [hσ.2, hcs2, hr2]⟩ (hdist w hw) }
  · exact fun σ hσ => hJ ⟨hlow.trans hσ.1.le, hσ.2.trans ht⟩
  · exact fun σ hσ => ⟨hσ.1, hσ.2.trans_lt (by linarith only [hr2])⟩

end RicciFlow.Bamler.Structure
