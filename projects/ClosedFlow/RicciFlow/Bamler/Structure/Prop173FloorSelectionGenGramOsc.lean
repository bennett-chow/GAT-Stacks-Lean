/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramOscInterior
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramOscTime
import RicciFlow.Bamler.Structure.SliceChartGramPointOscillation
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramPoint

/-! # The Gram oscillation on `B_t(x, .9h)`, general dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_almost_eucl_slice_loc` (b),
lines 6493–6506. Proof of the frozen child `SplitFiberGramPointOscillationGen E n`
(`Prop173FloorSelectionGenGramPoint`), the general-dimension port of
`sliceChartGramPointOscillation_of_window` on the larger ball.

Write `G_ij(w, σ)` for the time-`σ` gradient pairing of `ŷ = B(y - y(x, t))`. Take
`h₁ = 1/6400` and `η₁ = min (1/(4(n+1)Λ_n)) 1`. On `B_t(x, 37h/40) × [t - h²/6400, t]` the
window bounds `|∇ŷ| ≤ C`, `|∇²ŷ| ≤ C/h`, `|∇³ŷ| ≤ C/h²` hold (`gramOscInteriorWindowGen`).

* Space: `B_t(z, h/40) ⊆ B_t(x, 37h/40)` for `z ∈ B_t(x, .9h)`, so
  `|G_ij(z', t) - G_ij(z, t)| ≤ 2 C (C/h) ρh = 2C²ρ` (`abs_gradient_inner_sub_le_of_ball`).
* Time: at `z'`, `|Ric| ≤ 2n²/h²` (`gramOsc_ricci_le_gen`), so `gramOscTimeDerivGen` gives
  `|G_ij(z', t) - G_ij(z', t')| ≤ K_n (2n² + 1) C² (t - t')/h²`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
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
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **`SplitFiberGramPointOscillationGen`, proved in every dimension.** -/
theorem splitFiberGramPointOscillationGen_holds (n : ℕ) :
    SplitFiberGramPointOscillationGen.{u} E n := by
  intro hE hn2 Y
  have hn : 0 < Module.finrank ℝ E := by omega
  obtain ⟨C, hC, hw⟩ := gramOscInteriorWindowGen.{u} hn Y
  set N : ℝ := (Module.finrank ℝ E : ℝ) with hNdef
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = gramOscTimeConstGen (Module.finrank ℝ E) := ⟨_, rfl⟩
  have hK : 0 < K := hKdef ▸ gramOscTimeConstGen_pos _
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨2 * C ^ 2 + K * (2 * N ^ 2 + 1) * C ^ 2, 1 / 6400,
    min (gramOscCoordEtaGen (Module.finrank ℝ E)) 1, by positivity, by norm_num,
    lt_min (gramOscCoordEtaGen_pos _) one_pos, ?_⟩
  intro η hη X δ y hX hδ hks hreg hy t ht x h hh hk1 hk2 hk3 hrm hY B hB z hz ρ hρ z' hzz'
    t' ht' i j
  set g := X.data.S.base.metric with hgdef
  set yh := splittingLinearAction B (poleShiftedCoordinates y t x) with hyh
  have hh0 : 0 < h := hh.1
  have hh2 : 0 < h ^ 2 := by positivity
  have hη1 : η ≤ 1 := hη.2.trans (min_le_right _ _)
  -- the curvature radius at `39h/40`
  have hcr : ENNReal.ofReal h ≤ curvatureRadius X.data.S x t :=
    ENNReal.ofReal_le_of_le_toReal hrm
  have hrad : IsCurvatureRadius X.data.S x t (39 * h / 40) :=
    isCurvatureRadius_of_lt X.data.S (by positivity)
      (((ENNReal.ofReal_lt_ofReal_iff hh0).mpr (by linarith only [hh0])).trans_le hcr)
  have hwin := hw X hX hreg hy B ht hη hh hk1 hk2 hk3 hrad hY hB
  -- the distances
  have hρh : ρ * h ≤ h / 40 := by nlinarith only [hρ.2, hh0]
  have hball : ∀ w, riemannianEDistOf (g t) z w < ENNReal.ofReal (h / 40) →
      riemannianEDistOf (g t) x w < ENNReal.ofReal (37 * h / 40) := by
    intro w hw'
    calc riemannianEDistOf (g t) x w
        ≤ riemannianEDistOf (g t) x z + riemannianEDistOf (g t) z w :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (9 * h / 10) + ENNReal.ofReal (h / 40) := ENNReal.add_lt_add hz hw'
      _ = ENNReal.ofReal (9 * h / 10 + h / 40) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal (37 * h / 40) := by ring_nf
  have hzz'' : riemannianEDistOf (g t) z z' < ENNReal.ofReal (h / 40) :=
    hzz'.trans_le (ENNReal.ofReal_le_ofReal hρh)
  have hxz' := hball z' hzz''
  -- the band
  obtain ⟨hus, huh⟩ := gramOsc_transformed_smooth_heat_gen X hy x t B
  have hss : splittingStart t η h = t - η⁻¹ * h ^ 2 := rfl
  have hηinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη.1).mpr hη1
  have hhη : 1 / 6400 * h ^ 2 ≤ η⁻¹ * h ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hηinv]) hh2.le
  have hband : Icc (t - 1 / 6400 * h ^ 2) t ⊆
      Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro σ hσ
    exact ⟨by linarith only [hk2, hss, hhη, hσ.1], by linarith only [hk3, hh2, hσ.2]⟩
  have htt : t ∈ Icc (t - 1 / 6400 * h ^ 2) t := ⟨by linarith only [hh2], le_rfl⟩
  have hsm : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (yh k t) :=
    fun k => splitting_component_contMDiff (hus k) (hband htt)
  have hwin' : ∀ (k : Fin (n - 2)) (σ : ℝ) (w : X.data.M), σ ∈ Icc (t - 1 / 6400 * h ^ 2) t →
      riemannianEDistOf (g t) x w < ENNReal.ofReal (37 * h / 40) →
      (g σ).inner w (gradientFun (g σ) (yh k σ) w) (gradientFun (g σ) (yh k σ) w) ≤ C ^ 2 ∧
      normSq0S (g σ) w 2 (hessTensorAt (g σ) (yh k σ) w) ≤ (C / h) ^ 2 ∧
      funDerivNorm (g σ) 3 (yh k σ) w ≤ C / h ^ 2 := fun k σ w hσ hw' =>
    hwin k σ w ⟨by linarith only [hσ.1], hσ.2⟩ hw'
  -- space
  have hspace := abs_gradient_inner_sub_le_of_ball (g t) (hsm i) (hsm j) hC.le
    (div_pos hC hh0).le (R := h / 40)
    (fun w hw' => ⟨(hwin' i t w htt (hball w hw')).1, (hwin' j t w htt (hball w hw')).1,
      (hwin' i t w htt (hball w hw')).2.1, (hwin' j t w htt (hball w hw')).2.1⟩) hzz''
  have hd : (riemannianEDistOf (g t) z z').toReal ≤ ρ * h :=
    (ENNReal.toReal_lt_of_lt_ofReal hzz').le
  have hspace' : |(g t).inner z' (gradientFun (g t) (yh i t) z')
        (gradientFun (g t) (yh j t) z') -
      (g t).inner z (gradientFun (g t) (yh i t) z) (gradientFun (g t) (yh j t) z)| ≤
      2 * C ^ 2 * ρ := by
    refine hspace.trans ?_
    calc 2 * C * (C / h) * (riemannianEDistOf (g t) z z').toReal
        ≤ 2 * C * (C / h) * (ρ * h) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 2 * C ^ 2 * ρ := by field_simp
  -- time
  have ht'w : Icc t' t ⊆ Icc (t - 1 / 6400 * h ^ 2) t := by
    intro σ hσ
    exact ⟨by linarith only [ht'.1, hσ.1], hσ.2⟩
  have hreg' : Icc t' t ⊆ X.domain.regular := by
    intro σ hσ
    refine hreg ⟨?_, by linarith only [hσ.2, ht.2]⟩
    linarith only [hk1, hss, hhη, (ht'w hσ).1]
  have hsub : Icc t' t ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := ht'w.trans hband
  have hxz'39 : riemannianEDistOf (g t) x z' < ENNReal.ofReal (39 * h / 40) :=
    hxz'.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hh0]))
  have htime := gramOscTimeDerivGen X ht'.2 hreg' yh
    (fun k => (hus k).mono (prod_mono hsub subset_rfl))
    (fun k σ hσ w => (huh k σ (hsub hσ) w).mono hsub) z' (2 * N ^ 2 / h ^ 2) C (C / h ^ 2)
    hC.le
    (fun σ hσ => ⟨gramOsc_ricci_le_gen X hh0 hrad (X.domain.regular_subset (hreg' hσ))
        (by
          rw [abs_le]
          constructor <;> nlinarith only [hσ.1, hσ.2, ht'.1, hh2])
        hxz'39,
      fun k => ⟨(hwin' k σ z' (ht'w hσ) hxz').1, (hwin' k σ z' (ht'w hσ) hxz').2.2⟩⟩) i j
  have hK' : K * (2 * N ^ 2 / h ^ 2 * C ^ 2 + C * (C / h ^ 2)) * (t - t') =
      K * (2 * N ^ 2 + 1) * C ^ 2 * ((t - t') / h ^ 2) := by
    field_simp
  rw [← hKdef, hK'] at htime
  have hu : 0 ≤ (t - t') / h ^ 2 := div_nonneg (by linarith only [ht'.2]) hh2.le
  have hρ0 : 0 ≤ ρ := hρ.1.le
  have hKC : 0 ≤ K * (2 * N ^ 2 + 1) * C ^ 2 := by positivity
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  calc _ ≤ |(g t').inner z' (gradientFun (g t') (yh i t') z')
            (gradientFun (g t') (yh j t') z') -
          (g t).inner z' (gradientFun (g t) (yh i t) z') (gradientFun (g t) (yh j t) z')| +
        |(g t).inner z' (gradientFun (g t) (yh i t) z') (gradientFun (g t) (yh j t) z') -
          (g t).inner z (gradientFun (g t) (yh i t) z) (gradientFun (g t) (yh j t) z)| :=
        abs_sub_le _ _ _
    _ ≤ K * (2 * N ^ 2 + 1) * C ^ 2 * ((t - t') / h ^ 2) + 2 * C ^ 2 * ρ := by
        rw [abs_sub_comm]
        exact add_le_add htime hspace'
    _ ≤ (2 * C ^ 2 + K * (2 * N ^ 2 + 1) * C ^ 2) * (ρ + (t - t') / h ^ 2) := by
        nlinarith only [mul_nonneg hKC hρ0, mul_nonneg hC2 hu]

end RicciFlow.Bamler.Structure
