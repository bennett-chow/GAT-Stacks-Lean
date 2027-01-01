/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowChartReadLimitProof

/-! # Child (H2) of (H): the moving-chart coefficients converge

Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`ψᵢ^* gᵢ → g∞`, `ψᵢ^* ∂_t → ∂_t` in `C^∞_loc`);
Bamler III, arXiv:2009.03243v2, Theorem 15.50 (iii).

`limitRowChartCoeffTendsto` proves (H2) `LimitRowChartCoeffTendstoStatement`
(`CentredPastWindowLimitHeatChildren.lean`): at `x = (x₁, s)` the chart region points
`(s, x₁, e_a, e_b)` lie in `ℛ*`, so `Dg.joint_metric` gives `Gᵢ(x) → G∞(x)` (order `0`) and
`∂_l Gᵢ(x) → ∂_l G∞(x)` (order `1`, with the affine chain rule on both sides and the
differentiability of `pullbackMetricCoefficients (c.metric s) ch⁻¹`), and `Dg.time_vector` gives
`τᵢ(x) → 0`; `G∞(x)` is invertible, so the inverses, Christoffel symbols and drifts converge.
`centredPastWindowLimitHeat_of_coordSup'` then gives (H) over the window sup bound alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Chain

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine chain rule for `x ↦ (x.2, x.1, u, u')`. -/
theorem lrcct_fderiv_swap {R : ℝ × V × V × V → ℝ} {x : V × ℝ} {u u' : V}
    (hR : DifferentiableAt ℝ R (x.2, x.1, u, u')) (v : V) :
    fderiv ℝ (fun x' : V × ℝ => R (x'.2, x'.1, u, u')) x (v, 0) =
      fderiv ℝ R (x.2, x.1, u, u') (0, v, 0) := by
  have hι : HasFDerivAt (fun x' : V × ℝ => (x'.2, x'.1, u, u'))
      ((ContinuousLinearMap.snd ℝ V ℝ).prod
        ((ContinuousLinearMap.fst ℝ V ℝ).prod (0 : V × ℝ →L[ℝ] V × V))) x :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_fst.prodMk (hasFDerivAt_const (u, u') x))
  have h2 : HasFDerivAt (fun x' : V × ℝ => R (x'.2, x'.1, u, u')) _ x :=
    hR.hasFDerivAt.comp x hι
  rw [h2.fderiv]
  simp

/-- The affine chain rule for `z ↦ (s, z, u, u')`. -/
theorem lrcct_fderiv_mid {R : ℝ × V × V × V → ℝ} {s : ℝ} {z u u' : V}
    (hR : DifferentiableAt ℝ R (s, z, u, u')) (v : V) :
    fderiv ℝ (fun z' : V => R (s, z', u, u')) z v = fderiv ℝ R (s, z, u, u') (0, v, 0) := by
  have hι : HasFDerivAt (fun z' : V => (s, z', u, u'))
      ((0 : V →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] V × V))) z :=
    (hasFDerivAt_const s z).prodMk ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (u, u') z))
  have h2 : HasFDerivAt (fun z' : V => R (s, z', u, u')) _ z := hR.hasFDerivAt.comp z hι
  rw [h2.fderiv]
  simp

end Chain

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(H2), proved.** See the module docstring. -/
theorem limitRowChartCoeffTendsto : LimitRowChartCoeffTendstoStatement.{u} E := by
  intro _ Y Z htol φ R C hlim w M hS hI hIn hcompat Dg c a b hsub hwin ch hch x hx
  classical
  have hsi : x.2 ∈ interior c.times := hsub (Ioo_subset_Icc_self hx.2)
  have hs : x.2 ∈ c.times := interior_subset hsi
  have hreg4 : ∀ v v' : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v, v') : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat) := fun v v' =>
    lrhcg_mem_region_star htol hlim hS c hsub hwin hx v v'
  have hreg3 : ∀ v : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v) : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat) := fun v =>
    ⟨(hreg4 v v).1, (hreg4 v v).2.1, (hreg4 v v).2.2⟩
  -- the limit metric read as the chart metric coordinate
  have hlimG : ∀ (z v v' : EuclideanSpace ℝ (Fin c.dim)),
      lrstChartMetricCoord c ch (x.2, z, v, v') =
        pullbackMetricCoefficients (c.metric x.2) ch.symm z v v' := fun z v v' => by
    simp only [lrstChartMetricCoord, pullbackMetricCoefficients_apply]
  -- the metric entries
  have hG0 : ∀ k l, Tendsto (fun i => ccpMetric Z φ Dg.map c ch i x k l) atTop
      (𝓝 ((regularChartMetricJet c ch x).1 k l)) := by
    intro k l
    have h := mapCInf_tendsto_at (Dg.joint_metric c ch hch)
      (hreg4 (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))
    rw [hlimG] at h
    exact h
  have hGm : Tendsto (fun i => ccpMetric Z φ Dg.map c ch i x) atTop
      (𝓝 (regularChartMetricJet c ch x).1) :=
    tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun l => hG0 k l
  have hdet : (regularChartMetricJet c ch x).1.det ≠ 0 := by
    have hmat : (regularChartMetricJet c ch x).1 = Matrix.of fun k l : Fin c.dim =>
        lrstChartMetricCoord c ch
          (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)) := by
      ext k l
      simp only [regularChartMetricJet, coordJet, Matrix.of_apply,
        pullbackMetricCoefficients_apply, lrstChartMetricCoord]
    rw [hmat]
    exact ccb_chartGram_det_ne_zero c hch hx.1
  have hinv : Tendsto (fun i => (ccpMetric Z φ Dg.map c ch i x)⁻¹) atTop
      (𝓝 (regularChartMetricJet c ch x).1⁻¹) := by
    have hc : ContinuousAt Inv.inv (regularChartMetricJet c ch x).1 := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    exact hc.tendsto.comp hGm
  have hA : ∀ k l, Tendsto (fun i => ccpA Z φ Dg.map c ch i k l x) atTop
      (𝓝 ((regularChartMetricJet c ch x).1⁻¹ k l)) := fun k l => tendsto_matrix_entry hinv k l
  -- the first derivatives of the metric entries
  have hstev : ∀ᶠ i in atTop, (Z (φ i)).shiftStart < w :=
    ((LimitRow.shiftStart_tendsto_atBot Z htol).comp hlim.1.tendsto_atTop).eventually_lt_atBot w
  have hpt : c.toSpaceTime (ch.symm x.1, ⟨x.2, hs⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat :=
    (hreg4 0 0).2.2 hs
  have hdom : ∀ᶠ i in atTop, c.toSpaceTime (ch.symm x.1, ⟨x.2, hs⟩) ∈ Dg.domain i :=
    (Dg.exhausts _ isCompact_singleton (singleton_subset_iff.2 hpt)).mono fun i hi =>
      hi (mem_singleton _)
  have hP : DifferentiableAt ℝ (pullbackMetricCoefficients (c.metric x.2) ch.symm) x.1 :=
    ((contDiffOn_pullback_metric_coefficients (c.metric x.2) ch.open_target
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch))).contDiffAt
        (ch.open_target.mem_nhds hx.1)).differentiableAt (by simp)
  have hG1 : ∀ l a' b', Tendsto (fun i => ccpMetricDeriv Z φ Dg.map c ch i x l a' b') atTop
      (𝓝 ((regularChartMetricJet c ch x).2.1 l a' b')) := by
    intro l a' b'
    have hPreg := hreg4 (EuclideanSpace.single a' (1 : ℝ)) (EuclideanSpace.single b' (1 : ℝ))
    have hev : ∀ᶠ i in atTop, ContDiffAt ℝ ∞
        (lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (Dg.map i) c ch)
        (x.2, x.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ)) := by
      filter_upwards [hdom, hstev] with i hi hst
      exact lrhcg_rowMetric_contDiffAt Dg c hch i hst ⟨hPreg.1, hPreg.2.1, fun _ => hi⟩
    have hRinf : ContDiffAt ℝ ∞ (lrstChartMetricCoord c ch)
        (x.2, x.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ)) :=
      lrgt_contDiffAt_chartMetricCoord c hch hsi hx.1
    have h1 := tendsto_iteratedFDeriv_of_mapCInf (Dg.joint_metric c ch hch) hPreg 1 hev hRinf
    have hd := ((continuous_eval_const
      (fun _ : Fin 1 => ((0 : ℝ), EuclideanSpace.single l (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim))))).tendsto _).comp h1
    simp only [Function.comp_def, iteratedFDeriv_one_apply] at hd
    -- the row side
    have hrow : ∀ᶠ i in atTop, ccpMetricDeriv Z φ Dg.map c ch i x l a' b' =
        fderiv ℝ (lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (Dg.map i) c ch)
          (x.2, x.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ))
          (0, EuclideanSpace.single l (1 : ℝ), 0) := by
      filter_upwards [hev] with i hi
      have hfun : (fun x' => ccpMetric Z φ Dg.map c ch i x' a' b') = fun x' =>
          lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (Dg.map i) c ch
            (x'.2, x'.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ)) :=
        funext fun x' => by simp only [ccpMetric, Matrix.of_apply]
      rw [ccpMetricDeriv, hfun]
      exact lrcct_fderiv_swap (hi.differentiableAt (by simp)) _
    -- the limit side
    have hlimd : (regularChartMetricJet c ch x).2.1 l a' b' =
        fderiv ℝ (lrstChartMetricCoord c ch)
          (x.2, x.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ))
          (0, EuclideanSpace.single l (1 : ℝ), 0) := by
      have e3 : fderiv ℝ (pullbackMetricCoefficients (c.metric x.2) ch.symm) x.1
          (EuclideanSpace.single l 1) (EuclideanSpace.single a' 1)
          (EuclideanSpace.single b' 1) =
          fderiv ℝ (fun z => pullbackMetricCoefficients (c.metric x.2) ch.symm z
            (EuclideanSpace.single a' 1) (EuclideanSpace.single b' 1)) x.1
            (EuclideanSpace.single l 1) := by
        have h := (hP.hasFDerivAt.clm_apply
          (hasFDerivAt_const (EuclideanSpace.single a' (1 : ℝ)) x.1)).clm_apply
            (hasFDerivAt_const (EuclideanSpace.single b' (1 : ℝ)) x.1)
        rw [h.fderiv]
        simp
      have e2 : (fun z => pullbackMetricCoefficients (c.metric x.2) ch.symm z
          (EuclideanSpace.single a' 1) (EuclideanSpace.single b' 1)) = fun z =>
          lrstChartMetricCoord c ch
            (x.2, z, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ)) :=
        funext fun z => (hlimG _ _ _).symm
      change fderiv ℝ (pullbackMetricCoefficients (c.metric x.2) ch.symm) x.1
        (EuclideanSpace.single l 1) (EuclideanSpace.single a' 1)
        (EuclideanSpace.single b' 1) = _
      rw [e3, e2]
      exact lrcct_fderiv_mid (hRinf.differentiableAt (by simp)) _
    rw [hlimd]
    exact hd.congr' (hrow.mono fun i hi => hi.symm)
  -- the time vector
  have hτ : ∀ m, Tendsto (fun i => ccpTime Z φ Dg.map c ch i x m) atTop (𝓝 0) := fun m =>
    mapCInf_tendsto_at (Dg.time_vector c ch hch) (hreg3 (EuclideanSpace.single m 1))
  -- the Christoffel symbols and the drift
  have hΓ : ∀ k a' b', Tendsto (fun i => ccpChristoffel Z φ Dg.map c ch i x k a' b') atTop
      (𝓝 (jetChristoffel (regularChartMetricJet c ch x) k a' b')) := by
    intro k a' b'
    unfold ccpChristoffel jetChristoffel
    exact tendsto_finsetSum Finset.univ fun m _ => (hA k m).mul
      ((((hG1 a' b' m).add (hG1 b' a' m)).sub (hG1 m a' b')).div_const 2)
  refine ⟨hA, fun k => ?_⟩
  have h := ((tendsto_finsetSum Finset.univ fun a' _ => tendsto_finsetSum Finset.univ
      fun b' _ => (hA a' b').mul (hΓ k a' b')).neg).add
    (tendsto_finsetSum Finset.univ fun m _ => (hA k m).mul (hτ m))
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

/-- **(H) over the window coordinate sup bound alone.** -/
theorem centredPastWindowLimitHeat_of_coordSup'
    (hsup : CentredWindowChartCoordSupStatement.{u} E) :
    CentredPastWindowLimitHeatStatement.{u} E :=
  centredPastWindowLimitHeat_of_coordSup hsup limitRowChartCoeffTendsto

end RicciFlow.Bamler.Structure
