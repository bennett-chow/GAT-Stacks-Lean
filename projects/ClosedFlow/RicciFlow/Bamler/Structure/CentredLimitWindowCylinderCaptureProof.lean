/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowCylinderCaptureChildren
import RicciFlow.Bamler.Structure.CentredLimitBallCaptureChildren

/-! # (κ1b-2-i-b-1-2) cylinder capture over the cylinder-floor capture

Bamler II, arXiv:2008.09298v2, Theorems 9.24 and 9.31(c). The frozen child
`CentredLimitWindowCylinderCaptureStatement` (`CentredLimitWindowLinkCylinderSubconvergeChildren`)
is closed over `CentredLimitWindowCylinderFloorCaptureStatement`
(`CentredLimitWindowCylinderCaptureChildren.lean`) by the floor adapter, proved here:

* `cylinderBackwardCurvatureScale` (generic Ricci flow geometry): there is `c₀ > 0` with
  `r_Rm(w, t') ≥ c₀ r` whenever `r_Rm(x, t) ≥ r`, `d_t(x, w) < r/2`, `t' ∈ [t - (r/2)², t]` and
  the times `[t - (r/2)², t]` are regular. With `r' = 3r/4`, `|Rm| ≤ r'⁻²` on `B_t(x, r')` over
  `|s - t| ≤ r'²`, so `|Ric| ≤ n² r'⁻²` there and the metrics at `t` and `t'` are
  `Q = e^{8n²/9}`-comparable on `B_t(w, r/4) ⊆ B_t(x, r')`
  (`metric_inner_le_exp_of_local_ricci_norm`); hence `B_{t'}(w, c₀ r) ⊆ B_t(w, r/4)` for
  `c₀ = 1/(4√Q)` (`riemannianEDistOf_ball_subset_of_local_quad_centered`), and the parabolic
  ball of radius `c₀ r` at `(w, t')` lies in that of radius `r'` at `(x, t)`.

The floor fed to the child comes only from the parent's own floor binder at the row points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A curvature-radius floor on the backward half-cylinder** (generic Ricci flow geometry; see
the module docstring). -/
theorem cylinderBackwardCurvatureScale : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) (x w : X.data.M) (t t' r : ℝ), 0 < r →
      Icc (t - (r / 2) ^ 2) t ⊆ X.domain.regular →
      ENNReal.ofReal r ≤ curvatureRadius X.data.S x t →
      riemannianEDistOf (X.data.S.base.metric t) x w < ENNReal.ofReal (r / 2) →
      t' ∈ Icc (t - (r / 2) ^ 2) t →
      ENNReal.ofReal (c₀ * r) ≤ curvatureRadius X.data.S w t' := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set Q : ℝ := Real.exp (8 * n ^ 2 / 9) with hQ
  have hQ0 : 0 < Q := Real.exp_pos _
  have hQ1 : 1 ≤ Q := Real.one_le_exp (by positivity)
  have hsQ : 1 ≤ Real.sqrt Q := Real.one_le_sqrt.mpr hQ1
  set c₀ : ℝ := 1 / (4 * Real.sqrt Q) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  have hc₀4 : c₀ ≤ 1 / 4 := by
    rw [hc₀]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨c₀, hc₀pos, ?_⟩
  intro X x w t t' r hr hreg hfl hxw ht'
  set S := X.data.S with hSdef
  have hS : IsSolutionOn S := X.data.isSolution
  set r' : ℝ := 3 * r / 4 with hr'
  have hr'pos : 0 < r' := by positivity
  have hadm : IsCurvatureRadius S x t r' :=
    isCurvatureRadius_of_lt S hr'pos
      (((ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)).trans_le hfl)
  set a : ℝ := t - (r / 2) ^ 2 with ha
  have hslab : Icc a t ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hreg' : Ioo a t ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  set Ω : Set X.data.M := {q | riemannianEDistOf (S.base.metric t) x q < ENNReal.ofReal r'}
    with hΩ
  set K : ℝ := n ^ 2 * r'⁻¹ ^ 2 with hK
  have hRic : ∀ s ∈ Icc a t, ∀ q ∈ Ω,
      Real.sqrt (normSq0S (S.base.metric s) q 2 (S.ricciAt s q)) ≤ K := by
    intro s hs q hq
    have h3 : Real.sqrt (normSq0S (S.base.metric s) q 2 (S.ricciAt s q)) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (S.base.metric s) q 4 (S.base.rm04 s q)) :=
      RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm S.base.metric
        X.domain s q
    have habs : |s - t| ≤ r' ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [hs.1, hs.2]
    have h1 := hadm.2 s (hslab hs) habs q hq
    calc _ ≤ _ := h3
      _ ≤ n ^ 2 * r'⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have htI : t ∈ Icc a t := ⟨by nlinarith, le_rfl⟩
  have hKt : 2 * K * |t - t'| ≤ 8 * n ^ 2 / 9 := by
    have habs : |t - t'| ≤ (r / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [ht'.1, ht'.2]
    have hKr : K * (r / 2) ^ 2 = 4 * n ^ 2 / 9 := by
      rw [hK, hr']
      field_simp
      ring
    have hK0 : 0 ≤ K := by positivity
    nlinarith [mul_le_mul_of_nonneg_left habs hK0]
  -- `g(t) ≤ Q g(t')` on `B_t(w, r/4) ⊆ Ω`
  have hlocal : ∀ q, riemannianEDistOf (S.base.metric t) w q < ENNReal.ofReal (r / 4) →
      ∀ v : TangentSpace 𝓘(ℝ, E) q,
        (S.base.metric t).inner q v v ≤ Q * (S.base.metric t').inner q v v := by
    intro q hq v
    have hqΩ : q ∈ Ω := by
      change riemannianEDistOf (S.base.metric t) x q < ENNReal.ofReal r'
      calc riemannianEDistOf (S.base.metric t) x q
          ≤ riemannianEDistOf (S.base.metric t) x w +
            riemannianEDistOf (S.base.metric t) w q := riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 4) := ENNReal.add_lt_add hxw hq
        _ = ENNReal.ofReal r' := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), hr']
            ring_nf
    have hc := metric_inner_le_exp_of_local_ricci_norm S hS hslab hreg' hRic htI ht' hqΩ v
    have hnn : 0 ≤ (S.base.metric t').inner q v v := metric_inner_self_nonneg _ _ _
    have hexp : Real.exp (2 * K * |t - t'|) ≤ Q := Real.exp_le_exp.mpr hKt
    exact hc.trans (mul_le_mul_of_nonneg_right hexp hnn)
  have hball := riemannianEDistOf_ball_subset_of_local_quad_centered (S.base.metric t)
    (S.base.metric t') w hQ0 hlocal
  have hcr : c₀ * r = r / 4 / Real.sqrt Q := by
    rw [hc₀]
    field_simp
  refine IsParabolicBoundRadius.le_radius ⟨by positivity, fun s hs hst y hy => ?_⟩
  have hy' : riemannianEDistOf (S.base.metric t) w y < ENNReal.ofReal (r / 4) :=
    hball (show riemannianEDistOf (S.base.metric t') w y <
      ENNReal.ofReal (r / 4 / Real.sqrt Q) from hcr ▸ hy)
  have hyx : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r' := by
    calc riemannianEDistOf (S.base.metric t) x y
        ≤ riemannianEDistOf (S.base.metric t) x w +
          riemannianEDistOf (S.base.metric t) w y := riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 4) := ENNReal.add_lt_add hxw hy'
      _ = ENNReal.ofReal r' := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hr']
          ring_nf
  have hcr2 : (c₀ * r) ^ 2 ≤ r ^ 2 / 16 := by
    have h0 : c₀ * r ≤ r / 4 := by nlinarith
    have h1 : 0 ≤ c₀ * r := by positivity
    nlinarith
  have habs : |s - t| ≤ r' ^ 2 := by
    rw [abs_le] at hst ⊢
    constructor <;> nlinarith [ht'.1, ht'.2, hst.1, hst.2]
  have h1 := hadm.2 s hs habs y hyx
  have hle : c₀ * r ≤ r' := by nlinarith
  refine h1.trans ?_
  have hinv : r'⁻¹ ≤ (c₀ * r)⁻¹ := inv_anti₀ (by positivity) hle
  exact pow_le_pow_left₀ (by positivity) hinv 2

attribute [local instance] neZero_finrank_euclidean_four

/-- **(κ1b-2-i-b-1-2) over the cylinder-floor capture.** The floor at the row points spreads to
the cylinder by `cylinderBackwardCurvatureScale`; the rows are regular on
`[splittingStart, z + 100] ∋ T + sₖ - (r/2)², T + sₖ`. -/
theorem centredLimitWindowCylinderCapture_of_floorCapture
    (hF : CentredLimitWindowCylinderFloorCaptureStatement.{u} E) :
    CentredLimitWindowCylinderCaptureStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xr sq xinf hxinf hsq hconv r
    hr0 hr1 hfl s'q wq hs'q hwq
  obtain ⟨c₀, hc₀, hcyl⟩ := cylinderBackwardCurvatureScale.{u} (E := E)
  refine hF hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xr sq xinf hxinf hsq hconv r
    hr0 hr1 (c₀ * r) (by positivity) ?_ s'q wq hs'q hwq
  filter_upwards [hfl] with k hk w' hw' s' hs'
  have hT : (h.limitRow Y hent (φ (σ k))).T = (z (φ (σ k))).time + 1 / 2 := rfl
  have hr2 : (r / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have hregk : Icc ((h.limitRow Y hent (φ (σ k))).T + sq k - (r / 2) ^ 2)
      ((h.limitRow Y hent (φ (σ k))).T + sq k) ⊆ (X (φ (σ k))).domain.regular := by
    refine (Icc_subset_Icc ?_ ?_).trans (h.regular (φ (σ k)))
    · rw [hT]
      linarith [h.start_add (φ (σ k)), (hsq k).1]
    · rw [hT]
      linarith [(hsq k).2]
  exact hcyl (X (φ (σ k))) (xr k) w' _ s' r hr0 hregk hk hw' hs'

end RicciFlow.Bamler.Structure
