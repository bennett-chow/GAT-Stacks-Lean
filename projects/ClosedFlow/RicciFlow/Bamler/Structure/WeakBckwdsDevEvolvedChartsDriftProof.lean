/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevEvolvedChartsSplit
import RicciFlow.Bamler.Structure.RicciFlowPointwiseMetricDriftProof

/-! # Child (B1) of the evolved charts, proved: metric drift across the forward slab

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7291. `weakBckwdsDevSlabDrift` proves `WeakBckwdsDevSlabDriftStatement`
(`WeakBckwdsDevEvolvedChartsSplit.lean`) with no children: for `λ > 0` take
`κ = min λ 1 / (8 (n + 1))`; `SlabSmall` at `κ` and the eventual regularity of `[tᵢ, Tᵢ]`
feed `ricciFlow_pointwise_log_drift`, whose bound `2 n κ (Tᵢ - tᵢ) ≤ 4 n κ ≤ min λ 1 / 2`
exponentiates to `(1 ± λ)`.

`weakBckwdsDevEvolvedCharts_of_open` closes the parent (3B) over (B2), (B3) and (B5).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Two-sided drift at one point.** If `|Rm| ≤ κ` at `q` on a regular slab `[a, b]` of length
`≤ 2` and `4 n κ ≤ min λ 1 / 2`, then `(1 - λ) g(a) ≤ g(b) ≤ (1 + λ) g(a)` at `q`. -/
theorem weakBckwdsDevSlabDrift_point (X : ClosedUnitRicciSource.{u} E) {a b κ lam : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 2) (hreg : Icc a b ⊆ X.domain.regular) (q : X.data.M)
    (hRm : ∀ s ∈ Icc a b, weakBckwdsDevRmNorm X s q ≤ κ) (hκ0 : 0 ≤ κ)
    (hNκ : 4 * ((Module.finrank ℝ E : ℝ) * κ) ≤ min lam 1 / 2)
    (v : TangentSpace 𝓘(ℝ, E) q) :
    (1 - lam) * (X.data.S.base.metric a).inner q v v ≤ (X.data.S.base.metric b).inner q v v ∧
      (X.data.S.base.metric b).inner q v v ≤ (1 + lam) * (X.data.S.base.metric a).inner q v v := by
  have hN0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have hml : min lam 1 ≤ lam := min_le_left _ _
  have hm1 : min lam 1 ≤ 1 := min_le_right _ _
  have hNκ0 : 0 ≤ (Module.finrank ℝ E : ℝ) * κ := mul_nonneg hN0 hκ0
  by_cases hv : v = 0
  · have h0 : ∀ s, (X.data.S.base.metric s).inner q v v = 0 := by
      intro s
      rw [hv, ((X.data.S.base.metric s).inner q).map_zero]
      rfl
    rw [h0 a, h0 b, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hlog := ricciFlow_pointwise_log_drift X hab hreg q hRm v hv
  have hlog' : |Real.log ((X.data.S.base.metric b).inner q v v) -
      Real.log ((X.data.S.base.metric a).inner q v v)| ≤
      4 * ((Module.finrank ℝ E : ℝ) * κ) :=
    hlog.trans (by nlinarith [mul_nonneg hNκ0 (sub_nonneg.mpr hlen)])
  obtain ⟨hlo, hhi⟩ := exp_bounds_of_abs_log_sub_le ((X.data.S.base.metric a).pos _ v hv)
    ((X.data.S.base.metric b).pos _ v hv) hlog'
  have hA0 : 0 ≤ (X.data.S.base.metric a).inner q v v :=
    ((X.data.S.base.metric a).pos _ v hv).le
  have hx1 : |4 * ((Module.finrank ℝ E : ℝ) * κ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hup : Real.exp (4 * ((Module.finrank ℝ E : ℝ) * κ)) ≤ 1 + lam := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_le hx1)).2
    rw [abs_of_nonneg (by positivity)] at h
    linarith
  have hdn : 1 - lam ≤ Real.exp (-(4 * ((Module.finrank ℝ E : ℝ) * κ))) := by
    have h := Real.add_one_le_exp (-(4 * ((Module.finrank ℝ E : ℝ) * κ)))
    linarith
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hdn hA0) hlo,
    le_trans hhi (mul_le_mul_of_nonneg_right hup hA0)⟩

/-- **Child (B1), proved.** See the module docstring. -/
theorem weakBckwdsDevSlabDrift : WeakBckwdsDevSlabDriftStatement.{u} E := by
  intro n Y X D ε y U ψ hrows t ht L ξ hξ K hslab lam hlam
  have hN0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have hm0 : 0 < min lam 1 := lt_min hlam one_pos
  have hD : 0 < 8 * ((Module.finrank ℝ E : ℝ) + 1) := by positivity
  have hκ0 : 0 < min lam 1 / (8 * ((Module.finrank ℝ E : ℝ) + 1)) := div_pos hm0 hD
  have hκD : min lam 1 / (8 * ((Module.finrank ℝ E : ℝ) + 1)) *
      (8 * ((Module.finrank ℝ E : ℝ) + 1)) = min lam 1 := div_mul_cancel₀ _ hD.ne'
  have hNκ : 4 * ((Module.finrank ℝ E : ℝ) *
      (min lam 1 / (8 * ((Module.finrank ℝ E : ℝ) + 1)))) ≤ min lam 1 / 2 := by
    nlinarith [hκ0.le]
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [hslab _ hκ0, hσ.eventually (hrows.eventually_slice ht)] with j hj hsl w hw v
  exact weakBckwdsDevSlabDrift_point (X (L.subsequence (ξ j)))
    (by linarith [(ht (L.subsequence (ξ j))).1]) (ht (L.subsequence (ξ j))).2
    (fun s hs => hrows.regular _ ⟨hsl.1.trans hs.1, hs.2⟩) _ (hj w hw).2 hκ0.le hNκ v

/-- **(3B) `WeakBckwdsDevEvolvedChartsStatement` over (B2), (B3) and (B5).** (B1) is
`weakBckwdsDevSlabDrift`. -/
theorem weakBckwdsDevEvolvedCharts_of_open
    (h2 : WeakBckwdsDevFinalSliceConvergesStatement.{u} E)
    (h3 : WeakBckwdsDevEvolvedAnchorStatement.{u} E)
    (h5 : WeakBckwdsDevChartTransferStatement.{u} E) :
    WeakBckwdsDevEvolvedChartsStatement.{u} E :=
  weakBckwdsDevEvolvedCharts_of_children weakBckwdsDevSlabDrift h2 h3 h5

end RicciFlow.Bamler.Structure
