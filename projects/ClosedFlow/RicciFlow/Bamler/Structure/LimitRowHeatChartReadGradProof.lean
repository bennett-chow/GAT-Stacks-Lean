/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowHeatJetOnCompactProof
import RicciFlow.Bamler.Structure.LimitRowHeatChartGradPrime

/-! # The chart gradient of the heat reads on a coordinate ball (child J-heat-grad), proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7129 ("standard local derivative
estimates").

`limitRowHeatChartReadGrad` proves `LimitRowHeatChartReadGradStatement`
(`LimitRowHeatJetOnCompactProof.lean`) from `limitRowHeatChartGrad_prime`
(`LimitRowHeatChartGradPrime.lean`, the `'`-maps copy of the proved `limitRowHeatChartGrad`).
For the ball `B(w, 2ε)` in the chart region of `ℛ*`, take the window
`[a', b'] = [w₁ - 3ε/2, w₁ + 3ε/2]`: its times lie in `interior c.times ∩ (a, 0)`, since
`(s, w₂) ∈ B(w, 2ε)`. The compact `K = swap(B̄(w, ε)) ⊆ c'.target × (a', b')`. On the open
window `(a', b')` the window point `c(c'⁻¹ z, π σ)` is the chart point `c(c'⁻¹ z, σ)`, so near
every `q ∈ B̄(w, ε)` the read `f_k` agrees with `g_k ∘ swap`, `g_k` the read of
`limitRowHeatChartGrad_prime`; `swap` is an isometry, so `‖Df_k(q)‖ ≤ ‖Dg_k(swap q)‖ ≤ Cb`.

`limitRowHeatJetOnCompact` then proves the hDevWA leaf `LimitRowHeatJetOnCompactStatement`
(`WeakBckwdsDevRowCoordJetOnCompactProof.lean`) outright.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (J-heat-grad), proved.** See the module docstring. -/
theorem limitRowHeatChartReadGrad : LimitRowHeatChartReadGradStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M ha hlt hS hI hIn hcompat D u hsm hheat hC0 c c' hc' w ε hε
    hball
  have htw : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ interior c.times ∧ s ∈ Ioo a 0 := by
    intro s hs
    have hb : (s, w.2) ∈ Metric.ball w (2 * ε) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hs (by linarith)
    have hr := hball hb
    refine ⟨hr.1, ?_⟩
    obtain ⟨hsw, -⟩ := hr.2.2 (interior_subset hr.1)
    exact hsw
  set a' : ℝ := w.1 - 3 * ε / 2 with ha'
  set b' : ℝ := w.1 + 3 * ε / 2 with hb'
  have hab : a' ≤ b' := by linarith
  have hIcc : ∀ s ∈ Icc a' b', |s - w.1| < 2 * ε := fun s hs => by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hsub : Icc a' b' ⊆ interior c.times := fun s hs => (htw s (hIcc s hs)).1
  have hwin : Icc a' b' ⊆ Ioo a 0 := fun s hs => (htw s (hIcc s hs)).2
  set K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ) := Prod.swap '' Metric.closedBall w ε with hK
  have hKc : IsCompact K := (isCompact_closedBall w ε).image continuous_swap
  have hKU : K ⊆ c'.target ×ˢ Ioo a' b' := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 := Metric.mem_closedBall.1 hq
    rw [Prod.dist_eq] at h1
    have h2 : |q.1 - w.1| ≤ ε := by
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans h1
    have hqb : q ∈ Metric.ball w (2 * ε) := Metric.closedBall_subset_ball (by linarith) hq
    have h3 := abs_le.1 h2
    refine ⟨(hball hqb).2.1, ?_, ?_⟩
    · change a' < q.1
      linarith [h3.1]
    · change q.1 < b'
      linarith [h3.2]
  obtain ⟨Cb, hCb⟩ := limitRowHeatChartGrad_prime Y Z hlim φ R C hZ a M ha hlt hS hI hIn
    hcompat D u hsm hheat hC0 c a' b' hab hsub hwin c' hc' K hKc hKU
  refine ⟨Cb, ?_⟩
  filter_upwards [hCb] with k hk q hq
  set g : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ := fun x =>
    u k ((Z (φ k)).T + x.2) (D.map k (stChartWindowPoint c hab hsub (c'.symm x.1, x.2)))
    with hg
  obtain ⟨hd, hn⟩ := hk (Prod.swap q) (mem_image_of_mem _ hq)
  have hq1 : q.1 ∈ Ioo a' b' := (hKU (mem_image_of_mem _ hq)).2
  -- the read agrees with `g ∘ swap` near `q`
  have heq : (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      u k ((Z (φ k)).T + q'.1) (lrstRead (D.map k) (Z (φ k)).p c c' q')) =ᶠ[𝓝 q]
      g ∘ Prod.swap := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show q ∈ Ioo a' b' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin c.dim))) from
        ⟨hq1, mem_univ _⟩)] with q' hq'
    have hyt : q'.1 ∈ c.times := interior_subset (hsub (Ioo_subset_Icc_self hq'.1))
    have hτ : stChartWindowTime c hab hsub q'.1 = ⟨q'.1, hyt⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self hq'.1))
    simp only [Function.comp_apply, hg, Prod.fst_swap, Prod.snd_swap, lrstRead,
      lrstSliceRead, hyt, ↓reduceDIte, stChartWindowPoint, hτ]
  -- the swap
  set S : ℝ × EuclideanSpace ℝ (Fin c.dim) →L[ℝ] EuclideanSpace ℝ (Fin c.dim) × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))).prod
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))) with hSdef
  have hS : HasFDerivAt (Prod.swap : ℝ × EuclideanSpace ℝ (Fin c.dim) → _) S q :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hSv : ∀ v, ‖S v‖ = ‖v‖ := fun v => by
    simp only [hSdef, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', Prod.norm_def, max_comm]
  have hcomp := (hd.hasFDerivAt.comp q hS).congr_of_eventuallyEq heq
  rw [hcomp.fderiv]
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans hn
  refine ContinuousLinearMap.opNorm_le_bound _ hCb0 fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  calc _ ≤ ‖fderiv ℝ g (Prod.swap q)‖ * ‖S v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ g (Prod.swap q)‖ * ‖v‖ := by rw [hSv]
    _ ≤ Cb * ‖v‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)

/-- **(J-heat), proved.** `limitRowHeatJetOnCompact_of_grad` over the proved chart gradient
child `limitRowHeatChartReadGrad`. -/
theorem limitRowHeatJetOnCompact : LimitRowHeatJetOnCompactStatement.{u} E :=
  limitRowHeatJetOnCompact_of_grad limitRowHeatChartReadGrad

end RicciFlow.Bamler.Structure
