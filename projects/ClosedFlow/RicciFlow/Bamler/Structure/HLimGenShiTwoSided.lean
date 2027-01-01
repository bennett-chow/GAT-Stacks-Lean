/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenShiStatements
import RicciFlow.Bamler.Structure.HLimGenForwardWindowCompactness
import RicciFlow.Analysis.Heat.HamiltonChartNoInjective

/-! # hLim general-`n` port, row 22: the two-sided coordinate lemma in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147.
Plan `the project notes`, §2 row 22.

`centredTwoSidedCoordinateShiGen` is the proof of `centredTwoSidedCoordinateShi`
(`CentredForwardShiLeavesProof.lean`) with the model `ℝⁿ`. Hamilton's lemma without
injectivity, `hamiltonChartMetricDerivativeNoInj`, is already stated in every dimension `d`;
it is applied at `d = n`. The smoothness of the coordinate coefficients is
`ClosedUnitRicciSource.rowMetricCoord_contDiffAt_hlimGen`
(`HLimGenForwardWindowCompactness.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open DifferentialGeometry.Geometry RicciFlow.Analysis.Heat.HamiltonChart in
/-- **The two-sided coordinate lemma in dimension `n`, proved** (proof of
`centredTwoSidedCoordinateShi`) from Hamilton's lemma without injectivity
(`hamiltonChartMetricDerivativeNoInj`) applied to `Φᵢ = chart i ∘ c.symm` on
`U₁ = thickening (δ/3) K`, with `ρ² = min θ (1/2)` and base time `sᵢ`. The `σ = 0` slice
of the past convergence is read through `inr` (`chartMetric_norm_iteratedFDeriv_comp_clm_le`)
on the open box over `U₂ = thickening (2δ/3) K ⊇ closure U₁`. -/
theorem centredTwoSidedCoordinateShiGen {n : ℕ} :
    CentredTwoSidedCoordinateShiStatementGen.{u} E n := by
  intro hdim _ X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hT c hc K hKc
    hK
  -- coordinate neighbourhoods `K ⊆ U₁ ⊆ closure U₁ ⊆ U₂ ⊆ closure U₂ ⊆ c.target`
  obtain ⟨δ, hδ, hδt⟩ := hK.exists_cthickening_subset_open c.open_target hKc
  set U₁ := Metric.thickening (δ / 3) K
  set U₂ := Metric.thickening (2 * δ / 3) K
  have hU₁o : IsOpen U₁ := Metric.isOpen_thickening
  have hU₂o : IsOpen U₂ := Metric.isOpen_thickening
  have hKU₁ : K ⊆ U₁ := Metric.self_subset_thickening (by positivity) K
  have hcl₁ : closure U₁ ⊆ U₂ := (Metric.closure_thickening_subset_cthickening _ _).trans
    (Metric.cthickening_subset_thickening' (by positivity) (by linarith) K)
  have hcl₂ : closure U₂ ⊆ Metric.cthickening (2 * δ / 3) K :=
    Metric.closure_thickening_subset_cthickening _ _
  have hU₂c : IsCompact (closure U₂) :=
    (hK.cthickening (r := 2 * δ / 3)).of_isClosed_subset isClosed_closure hcl₂
  have hU₂t : closure U₂ ⊆ c.target :=
    hcl₂.trans ((Metric.cthickening_mono (by linarith) K).trans hδt)
  have hU₁c : IsCompact (closure U₁) :=
    hU₂c.of_isClosed_subset isClosed_closure (hcl₁.trans subset_closure)
  have hU₁t : closure U₁ ⊆ c.target := hcl₁.trans (subset_closure.trans hU₂t)
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  set L := c.symm '' closure U₂
  have hLc : IsCompact L := hU₂c.image_of_continuousOn (hcs.continuousOn.mono hU₂t)
  obtain ⟨η, hη, hconvP⟩ := hpast c hc (closure U₁) hU₁t hU₁c
  obtain ⟨θ, hθ, hTL⟩ := hT L hLc
  -- the window
  set r : ℝ := min θ (1 / 2)
  have hr0 : 0 < r := lt_min hθ (by norm_num)
  have hrθ : r ≤ θ := min_le_left _ _
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  set ρ : ℝ := Real.sqrt r
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hr0
  have hρ2 : ρ ^ 2 = r := Real.sq_sqrt hr0.le
  -- the limit coefficients
  set Ginf : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      ℝ := fun q => pullbackMetricCoefficients metric c.symm q.1 q.2.1 q.2.2
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients metric c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hG : ContDiffOn ℝ ∞ Ginf (c.target ×ˢ univ) := by
    have h1 := (hB₀.comp contDiffOn_fst fun q hq => hq.1).clm_apply
      ((contDiff_fst.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))))
    exact h1.clm_apply ((contDiff_snd.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))))
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hGpos : ∀ z ∈ c.target, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v) := by
    intro z hz v hv
    have hbij := hmd.symm.mfderiv_bijective (x := z) (by rwa [c.symm_source])
    exact pullbackMetricCoefficients_pos metric hbij.1 hv
  -- the flow and the maps
  have hflowAll : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn ((X i).data.S.base.metric)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2)) := fun i =>
    (isRicciFlowOn_of_isOpen_subset_regular (X i).data.isSolution isOpen_Ioo
      (Ioo_subset_Icc_self.trans (hreg i))).mono
      (Icc_subset_Ioo (by rw [hρ2]; linarith) (by rw [hρ2]; linarith))
  have hsm₂ : ∀ᶠ i in atTop, ∀ z ∈ closure U₂,
      ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (chart i ∘ c.symm) z := by
    filter_upwards [hexh L hLc] with i hi z hz
    have hzt : z ∈ c.target := hU₂t hz
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm z :=
      (hcs z hzt).contMDiffAt (c.open_target.mem_nhds hzt)
    have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (c.symm z) :=
      (hsm i _ (hi ⟨z, hz, rfl⟩)).contMDiffAt ((hopen i).mem_nhds (hi ⟨z, hz, rfl⟩))
    exact h2.comp z h1
  have hsm₁ : ∀ᶠ i in atTop, ∀ z ∈ closure U₁,
      ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (chart i ∘ c.symm) z :=
    hsm₂.mono fun i hi z hz => hi z (subset_closure (hcl₁ hz))
  -- the `σ = 0` slice of the past convergence
  set S : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) := Ioo (-r) r ×ˢ (U₂ ×ˢ univ)
  have hSo : IsOpen S := isOpen_Ioo.prod (hU₂o.prod isOpen_univ)
  have hconv : ∀ p : ℕ, MapCPConvergenceOn
      (closure U₁ ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun i q => ((X i).data.S.base.metric (s i)).inner ((chart i ∘ c.symm) q.1)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (chart i ∘ c.symm) q.1 q.2.1)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (chart i ∘ c.symm) q.1 q.2.2)) Ginf := by
    intro p ε hε
    obtain ⟨k0, hk0⟩ := hconvP p ε hε
    obtain ⟨k1, hk1⟩ := eventually_atTop.1 hsm₂
    refine ⟨max k0 k1, fun k hk j hj x hx => ?_⟩
    have hsmk := hk1 k (le_of_max_le_right hk)
    have hRk : ContDiffOn ℝ ∞
        (fun y => rowMetricCoord (X k).data.S.base.metric (s k) (chart k) c y -
          limitMetricCoord metric c y) S := by
      intro y hy
      refine ContDiffAt.contDiffWithinAt ?_
      have hR : ContDiffAt ℝ ∞ (rowMetricCoord (X k).data.S.base.metric (s k) (chart k) c) y :=
        (X k).rowMetricCoord_contDiffAt_hlimGen (hreg k) (chart k) c
          ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
          (hsmk y.2.1 (subset_closure hy.2.1))
      have hy2 : y.2 ∈ c.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n))) :=
        ⟨hU₂t (subset_closure hy.2.1), mem_univ _⟩
      have hGy : ContDiffAt ℝ ∞ Ginf y.2 :=
        hG.contDiffAt ((c.open_target.prod isOpen_univ).mem_nhds hy2)
      have hLy : ContDiffAt ℝ ∞ (limitMetricCoord metric c) y :=
        hGy.comp y contDiff_snd.contDiffAt
      exact hR.sub hLy
    have hxS : ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) x ∈ S :=
      ⟨⟨by simp only [ContinuousLinearMap.inr_apply]; linarith,
        by simp only [ContinuousLinearMap.inr_apply]; linarith⟩, hcl₁ hx.1, mem_univ _⟩
    have hcomp := chartMetric_norm_iteratedFDeriv_comp_clm_le hSo hRk
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) hxS j
    have hfun : (fun y => ((X k).data.S.base.metric (s k)).inner ((chart k ∘ c.symm) y.1)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (chart k ∘ c.symm) y.1 y.2.1)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (chart k ∘ c.symm) y.1 y.2.2) - Ginf y) =
        (fun y => rowMetricCoord (X k).data.S.base.metric (s k) (chart k) c y -
          limitMetricCoord metric c y) ∘ ContinuousLinearMap.inr ℝ ℝ
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
      funext y
      simp only [Function.comp_apply, ContinuousLinearMap.inr_apply, rowMetricCoord, add_zero]
      rfl
    have h0 := hk0 k (le_of_max_le_left hk) j hj (0, x) ⟨⟨neg_nonpos.mpr hη.le, le_rfl⟩, hx⟩
    simp only [mapDerivNorm] at h0 ⊢
    rw [hfun]
    refine hcomp.trans ?_
    have hn : ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))‖ ^ j ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ _ _)
    calc _ ≤ ε * 1 := mul_le_mul h0 hn (by positivity) hε.le
      _ = ε := mul_one ε
  -- curvature bounds
  have hcurv : ∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U₁,
      ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
        Real.sqrt (normSq0S ((X i).data.S.base.metric σ) ((chart i ∘ c.symm) z) 4
          (metricRm04At ((X i).data.S.base.metric σ) ((chart i ∘ c.symm) z))) ≤ A := by
    obtain ⟨A, hA⟩ := hTL 0
    refine ⟨A, hA.mono fun i hi z hz σ hσ => ?_⟩
    rw [hρ2] at hσ
    have h := hi (c.symm z) ⟨z, subset_closure (hcl₁ hz), rfl⟩ (σ - s i)
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hnn : 0 ≤ RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric σ) (chart i (c.symm z)) := Real.sqrt_nonneg _
    rw [show s i + (σ - s i) = σ by ring,
      ← RicciFlow.Pseudolocality.curvatureNorm_sq_solution, Real.sqrt_sq hnn] at h
    exact h
  have hcd : ∀ K' ⊆ U₁, IsCompact K' → ∀ δ' : ℝ, 0 < δ' → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ z ∈ K', ∀ σ ∈ Icc (-ρ ^ 2 + δ') (ρ ^ 2),
        curvDerivNorm m ((X i).data.S.base.metric (s i + σ)) ((chart i ∘ c.symm) z) ≤ C := by
    intro K' hK'U _ δ' _ m
    obtain ⟨C, hC⟩ := hTL m
    refine ⟨C, hC.mono fun i hi z hz σ hσ => ?_⟩
    rw [hρ2] at hσ
    have h := hi (c.symm z) ⟨z, subset_closure (hcl₁ (subset_closure (hK'U hz))), rfl⟩ σ
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq] at h
    exact h
  -- Hamilton's lemma
  have hham := hamiltonChartMetricDerivativeNoInj E (fun i => (X i).data.M)
    (fun i => (X i).data.S.base.metric) s ρ n (fun i => chart i ∘ c.symm) U₁ c.target Ginf
    hdim.symm hρ0 hU₁o hU₁c c.open_target hU₁t (Eventually.of_forall hflowAll) hsm₁ hG hGpos
    hconv hcurv hcd
  have hQc : IsCompact (Icc 0 (r / 2) ×ˢ (K ×ˢ (Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
    isCompact_Icc.prod (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hQsub : Icc 0 (r / 2) ×ˢ (K ×ˢ (Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
        Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ (U₁ ×ˢ univ) := by
    rintro ⟨σ, z, v, w⟩ ⟨hσ, hz, -⟩
    rw [hρ2]
    exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hKU₁ hz, mem_univ _⟩
  refine ⟨r / 2, by positivity, fun q => ?_⟩
  obtain ⟨C, hC⟩ := hham _ hQc hQsub q
  exact ⟨C, hC.mono fun i hi v hv => hi v hv⟩

/-- The n=4 two-sided coordinate lemma from the Gen one at `n = 4`. -/
theorem centredTwoSidedCoordinateShi_of_gen_four :
    CentredTwoSidedCoordinateShiStatement.{u} E :=
  centredTwoSidedCoordinateShiStatementGen_four.1 centredTwoSidedCoordinateShiGen

end RicciFlow.Bamler.Structure
