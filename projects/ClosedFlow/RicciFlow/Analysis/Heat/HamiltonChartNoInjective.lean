/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartCurvTower
import RicciFlow.Analysis.Heat.TowerRicciGrowth
import RicciFlow.Analysis.Heat.HamiltonChartChildren

/-! # Hamilton's coordinate lemma without injectivity of the charts

Hamilton, *A compactness property for solutions of the Ricci flow*, Amer. J. Math. 117 (1995),
Lemma 2.4. The project statements `HamiltonChartSpatialStatement`,
`HamiltonChartMetricTensorStatement` and `HamiltonChartMetricDerivativeStatement` list the
hypothesis `∀ᶠ i, InjOn (Φ i) (closure U)`, which their proofs never use: the argument is
pointwise in `z` and uses only injectivity of `dΦᵢ`, which follows from the eventual uniform
ellipticity. Charts into collapsing or non-simply connected rows need not be injective on a
fixed set, so the versions without that hypothesis are recorded here, with the same proofs.

## Main results

* `hamiltonChartSpatialNoInj`, `hamiltonChartMetricTensorNoInj`,
  `hamiltonChartMetricDerivativeNoInj`: the three statements without `InjOn`, proved
  (the proofs of `hamiltonChartSpatial_of_growth`, `hamiltonChartMetricTensor_of_children` and
  `hamiltonChartMetricDerivative_of_tensor`, with the proved children
  `chartCurvTower`, `towerRicciGrowth` and `coordinateFlowJointBound`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.HamiltonChart

open _root_.Manifold DifferentialGeometry Bundle DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Bamler.Structure
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Heat.ChartCurvature
open RicciFlow.Analysis.Heat.ChartRicciGrowth RicciFlow.Analysis.Heat.TowerRicciGrowth

universe u uE

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `HamiltonChartSpatialStatement` without the injectivity hypothesis on `Φᵢ`. True by the
proof of `hamiltonChartSpatial_of_growth`, which does not use it. -/
def HamiltonChartSpatialNoInjStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ),
    d = Module.finrank ℝ E → 0 < ρ → IsOpen U → IsCompact (closure U) → IsOpen V →
    closure U ⊆ V →
    (∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2))) →
    (∀ᶠ i in atTop, ∀ z ∈ closure U, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z) →
    ContDiffOn ℝ ∞ Ginf (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v)) →
    (∀ p : ℕ, DifferentialGeometry.CheegerGromovCompactness.MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i q => (g i (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf) →
    (∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (Tensor0SBundle.normSq0S (g i σ) (Φ i z) 4 (metricRm04At (g i σ) (Φ i z))) ≤
        A) →
    (∀ K ⊆ U, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ∀ σ ∈ Icc (-ρ ^ 2 + δ) (ρ ^ 2), curvDerivNorm m (g i (s i + σ)) (Φ i z) ≤ C) →
    ∀ Q, IsCompact Q → Q ⊆ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U → ∀ k : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ q ∈ Q,
        ‖iteratedFDeriv ℝ k (fun z => chartMetricTensorFamily (g i) (s i) (Φ i) (q.1, z)) q.2‖
          ≤ C

/-- **Hamilton's spatial estimate without injectivity**, by the proof of
`hamiltonChartSpatial_of_growth` with the proved coordinate Ricci growth estimate. -/
theorem hamiltonChartSpatialNoInj : HamiltonChartSpatialNoInjStatement.{u} E := by
  have hgr : ChartRicciDerivativeGrowthStatement.{u} E :=
    chartRicciDerivativeGrowth_of_tower (E := E) (chartCurvTower E) towerRicciGrowth
  intro M _ _ _ _ _ g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hG hGpos hconv
    hcurv hcd Q hQ hQsub k
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hW : IsOpen (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U) := isOpen_Ioo.prod hUo
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  obtain ⟨lam, hlam, hlow⟩ := chartMetric_eventually_lower E M g s ρ d Φ U V Ginf hUc hUV
    hflow hG hGpos (hconv 0) hcurv
  have hwin : ∀ i, ∀ q ∈ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U,
      Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ∈ 𝓝 (s i + q.1) := fun i q hq =>
    Icc_mem_nhds (by linarith [hq.1.1]) (by linarith [hq.1.2])
  have hsmG : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i))
      (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U) := by
    filter_upwards [hflow, hsm] with i hfi hsmi q hq
    have hmem : (s i + q.1, Φ i q.2) ∈
        Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ×ˢ (univ : Set (M i)) :=
      ⟨mem_of_mem_nhds (hwin i q hq), mem_univ _⟩
    have hg := (hfi.metric_local_extension.contMDiffOn _ hmem).contMDiffAt
      (prod_mem_nhds (hwin i q hq) univ_mem)
    exact (chartMetricTensorFamily_contDiffAt (g i) (s i) (Φ i) q hg
      (hsmi q.2 (subset_closure hq.2))).contDiffWithinAt
  have hUon : ∀ᶠ i in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U :=
    hsm.mono fun i hsmi z hz => (hsmi z (subset_closure hz)).contMDiffWithinAt
  have hderG : ∀ᶠ i in atTop, ∀ q ∈ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U,
      HasDerivAt (fun τ => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, q.2))
        ((-2 : ℝ) • ricciJetFormula d
          (jet2 (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (q.1, z')) q.2)) q.1 := by
    filter_upwards [hflow, hUon, hlow] with i hfi hUoni hlowi q hq
    have hinjU : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) y) := by
      intro y hy
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 := hlowi y (subset_closure hy) (s i)
        ⟨by linarith [sq_nonneg ρ], by linarith [sq_nonneg ρ]⟩ v
      rw [hv] at h1
      simp only [map_zero] at h1
      by_contra hv0
      exact (not_le.mpr (mul_pos hlam (pow_pos (norm_pos_iff.mpr hv0) 2))) h1
    exact hasDerivAt_chartMetricTensorFamily hfi (s i) hUo hUoni hinjU hdim (hwin i q hq) hq.2
  -- the box `[-T, T] × K`
  obtain ⟨T, hT0, hTρ, K, hK, hKU, hQbox⟩ : ∃ T : ℝ, 0 ≤ T ∧ T < ρ ^ 2 ∧ ∃ K,
      IsCompact K ∧ K ⊆ U ∧ Q ⊆ Icc (-T) T ×ˢ K := by
    rcases Q.eq_empty_or_nonempty with h | hne
    · exact ⟨0, le_rfl, hρ2, ∅, isCompact_empty, empty_subset _, by simp [h]⟩
    obtain ⟨q0, hq0, hmax⟩ := hQ.exists_isMaxOn hne
      (continuous_abs.comp continuous_fst).continuousOn
    refine ⟨|q0.1|, abs_nonneg _, abs_lt.2 (hQsub hq0).1, Prod.snd '' Q,
      hQ.image continuous_snd, ?_, fun q hq => ⟨abs_le.1 (isMaxOn_iff.1 hmax q hq),
        ⟨q, hq, rfl⟩⟩⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (hQsub hq).2
  have hTW : ∀ τ ∈ Icc (-T) T, ∀ z ∈ K, (τ, z) ∈ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U :=
    fun τ hτ z hz => ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hKU hz⟩
  -- the bound at `σ = 0`
  have hzero : ∀ k : ℕ, ∃ B0 : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (0, z')) z‖ ≤
        B0 := by
    intro k
    have hVo' : IsOpen (V ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)))) := hVo.prod isOpen_univ
    have hKc : IsCompact (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
      hUc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hcont : ContinuousOn (iteratedFDeriv ℝ k Ginf) (V ×ˢ univ) :=
      (hG.continuousOn_iteratedFDerivWithin (natCast_le_infty k) hVo'.uniqueDiffOn).congr
        fun x hx => (iteratedFDerivWithin_of_isOpen k hVo' hx).symm
    obtain ⟨CG, hCG⟩ := hKc.exists_bound_of_continuousOn
      (hcont.mono (prod_mono hUV (subset_univ _)))
    obtain ⟨k0, hk0⟩ := hconv k 1 one_pos
    refine ⟨1 + max CG 0, ?_⟩
    filter_upwards [hsmG, eventually_ge_atTop k0] with i hsmi hik z hz
    have hH : ContDiffOn ℝ ∞ (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (0, y)) U :=
      hsmi.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy =>
        ⟨⟨neg_lt_zero.2 hρ2, hρ2⟩, hy⟩
    refine norm_iteratedFDeriv_bilin_le (hH.contDiffAt (hUo.mem_nhds (hKU hz))) k
      (by positivity) fun v w hv hw => ?_
    set F3 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        ℝ := fun q => (g i (s i)).inner (Φ i q.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2) with hF3
    have hfeq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) =>
          chartMetricTensorFamily (g i) (s i) (Φ i) (0, p.1) p.2.1 p.2.2) = F3 := by
      funext p
      simp only [hF3, chartMetricTensorFamily, add_zero]
      rfl
    have h3 : ContDiffOn ℝ ∞ F3 (U ×ˢ univ) := by
      rw [← hfeq]
      exact ((hH.comp contDiffOn_fst fun p hp => hp.1).clm_apply
        (contDiff_fst.comp contDiff_snd).contDiffOn).clm_apply
        (contDiff_snd.comp contDiff_snd).contDiffOn
    have hs := norm_iteratedFDeriv_slice_le (hUo.prod isOpen_univ) h3 (z := z) (c := (v, w))
      ⟨hKU hz, mem_univ _⟩ k
    refine le_trans (le_of_eq ?_) (hs.trans ?_)
    · rw [← hfeq]
    have hx : ((z, v, w) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ∈ closure U ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨subset_closure (hKU hz), mem_closedBall_zero_iff.2 hv.le,
        mem_closedBall_zero_iff.2 hw.le⟩
    have h1 := hk0 i hik k le_rfl (z, v, w) hx
    simp only [mapDerivNorm] at h1
    have hF3x : ContDiffAt ℝ ∞ F3 (z, v, w) :=
      h3.contDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hKU hz, mem_univ _⟩)
    have hGx : ContDiffAt ℝ ∞ Ginf (z, v, w) :=
      hG.contDiffAt (hVo'.mem_nhds ⟨hUV (subset_closure (hKU hz)), mem_univ _⟩)
    have hsplit : F3 = (fun y => F3 y - Ginf y) + Ginf := by
      funext y
      simp
    rw [hsplit, iteratedFDeriv_add_apply ((hF3x.sub hGx).of_le (natCast_le_infty k))
      (hGx.of_le (natCast_le_infty k))]
    exact (norm_add_le _ _).trans (add_le_add h1 ((hCG _ hx).trans (le_max_left _ _)))
  -- strong induction on the order
  have hbox : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ∀ τ ∈ Icc (-T) T,
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z‖ ≤
        C := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    obtain ⟨Bl, hBl⟩ := exists_eventually_bound_lt (P := fun j i C => ∀ z ∈ K,
        ∀ τ ∈ Icc (-T) T, ‖iteratedFDeriv ℝ j
          (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z‖ ≤ C)
      (fun j i C C' hCC h z hz τ hτ => (h z hz τ hτ).trans hCC) k ih
    obtain ⟨Bc, hBc⟩ := exists_eventually_bound_lt (P := fun j i C => ∀ z ∈ K,
        ∀ σ ∈ Icc (-ρ ^ 2 + (ρ ^ 2 - T)) (ρ ^ 2), curvDerivNorm j (g i (s i + σ)) (Φ i z) ≤ C)
      (fun j i C C' hCC h z hz σ hσ => (h z hz σ hσ).trans hCC) (k + 1)
      fun j _ => hcd K hKU hK (ρ ^ 2 - T) (by linarith) j
    obtain ⟨C, hC0, hCg⟩ := hgr d k lam (max Bl Bc) hlam
    obtain ⟨B0, hB0⟩ := hzero k
    refine ⟨(B0 + 1) * Real.exp ((2 * C + 1) * T), ?_⟩
    filter_upwards [hBl, hBc, hB0, hsmG, hderG, hUon, hlow] with i hBli hBci hB0i hsmi hderi
      hUoni hlowi z hz τ hτ
    refine norm_le_of_deriv_linear
      (f := fun τ => iteratedFDeriv ℝ k
        (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z)
      (f' := fun τ => iteratedFDeriv ℝ k
        (fun z' => deriv (fun τ' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', z')) τ) z)
      (by positivity)
      (fun τ hτ => hasDerivAt_iteratedFDeriv_time hW k hsmi (q := (τ, z)) (hTW τ hτ z hz))
      (fun τ' hτ' => ?_) (by simpa using hB0i z hz) τ hτ
    have hq := hTW τ' hτ' z hz
    have hev : (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i) (s i) (Φ i)
        (τ'', z')) τ') =ᶠ[𝓝 z] fun z' => (-2 : ℝ) • ricciJetFormula d
          (jet2 (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z') :=
      Filter.eventually_of_mem (space_mem_nhds hW hq) fun z' hz' => (hderi (τ', z') hz').deriv
    have hh : ContDiffAt ℝ ∞ (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i) (s i)
        (Φ i) (τ'', z')) τ') z :=
      contDiffAt_space (q := (τ', z)) ((contDiffOn_dTime hW hsmi).contDiffAt (hW.mem_nhds hq))
    have hr : ContDiffAt ℝ ∞ (fun z' => ricciJetFormula d
        (jet2 (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z')) z := by
      refine (hh.const_smul (-1 / 2 : ℝ)).congr_of_eventuallyEq (hev.mono fun z' hz' => ?_)
      simp only at hz' ⊢
      rw [hz', smul_smul]
      norm_num
    have hD : iteratedFDeriv ℝ k (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i)
        (s i) (Φ i) (τ'', z')) τ') z = (-2 : ℝ) • iteratedFDeriv ℝ k (fun z' => ricciJetFormula
          d (jet2 (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z')) z := by
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      exact iteratedFDeriv_const_smul_apply' (hr.of_le (natCast_le_infty k))
    have hτw : s i + τ' ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2) :=
      ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
    have hgrw := hCg (M i) (g i (s i + τ')) (Φ i) U z hd hUo hUoni (hKU hz)
      (fun v => hlowi z (subset_closure (hKU hz)) (s i + τ') hτw v)
      (fun j hj => (hBli j hj z hz τ' hτ').trans (le_max_left _ _))
      (fun j hj => (hBci j (Nat.lt_succ_of_le hj) z hz τ'
        ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩).trans (le_max_right _ _))
    change ‖iteratedFDeriv ℝ k (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i)
        (s i) (Φ i) (τ'', z')) τ') z‖ ≤ 2 * C * (1 + ‖iteratedFDeriv ℝ k
          (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', z')) z‖)
    have hgrw' : ‖iteratedFDeriv ℝ k (fun z' => ricciJetFormula d
        (jet2 (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z')) z‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ k
            (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z‖) := hgrw
    rw [hD, norm_smul]
    norm_num
    nlinarith [hgrw']
  obtain ⟨C, hC⟩ := hbox k
  exact ⟨C, hC.mono fun i hi q hq => hi q.2 (hQbox hq).2 q.1 (hQbox hq).1⟩

/-- `HamiltonChartMetricTensorStatement` without the injectivity hypothesis on `Φᵢ`. -/
def HamiltonChartMetricTensorNoInjStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ),
    d = Module.finrank ℝ E → 0 < ρ → IsOpen U → IsCompact (closure U) → IsOpen V →
    closure U ⊆ V →
    (∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2))) →
    (∀ᶠ i in atTop, ∀ z ∈ closure U, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z) →
    ContDiffOn ℝ ∞ Ginf (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i q => (g i (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf) →
    (∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (normSq0S (g i σ) (Φ i z) 4 (metricRm04At (g i σ) (Φ i z))) ≤ A) →
    (∀ K ⊆ U, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ∀ σ ∈ Icc (-ρ ^ 2 + δ) (ρ ^ 2), curvDerivNorm m (g i (s i + σ)) (Φ i z) ≤ C) →
    ∀ P, IsCompact P → P ⊆ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ p ∈ P,
        ‖iteratedFDeriv ℝ m (chartMetricTensorFamily (g i) (s i) (Φ i)) p‖ ≤ C

/-- **Hamilton's tensor lemma without injectivity**, by the proof of
`hamiltonChartMetricTensor_of_children`. -/
theorem hamiltonChartMetricTensorNoInj : HamiltonChartMetricTensorNoInjStatement.{u} E := by
  have hsp : HamiltonChartSpatialNoInjStatement.{u} E := hamiltonChartSpatialNoInj E
  have hjoint := coordinateFlowJointBound
  intro M _ _ _ _ _ g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hG hGpos hconv
    hcurv hcd P hP hPsub m
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hW : IsOpen (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U) := isOpen_Ioo.prod hUo
  obtain ⟨lam, hlam, hlow⟩ := chartMetric_eventually_lower E M g s ρ d Φ U V Ginf hUc hUV
    hflow hG hGpos (hconv 0) hcurv
  have hspat := hsp M g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hG hGpos hconv
    hcurv hcd
  have hwin : ∀ i, ∀ q ∈ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U,
      Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ∈ 𝓝 (s i + q.1) := fun i q hq =>
    Icc_mem_nhds (by linarith [hq.1.1]) (by linarith [hq.1.2])
  refine (hjoint d (fun p => (-2 : ℝ) • ricciJetFormula d p) (jetDomain d) (isOpen_jetDomain d)
    ((contDiffOn_ricciJetFormula d).const_smul (-2 : ℝ)) (fun p hp => mem_jetDomain_of_pos hp)
    (fun i => chartMetricTensorFamily (g i) (s i) (Φ i)) _ hW ?_ ?_ ⟨lam, hlam, ?_⟩
    hspat).2 P hP hPsub m
  · filter_upwards [hflow, hsm] with i hfi hsmi q hq
    have hmem : (s i + q.1, Φ i q.2) ∈
        Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ×ˢ (univ : Set (M i)) :=
      ⟨mem_of_mem_nhds (hwin i q hq), mem_univ _⟩
    have hg := (hfi.metric_local_extension.contMDiffOn _ hmem).contMDiffAt
      (prod_mem_nhds (hwin i q hq) univ_mem)
    exact (chartMetricTensorFamily_contDiffAt (g i) (s i) (Φ i) q hg
      (hsmi q.2 (subset_closure hq.2))).contDiffWithinAt
  · filter_upwards [hflow, hsm, hlow] with i hfi hsmi hlowi q hq
    have hUon : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U := fun z hz =>
      (hsmi z (subset_closure hz)).contMDiffWithinAt
    have hinjU : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) y) := by
      intro y hy
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 := hlowi y (subset_closure hy) (s i)
        ⟨by linarith [sq_nonneg ρ], by linarith [sq_nonneg ρ]⟩ v
      rw [hv] at h1
      simp only [map_zero] at h1
      by_contra hv0
      exact (not_le.mpr (mul_pos hlam (pow_pos (norm_pos_iff.mpr hv0) 2))) h1
    exact hasDerivAt_chartMetricTensorFamily hfi (s i) hUo hUon hinjU hdim (hwin i q hq) hq.2
  · filter_upwards [hlow] with i hi q hq v
    exact hi q.2 (subset_closure hq.2) (s i + q.1) (mem_of_mem_nhds (hwin i q hq)) v

/-- `HamiltonChartMetricDerivativeStatement` without the injectivity hypothesis on `Φᵢ`:
every derivative of the chart metric family is eventually bounded on compacta of
`(-ρ², ρ²) × U × ℝ^d × ℝ^d`. -/
def HamiltonChartMetricDerivativeNoInjStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ),
    d = Module.finrank ℝ E → 0 < ρ → IsOpen U → IsCompact (closure U) → IsOpen V →
    closure U ⊆ V →
    (∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2))) →
    (∀ᶠ i in atTop, ∀ z ∈ closure U, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z) →
    ContDiffOn ℝ ∞ Ginf (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i q => (g i (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf) →
    (∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (normSq0S (g i σ) (Φ i z) 4 (metricRm04At (g i σ) (Φ i z))) ≤ A) →
    (∀ K ⊆ U, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ∀ σ ∈ Icc (-ρ ^ 2 + δ) (ρ ^ 2), curvDerivNorm m (g i (s i + σ)) (Φ i z) ≤ C) →
    ∀ Q, IsCompact Q → Q ⊆ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ (U ×ˢ univ) → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ x ∈ Q,
        ‖iteratedFDeriv ℝ m (chartMetricFamily (g i) (s i) (Φ i)) x‖ ≤ C

/-- **Hamilton's coordinate lemma without injectivity**, by the proof of
`hamiltonChartMetricDerivative_of_tensor`. -/
theorem hamiltonChartMetricDerivativeNoInj :
    HamiltonChartMetricDerivativeNoInjStatement.{u} E := by
  have htensor : HamiltonChartMetricTensorNoInjStatement.{u} E :=
    hamiltonChartMetricTensorNoInj E
  intro M _ _ _ _ _ g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm hG hGpos hconv
    hcurv hcd Q hQ hQsub m
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U with hSdef
  have hS : IsOpen S := isOpen_Ioo.prod hUo
  let pr : (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  let p3 : (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  let p4 : (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hQW : ∀ x ∈ Q, pr x ∈ S := fun x hx => ⟨(hQsub hx).1, (hQsub hx).2.1⟩
  have hPc : IsCompact (pr '' Q) := hQ.image pr.continuous
  have hPS : pr '' Q ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact hQW x hx
  choose C hC using fun j => htensor M g s ρ d Φ U V Ginf hd hρ hUo hUc hVo hUV hflow hsm
    hG hGpos hconv hcurv hcd (pr '' Q) hPc hPS j
  obtain ⟨Cm, hCm0, hCm⟩ := exists_nonneg_bound_le m C
  choose D3 hD3 using fun j : ℕ => hQ.exists_bound_of_continuousOn
    ((p3.contDiff (n := ∞)).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).continuousOn
  choose D4 hD4 using fun j : ℕ => hQ.exists_bound_of_continuousOn
    ((p4.contDiff (n := ∞)).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).continuousOn
  obtain ⟨D3m, hD3m0, hD3m⟩ := exists_nonneg_bound_le m D3
  obtain ⟨D4m, hD4m0, hD4m⟩ := exists_nonneg_bound_le m D4
  set Kpr : ℝ := max 1 ‖pr‖ ^ m with hKpr
  have hK0 : 0 ≤ Kpr := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hev : ∀ᶠ i in atTop, ∀ j ∈ Finset.range (m + 1), ∀ p ∈ pr '' Q,
      ‖iteratedFDeriv ℝ j (chartMetricTensorFamily (g i) (s i) (Φ i)) p‖ ≤ C j :=
    (Filter.eventually_all_finset _).2 fun j _ => hC j
  set C1 : ℝ := Cm * Kpr with hC1
  have hC10 : 0 ≤ C1 := mul_nonneg hCm0 hK0
  set C2 : ℝ := ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ * (2 ^ m * (C1 * D3m)) with hC2
  have hC20 : 0 ≤ C2 :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hC10 hD3m0))
  refine ⟨‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ *
    (2 ^ m * (C2 * D4m)), ?_⟩
  filter_upwards [hev, hflow, hsm] with i hi hfi hsi x hx
  have hHS : ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i)) S := by
    intro p hp
    have hJ : Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ×ˢ (univ : Set (M i)) ∈
        𝓝 (s i + p.1, Φ i p.2) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith [hp.1.1]) (by linarith [hp.1.2])) univ_mem
    exact (chartMetricTensorFamily_contDiffAt (g i) (s i) (Φ i) p
      (hfi.metric_local_extension.contMDiffOn.contMDiffAt hJ)
      (hsi _ (subset_closure hp.2))).contDiffWithinAt
  have hW : IsOpen (pr ⁻¹' S) := hS.preimage pr.continuous
  have hQW' : Q ⊆ pr ⁻¹' S := fun x hx => hQW x hx
  have hHpr : ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) (pr ⁻¹' S) :=
    hHS.comp pr.contDiff.contDiffOn (fun y hy => hy)
  have hb1 : ∀ j ≤ m, ∀ x ∈ Q,
      ‖iteratedFDeriv ℝ j (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) x‖ ≤ C1 := by
    intro j hj x hx
    refine (chartMetric_norm_iteratedFDeriv_comp_clm_le hS hHS pr (hQW x hx) j).trans ?_
    refine mul_le_mul ?_ ?_ (pow_nonneg (norm_nonneg _) _) hCm0
    · exact (hi j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (pr x) ⟨x, hx, rfl⟩).trans
        (hCm j hj)
    · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
        (pow_le_pow_right₀ (le_max_left _ _) hj)
  have hb3 : ∀ j ≤ m, ∀ x ∈ Q, ‖iteratedFDeriv ℝ j p3 x‖ ≤ D3m :=
    fun j hj x hx => (hD3 j x hx).trans (hD3m j hj)
  have hb4 : ∀ j ≤ m, ∀ x ∈ Q, ‖iteratedFDeriv ℝ j p4 x‖ ≤ D4m :=
    fun j hj x hx => (hD4 j x hx).trans (hD4m j hj)
  have hA := norm_iteratedFDeriv_apply_le hW hHpr p3.contDiff.contDiffOn hQW' hb1 hb3 hC10
    hD3m0
  have hAs : ContDiffOn ℝ ∞
      (fun y => (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) y (p3 y)) (pr ⁻¹' S) :=
    hHpr.clm_apply p3.contDiff.contDiffOn
  have hF := norm_iteratedFDeriv_apply_le hW hAs p4.contDiff.contDiffOn hQW' hA hb4 hC20
    hD4m0
  have hfun : chartMetricFamily (g i) (s i) (Φ i) =
      fun y => (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) y (p3 y) (p4 y) := rfl
  rw [hfun]
  exact hF m le_rfl x hx

end RicciFlow.Analysis.Heat.HamiltonChart
