/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.HamiltonChartClosedWindow

/-! # Hamilton's spatial estimate on windows closed at a varying final time

Hamilton, *A compactness property for solutions of the Ricci flow*, Amer. J. Math. 117 (1995),
Lemma 2.4; used for child (B2-Ham) of `WeakBckwdsDevFinalSliceSplit.lean` (Bamler III,
arXiv:2009.03243v2, lines 7295–7296).

`hamiltonChartSpatial_closedWindow` needs every flow on a window `(sᵢ + a', sᵢ + b')` with
`b < b'` fixed in `i`. Here the right end `bᵢ ≤ B` of the window `[a, bᵢ]` may vary with `i`,
and each flow need only be smooth on its own `(sᵢ + a', sᵢ + b'ᵢ)`, `bᵢ < b'ᵢ`, with no
uniformity of the margin `b'ᵢ - bᵢ`: the proof of `hamiltonChartSpatial_closedWindow` is
pointwise in `i` except for the Grönwall constant, which only needs `bᵢ - a ≤ B - a`.
This is the case of a final time `Tᵢ` at the end of a regular slab.

* `hamiltonChartSpatial_endpointWindow`: every spatial derivative of the coordinate
  coefficients is eventually bounded on `{(τ, z) : τ ∈ [a, bᵢ], z ∈ K}`.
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]

/-- **Hamilton's spatial estimate on windows closed at a varying right end.** As
`hamiltonChartSpatial_closedWindow`, with the window `[a, bᵢ]`, `bᵢ ≤ B`, and each flow smooth
on its own `(sᵢ + a', sᵢ + b'ᵢ)`, `bᵢ < b'ᵢ`. -/
theorem hamiltonChartSpatial_endpointWindow
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) {d : ℕ}
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) {U K : Set (EuclideanSpace ℝ (Fin d))}
    {a a' B : ℝ} (b b' : ℕ → ℝ) (hd : d = Module.finrank ℝ E) (ha : a' < a)
    (hbB : ∀ i, b i ≤ B) (hbb : ∀ i, b i < b' i)
    (hUo : IsOpen U) (hKU : K ⊆ U)
    (hflow : ∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Ioo (s i + a') (s i + b' i)))
    (hsm : ∀ᶠ i in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U)
    (hinj : ∀ᶠ i in atTop, ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) y))
    {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ᶠ i in atTop, ∀ q ∈ Icc a (b i) ×ˢ K, ∀ v,
      lam * ‖v‖ ^ 2 ≤ chartMetricTensorFamily (g i) (s i) (Φ i) q v v)
    (hbase : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (a, z')) z‖ ≤
        C)
    (hcd : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ∀ σ ∈ Icc a (b i),
      curvDerivNorm m (g i (s i + σ)) (Φ i z) ≤ C) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ∀ τ ∈ Icc a (b i),
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z‖ ≤
        C := by
  have hgr : ChartRicciDerivativeGrowthStatement.{u} E :=
    chartRicciDerivativeGrowth_of_tower (E := E) (chartCurvTower E) towerRicciGrowth
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hW : ∀ i, IsOpen (Ioo a' (b' i) ×ˢ U) := fun i => isOpen_Ioo.prod hUo
  have hsmG : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i))
      (Ioo a' (b' i) ×ˢ U) :=
    (hflow.and hsm).mono fun i hi => chartMetricTensorFamily_contDiffOn_window hi.1 hUo hi.2
  have hderG : ∀ᶠ i in atTop, ∀ q ∈ Ioo a' (b' i) ×ˢ U,
      HasDerivAt (fun τ => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, q.2))
        ((-2 : ℝ) • ricciJetFormula d
          (jet2 (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (q.1, z')) q.2)) q.1 :=
    ((hflow.and hsm).and hinj).mono fun i hi q hq =>
      chartMetricTensorFamily_hasDerivAt_window hi.1.1 hUo hi.1.2 hi.2 hdim hq
  have hZW : ∀ i, ∀ τ ∈ Icc a (b i), ∀ z ∈ K, (τ, z) ∈ Ioo a' (b' i) ×ˢ U :=
    fun i τ hτ z hz => ⟨⟨by linarith [hτ.1], by linarith [hτ.2, hbb i]⟩, hKU hz⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨Bl, hBl⟩ := exists_eventually_bound_lt (P := fun j i C => ∀ z ∈ K,
      ∀ τ ∈ Icc a (b i), ‖iteratedFDeriv ℝ j
        (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z‖ ≤ C)
    (fun j i C C' hCC h z hz τ hτ => (h z hz τ hτ).trans hCC) k ih
  obtain ⟨Bc, hBc⟩ := exists_eventually_bound_lt (P := fun j i C => ∀ z ∈ K,
      ∀ σ ∈ Icc a (b i), curvDerivNorm j (g i (s i + σ)) (Φ i z) ≤ C)
    (fun j i C C' hCC h z hz σ hσ => (h z hz σ hσ).trans hCC) (k + 1)
    fun j _ => hcd j
  obtain ⟨C, hC0, hCg⟩ := hgr d k lam (max Bl Bc) hlam
  obtain ⟨B0, hB0⟩ := hbase k
  refine ⟨(B0 + 1) * Real.exp ((2 * C + 1) * (max B a - a)), ?_⟩
  filter_upwards [hBl, hBc, hB0, hsmG, hderG, hsm, hlow] with i hBli hBci hB0i hsmi hderi
    hUoni hlowi z hz τ hτ
  have hgw := norm_le_of_deriv_linear_Icc (K := 2 * C) (δ := B0)
    (f := fun τ => iteratedFDeriv ℝ k
      (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z)
    (f' := fun τ => iteratedFDeriv ℝ k
      (fun z' => deriv (fun τ' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', z')) τ) z)
    (by linarith)
    (fun τ hτ => hasDerivAt_iteratedFDeriv_time (hW i) k hsmi (q := (τ, z))
      (hZW i τ hτ z hz))
    (fun τ' hτ' => ?_) (hB0i z hz) τ hτ
  · have hB0nn : 0 ≤ B0 + 1 := by linarith [(norm_nonneg _).trans (hB0i z hz)]
    refine hgw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ (by linarith))) hB0nn)
    linarith [hbB i, le_max_left B a]
  have hq := hZW i τ' hτ' z hz
  have hev : (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i) (s i) (Φ i)
      (τ'', z')) τ') =ᶠ[𝓝 z] fun z' => (-2 : ℝ) • ricciJetFormula d
        (jet2 (fun y => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', y)) z') :=
    Filter.eventually_of_mem (space_mem_nhds (hW i) hq) fun z' hz' =>
      (hderi (τ', z') hz').deriv
  have hh : ContDiffAt ℝ ∞ (fun z' => deriv (fun τ'' => chartMetricTensorFamily (g i) (s i)
      (Φ i) (τ'', z')) τ') z :=
    contDiffAt_space (q := (τ', z)) ((contDiffOn_dTime (hW i) hsmi).contDiffAt
      ((hW i).mem_nhds hq))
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
  have hgrw := hCg (M i) (g i (s i + τ')) (Φ i) U z hd hUo hUoni (hKU hz)
    (fun v => hlowi (τ', z) ⟨hτ', hz⟩ v)
    (fun j hj => (hBli j hj z hz τ' hτ').trans (le_max_left _ _))
    (fun j hj => (hBci j (Nat.lt_succ_of_le hj) z hz τ' hτ').trans (le_max_right _ _))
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

end RicciFlow.Analysis.Heat.HamiltonChart
