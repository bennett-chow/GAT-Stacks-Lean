/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.HamiltonJointBoundOn
import RicciFlow.Analysis.Heat.HamiltonChartNoInjective
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm

/-! # Hamilton's coordinate lemma on a one-sided closed window

Hamilton, *A compactness property for solutions of the Ricci flow*, Amer. J. Math. 117 (1995),
Lemma 2.4; Chow et al., *The Ricci flow: techniques and applications I*, Ch. 3, Lemma 3.11.
The project's `hamiltonChartMetricDerivativeNoInj` works on symmetric open windows
`(-ρ², ρ²)` about a time of convergence. Here the data are given at the initial time `a` of a
closed window `[a, b]`, inside an open interval `(a', b')` of times where each flow is smooth:

* ellipticity `G(a, z) ≥ λ₀` and bounds of every spatial derivative of the coordinate
  coefficients `G(a, ·)` on a compact `K`;
* bounds of every `|∇^m Rm|` at `Φᵢ z`, `z ∈ K`, `σ ∈ [a, b]`.

Then every derivative of the chart metric family is eventually bounded on
`[a, b] × K × B̄ × B̄`, up to and including the closed end `σ = b`.

## Main results

* `chartMetric_lower_forward`: `G(σ) ≥ e^{-c (b - a)} G(a)` along the flow.
* `norm_le_of_deriv_linear_Icc`: Grönwall forward on `[a, b]`.
* `hamiltonChartSpatial_closedWindow`: spatial bounds on `[a, b] × K` (Grönwall forward from
  `a` for `∂_σ ∂^k g = -2 ∂^k Rc`, by strong induction on `k`, with the proved coordinate Ricci
  growth estimate).
* `hamiltonChartMetric_closedWindow`: all derivatives of `chartMetricFamily` on
  `[a, b] × K × B̄ × B̄` (`coordinateFlowJointBoundOn` with `Z = [a, b] × K` and the open
  `W = (a', b') × U`, then two Leibniz bounds for the vector slots).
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

/-! ## Grönwall forward on a closed interval -/

/-- Grönwall forward on `[a, b]` for `‖f'‖ ≤ K (1 + ‖f‖)`. -/
theorem norm_le_of_deriv_linear_Icc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f f' : ℝ → Y} {a b K δ : ℝ} (hK : 0 ≤ K)
    (hf : ∀ τ ∈ Icc a b, HasDerivAt f (f' τ) τ)
    (hb : ∀ τ ∈ Icc a b, ‖f' τ‖ ≤ K * (1 + ‖f τ‖)) (h0 : ‖f a‖ ≤ δ) :
    ∀ τ ∈ Icc a b, ‖f τ‖ ≤ (δ + 1) * Real.exp ((K + 1) * (b - a)) := by
  have hK1 : K + 1 ≠ 0 := by positivity
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h0
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := δ)
    (K := K + 1) (ε := K + 1) (a := a) (b := b)
    (fun τ hτ => (hf τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hf τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) h0
    (fun τ hτ => by
      have := hb τ (Ico_subset_Icc_self hτ)
      nlinarith [norm_nonneg (f τ)])
  intro τ hτ
  have h1 := hg τ hτ
  rw [gronwallBound_of_K_ne_0 hK1] at h1
  simp only [div_self hK1, one_mul] at h1
  have he : Real.exp ((K + 1) * (τ - a)) ≤ Real.exp ((K + 1) * (b - a)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (by positivity))
  have h2 := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ δ + 1)
  nlinarith

/-! ## One flow -/

section OneFlow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The chart metric tensor family is smooth on `(a, b) × U` when the flow is smooth on
`(s + a, s + b)` and `Φ` is smooth on the open set `U`. -/
theorem chartMetricTensorFamily_contDiffOn_window
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {s a b : ℝ}
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Ioo (s + a) (s + b))) {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → M} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U) :
    ContDiffOn ℝ ∞ (chartMetricTensorFamily g s Φ) (Ioo a b ×ˢ U) := by
  intro p hp
  have hJ : Ioo (s + a) (s + b) ×ˢ (univ : Set M) ∈ 𝓝 (s + p.1, Φ p.2) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith [hp.1.1]) (by linarith [hp.1.2])) univ_mem
  exact (chartMetricTensorFamily_contDiffAt g s Φ p
    (hg.metric_local_extension.contMDiffOn.contMDiffAt hJ)
    ((hΦ p.2 hp.2).contMDiffAt (hU.mem_nhds hp.2))).contDiffWithinAt

/-- The coordinate Ricci flow equation on `(a, b) × U`. -/
theorem chartMetricTensorFamily_hasDerivAt_window
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {s a b : ℝ}
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Ioo (s + a) (s + b))) {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → M} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y))
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E)
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : q ∈ Ioo a b ×ˢ U) :
    HasDerivAt (fun τ => chartMetricTensorFamily g s Φ (τ, q.2))
      ((-2 : ℝ) • ricciJetFormula d
        (jet2 (fun z' => chartMetricTensorFamily g s Φ (q.1, z')) q.2)) q.1 :=
  hasDerivAt_chartMetricTensorFamily hg s hU hΦ hinj hdim
    (Ioo_mem_nhds (by linarith [hq.1.1]) (by linarith [hq.1.2])) hq.2

/-- **Ellipticity forward along the flow.** If `|Rm| ≤ A` at `Φ z` on `[a, b]` and
`G(a, z) ≥ λ₀`, then `G(σ, z) ≥ e^{-c (b - a)} λ₀` on `[a, b]`, `c = 2 |n - 1| max A 0`. -/
theorem chartMetric_lower_forward {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {s a b a' b' : ℝ} (ha : a' < a) (hb : b < b')
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Ioo (s + a') (s + b'))) {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → M) (z : EuclideanSpace ℝ (Fin d)) {A lam0 : ℝ}
    (hlam0 : 0 ≤ lam0)
    (hA : ∀ σ ∈ Icc a b, curvDerivNorm 0 (g (s + σ)) (Φ z) ≤ A)
    (h0 : ∀ v, lam0 * ‖v‖ ^ 2 ≤ chartMetricTensorFamily g s Φ (a, z) v v)
    (σ : ℝ) (hσ : σ ∈ Icc a b) (v : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(2 * (|(Module.finrank ℝ E : ℝ) - 1| * max A 0) * (b - a))) * lam0 * ‖v‖ ^ 2 ≤
      chartMetricTensorFamily g s Φ (σ, z) v v := by
  set c : ℝ := 2 * (|(Module.finrank ℝ E : ℝ) - 1| * max A 0) with hc
  have hc0 : 0 ≤ c := by positivity
  set u := mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z v with hu
  set f : ℝ → ℝ := fun τ => (g τ).inner (Φ z) u u with hf
  have hnn : ∀ τ, 0 ≤ f τ := fun τ => by
    rcases eq_or_ne u 0 with h0 | h0
    · simp [hf, h0]
    · exact ((g τ).pos _ u h0).le
  have hderiv : ∀ τ ∈ Icc (s + a) (s + b),
      HasDerivWithinAt f (-2 * ricciTensor (g τ) (Φ z) u u) (Icc (s + a) (s + b)) τ := by
    intro τ hτ
    have hτ' : τ ∈ Ioo (s + a') (s + b') := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact ((hg.equation τ hτ' (Φ z) u u).hasDerivAt
      (isOpen_Ioo.mem_nhds hτ')).hasDerivWithinAt
  have hbd : ∀ τ ∈ Icc (s + a) (s + b), |-2 * ricciTensor (g τ) (Φ z) u u| ≤ c * f τ := by
    intro τ hτ
    have hR := RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm (g τ) (Φ z) u
    have hS : Real.sqrt (normSq0S (g τ) (Φ z) 4 (metricRm04At (g τ) (Φ z))) ≤ max A 0 := by
      have h := hA (τ - s) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [show s + (τ - s) = τ by ring,
        RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at h
      exact h.trans (le_max_left _ _)
    have h1 := hR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) hS (Real.sqrt_nonneg _) (abs_nonneg _)) (hnn τ))
    calc |-2 * ricciTensor (g τ) (Φ z) u u|
        = 2 * |ricciTensor (g τ) (Φ z) u u| := by rw [abs_mul]; norm_num
      _ ≤ 2 * (|(Module.finrank ℝ E : ℝ) - 1| * max A 0 * f τ) := by gcongr
      _ = c * f τ := by rw [hc]; ring
  have hs' : s + a ∈ Icc (s + a) (s + b) := ⟨le_rfl, by linarith [hσ.1, hσ.2]⟩
  have ht : s + σ ∈ Icc (s + a) (s + b) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hcmp := exp_mul_le_of_abs_derivWithin_le hderiv hbd hs' ht
  have habs : |s + σ - (s + a)| ≤ b - a := by
    rw [abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have hexp : Real.exp (-(c * (b - a))) ≤ Real.exp (-(c * |s + σ - (s + a)|)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left habs hc0))
  have hf0 : lam0 * ‖v‖ ^ 2 ≤ f (s + a) := h0 v
  have hfσ : f (s + σ) = chartMetricTensorFamily g s Φ (σ, z) v v := rfl
  rw [← hfσ]
  calc Real.exp (-(c * (b - a))) * lam0 * ‖v‖ ^ 2
      = Real.exp (-(c * (b - a))) * (lam0 * ‖v‖ ^ 2) := by ring
    _ ≤ Real.exp (-(c * |s + σ - (s + a)|)) * f (s + a) :=
        mul_le_mul hexp hf0 (by positivity) (Real.exp_pos _).le
    _ ≤ f (s + σ) := hcmp

end OneFlow

/-! ## Sequences of flows -/

section Sequences

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]

/-- **Hamilton's spatial estimate on a one-sided closed window.** Every spatial derivative of
the coordinate coefficients is eventually bounded on `[a, b] × K`: by strong induction on `k`,
along `{z} × [a, b]`, `∂_σ ∂^k g = -2 ∂^k Rc`, the coordinate Ricci growth estimate bounds this
by `C (1 + ‖∂^k g‖)`, and Grönwall forward from `σ = a` applies. -/
theorem hamiltonChartSpatial_closedWindow
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) {d : ℕ}
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) {U K : Set (EuclideanSpace ℝ (Fin d))}
    {a b a' b' : ℝ} (hd : d = Module.finrank ℝ E) (ha : a' < a) (hb : b < b')
    (hUo : IsOpen U) (hKU : K ⊆ U)
    (hflow : ∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Ioo (s i + a') (s i + b')))
    (hsm : ∀ᶠ i in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U)
    (hinj : ∀ᶠ i in atTop, ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) y))
    {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ᶠ i in atTop, ∀ q ∈ Icc a b ×ˢ K, ∀ v,
      lam * ‖v‖ ^ 2 ≤ chartMetricTensorFamily (g i) (s i) (Φ i) q v v)
    (hbase : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (a, z')) z‖ ≤
        C)
    (hcd : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ∀ σ ∈ Icc a b,
      curvDerivNorm m (g i (s i + σ)) (Φ i z) ≤ C) :
    SpatialBoundOn (Icc a b ×ˢ K) (fun i => chartMetricTensorFamily (g i) (s i) (Φ i)) := by
  have hgr : ChartRicciDerivativeGrowthStatement.{u} E :=
    chartRicciDerivativeGrowth_of_tower (E := E) (chartCurvTower E) towerRicciGrowth
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hW : IsOpen (Ioo a' b' ×ˢ U) := isOpen_Ioo.prod hUo
  have hsmG : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i))
      (Ioo a' b' ×ˢ U) :=
    (hflow.and hsm).mono fun i hi => chartMetricTensorFamily_contDiffOn_window hi.1 hUo hi.2
  have hderG : ∀ᶠ i in atTop, ∀ q ∈ Ioo a' b' ×ˢ U,
      HasDerivAt (fun τ => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, q.2))
        ((-2 : ℝ) • ricciJetFormula d
          (jet2 (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (q.1, z')) q.2)) q.1 :=
    ((hflow.and hsm).and hinj).mono fun i hi q hq =>
      chartMetricTensorFamily_hasDerivAt_window hi.1.1 hUo hi.1.2 hi.2 hdim hq
  have hZW : ∀ τ ∈ Icc a b, ∀ z ∈ K, (τ, z) ∈ Ioo a' b' ×ˢ U :=
    fun τ hτ z hz => ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hKU hz⟩
  have hbox : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ∀ τ ∈ Icc a b,
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z‖ ≤
        C := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    obtain ⟨Bl, hBl⟩ := exists_eventually_bound_lt (P := fun j i C => ∀ z ∈ K,
        ∀ τ ∈ Icc a b, ‖iteratedFDeriv ℝ j
          (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z‖ ≤ C)
      (fun j i C C' hCC h z hz τ hτ => (h z hz τ hτ).trans hCC) k ih
    obtain ⟨Bc, hBc⟩ := exists_eventually_bound_lt (P := fun j i C => ∀ z ∈ K,
        ∀ σ ∈ Icc a b, curvDerivNorm j (g i (s i + σ)) (Φ i z) ≤ C)
      (fun j i C C' hCC h z hz σ hσ => (h z hz σ hσ).trans hCC) (k + 1)
      fun j _ => hcd j
    obtain ⟨C, hC0, hCg⟩ := hgr d k lam (max Bl Bc) hlam
    obtain ⟨B0, hB0⟩ := hbase k
    refine ⟨(B0 + 1) * Real.exp ((2 * C + 1) * (b - a)), ?_⟩
    filter_upwards [hBl, hBc, hB0, hsmG, hderG, hsm, hlow] with i hBli hBci hB0i hsmi hderi
      hUoni hlowi z hz τ hτ
    refine norm_le_of_deriv_linear_Icc
      (f := fun τ => iteratedFDeriv ℝ k
        (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, z')) z)
      (f' := fun τ => iteratedFDeriv ℝ k
        (fun z' => deriv (fun τ' => chartMetricTensorFamily (g i) (s i) (Φ i) (τ', z')) τ) z)
      (by positivity)
      (fun τ hτ => hasDerivAt_iteratedFDeriv_time hW k hsmi (q := (τ, z)) (hZW τ hτ z hz))
      (fun τ' hτ' => ?_) (hB0i z hz) τ hτ
    have hq := hZW τ' hτ' z hz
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
  intro k
  obtain ⟨C, hC⟩ := hbox k
  exact ⟨C, hC.mono fun i hi q hq => hi q.2 hq.2 q.1 hq.1⟩

/-- **Hamilton's coordinate lemma on a one-sided closed window.** Flows smooth on
`(sᵢ + a', sᵢ + b') ⊇ [sᵢ + a, sᵢ + b]`, maps `Φᵢ` smooth and immersive on an open `U ⊇ K`
(`K` compact, `d = dim`), ellipticity and bounds of every spatial derivative of the coordinate
coefficients at `σ = a` on `K`, and bounds of every `|∇^m Rm|` at `Φᵢ z` (`z ∈ K`,
`σ ∈ [a, b]`): then every derivative of `chartMetricFamily` is eventually bounded on
`[a, b] × K × B̄ × B̄`. Source: Hamilton, Amer. J. Math. 117 (1995), Lemma 2.4; Chow et al.,
Part I, Ch. 3, Lemma 3.11. -/
theorem hamiltonChartMetric_closedWindow
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) {d : ℕ}
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) {U K : Set (EuclideanSpace ℝ (Fin d))}
    {a b a' b' : ℝ} (hd : d = Module.finrank ℝ E) (ha : a' < a) (hb : b < b')
    (hUo : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hflow : ∀ᶠ i in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i)
      (Ioo (s i + a') (s i + b')))
    (hsm : ∀ᶠ i in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U)
    (hinj : ∀ᶠ i in atTop, ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) y))
    (hlow0 : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ᶠ i in atTop, ∀ z ∈ K, ∀ v,
      lam0 * ‖v‖ ^ 2 ≤ chartMetricTensorFamily (g i) (s i) (Φ i) (a, z) v v)
    (hbase : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (a, z')) z‖ ≤
        C)
    (hcd : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K, ∀ σ ∈ Icc a b,
      curvDerivNorm m (g i (s i + σ)) (Φ i z) ≤ C) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Icc a b ×ˢ (K ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)),
      ‖iteratedFDeriv ℝ n (chartMetricFamily (g i) (s i) (Φ i)) x‖ ≤ C := by
  obtain ⟨lam0, hlam0, hlow0'⟩ := hlow0
  obtain ⟨A, hA⟩ := hcd 0
  set lam : ℝ := Real.exp (-(2 * (|(Module.finrank ℝ E : ℝ) - 1| * max A 0) * (b - a))) *
    lam0 with hlamdef
  have hlam : 0 < lam := by positivity
  have hlow : ∀ᶠ i in atTop, ∀ q ∈ Icc a b ×ˢ K, ∀ v,
      lam * ‖v‖ ^ 2 ≤ chartMetricTensorFamily (g i) (s i) (Φ i) q v v := by
    filter_upwards [hflow, hlow0', hA] with i hfi hli hAi q hq v
    exact chartMetric_lower_forward ha hb hfi (Φ i) q.2 hlam0.le
      (fun σ hσ => hAi q.2 hq.2 σ hσ) (hli q.2 hq.2) q.1 hq.1 v
  have hspat := hamiltonChartSpatial_closedWindow g s Φ hd ha hb hUo hKU hflow hsm hinj hlam
    hlow hbase hcd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hW : IsOpen (Ioo a' b' ×ˢ U) := isOpen_Ioo.prod hUo
  have hZW : Icc a b ×ˢ K ⊆ Ioo a' b' ×ˢ U :=
    fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hKU hq.2⟩
  have hsmG : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i))
      (Ioo a' b' ×ˢ U) :=
    (hflow.and hsm).mono fun i hi => chartMetricTensorFamily_contDiffOn_window hi.1 hUo hi.2
  have hderG : ∀ᶠ i in atTop, ∀ q ∈ Ioo a' b' ×ˢ U,
      HasDerivAt (fun τ => chartMetricTensorFamily (g i) (s i) (Φ i) (τ, q.2))
        ((-2 : ℝ) • ricciJetFormula d
          (jet2 (fun z' => chartMetricTensorFamily (g i) (s i) (Φ i) (q.1, z')) q.2)) q.1 :=
    ((hflow.and hsm).and hinj).mono fun i hi q hq =>
      chartMetricTensorFamily_hasDerivAt_window hi.1.1 hUo hi.1.2 hi.2 hdim hq
  have hposW : ∀ᶠ i in atTop, ∀ q ∈ Ioo a' b' ×ˢ U, ∀ v, v ≠ 0 →
      0 < chartMetricTensorFamily (g i) (s i) (Φ i) q v v := by
    filter_upwards [hinj] with i hi q hq v hv
    have hu : mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.2 v ≠ 0 := fun h0 =>
      hv ((injective_iff_map_eq_zero _).1 (hi q.2 hq.2) v h0)
    exact (g i (s i + q.1)).pos _ _ hu
  have hjoint : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Icc a b ×ˢ K,
      ‖iteratedFDeriv ℝ j (chartMetricTensorFamily (g i) (s i) (Φ i)) q‖ ≤ C := fun j =>
    coordinateFlowJointBoundOn d (fun p => (-2 : ℝ) • ricciJetFormula d p) (jetDomain d)
      (isOpen_jetDomain d) ((contDiffOn_ricciJetFormula d).const_smul (-2 : ℝ))
      (fun p hp => mem_jetDomain_of_pos hp)
      (fun i => chartMetricTensorFamily (g i) (s i) (Φ i)) _ _ hW hZW hsmG hderG hposW
      ⟨lam, hlam, hlow⟩ hspat j
  -- the vector slots
  set Q : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) := Icc a b ×ˢ (K ×ˢ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) with hQdef
  have hQ : IsCompact Q :=
    isCompact_Icc.prod (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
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
  have hQZ : ∀ x ∈ Q, pr x ∈ Icc a b ×ˢ K := fun x hx => ⟨hx.1, hx.2.1⟩
  have hQW : ∀ x ∈ Q, pr x ∈ Ioo a' b' ×ˢ U := fun x hx => hZW (hQZ x hx)
  choose C hC using hjoint
  obtain ⟨Cm, hCm0, hCm⟩ := exists_nonneg_bound_le n C
  choose D3 hD3 using fun j : ℕ => hQ.exists_bound_of_continuousOn
    ((p3.contDiff (n := ∞)).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).continuousOn
  choose D4 hD4 using fun j : ℕ => hQ.exists_bound_of_continuousOn
    ((p4.contDiff (n := ∞)).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).continuousOn
  obtain ⟨D3m, hD3m0, hD3m⟩ := exists_nonneg_bound_le n D3
  obtain ⟨D4m, hD4m0, hD4m⟩ := exists_nonneg_bound_le n D4
  set Kpr : ℝ := max 1 ‖pr‖ ^ n with hKpr
  have hK0 : 0 ≤ Kpr := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hev : ∀ᶠ i in atTop, ∀ j ∈ Finset.range (n + 1), ∀ p ∈ Icc a b ×ˢ K,
      ‖iteratedFDeriv ℝ j (chartMetricTensorFamily (g i) (s i) (Φ i)) p‖ ≤ C j :=
    (Filter.eventually_all_finset _).2 fun j _ => hC j
  set C1 : ℝ := Cm * Kpr with hC1
  have hC10 : 0 ≤ C1 := mul_nonneg hCm0 hK0
  set C2 : ℝ := ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ * (2 ^ n * (C1 * D3m)) with hC2
  have hC20 : 0 ≤ C2 :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hC10 hD3m0))
  refine ⟨‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ *
    (2 ^ n * (C2 * D4m)), ?_⟩
  filter_upwards [hev, hsmG] with i hi hHS x hx
  have hW' : IsOpen (pr ⁻¹' (Ioo a' b' ×ˢ U)) := hW.preimage pr.continuous
  have hQW' : Q ⊆ pr ⁻¹' (Ioo a' b' ×ˢ U) := fun x hx => hQW x hx
  have hHpr : ContDiffOn ℝ ∞ (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr)
      (pr ⁻¹' (Ioo a' b' ×ˢ U)) :=
    hHS.comp pr.contDiff.contDiffOn (fun y hy => hy)
  have hb1 : ∀ j ≤ n, ∀ x ∈ Q,
      ‖iteratedFDeriv ℝ j (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) x‖ ≤ C1 := by
    intro j hj x hx
    refine (chartMetric_norm_iteratedFDeriv_comp_clm_le hW hHS pr (hQW x hx) j).trans ?_
    refine mul_le_mul ?_ ?_ (pow_nonneg (norm_nonneg _) _) hCm0
    · exact (hi j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (pr x) (hQZ x hx)).trans
        (hCm j hj)
    · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
        (pow_le_pow_right₀ (le_max_left _ _) hj)
  have hb3 : ∀ j ≤ n, ∀ x ∈ Q, ‖iteratedFDeriv ℝ j p3 x‖ ≤ D3m :=
    fun j hj x hx => (hD3 j x hx).trans (hD3m j hj)
  have hb4 : ∀ j ≤ n, ∀ x ∈ Q, ‖iteratedFDeriv ℝ j p4 x‖ ≤ D4m :=
    fun j hj x hx => (hD4 j x hx).trans (hD4m j hj)
  have hA' := norm_iteratedFDeriv_apply_le hW' hHpr p3.contDiff.contDiffOn hQW' hb1 hb3 hC10
    hD3m0
  have hAs : ContDiffOn ℝ ∞
      (fun y => (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) y (p3 y))
      (pr ⁻¹' (Ioo a' b' ×ˢ U)) :=
    hHpr.clm_apply p3.contDiff.contDiffOn
  have hF := norm_iteratedFDeriv_apply_le hW' hAs p4.contDiff.contDiffOn hQW' hA' hb4 hC20
    hD4m0
  have hfun : chartMetricFamily (g i) (s i) (Φ i) =
      fun y => (chartMetricTensorFamily (g i) (s i) (Φ i) ∘ pr) y (p3 y) (p4 y) := rfl
  rw [hfun]
  exact hF n le_rfl x hx

end Sequences

end RicciFlow.Analysis.Heat.HamiltonChart
