/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowShiLipschitz
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLocalBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison

/-! # Child 4b-P over two children: slice capture and forward ball control

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294.

Child 4b-P (`WeakBckwdsDevFinalWindowParabolicBallStatement`,
`WeakBckwdsDevFinalWindowShiChildren.lean`) is closed here over

* **Child 4b-P1** `WeakBckwdsDevFinalWindowSliceCaptureStatement` (limit geometry, open):
  there are an admissible `V'` and `R > 0` such that eventually the time-`tᵢ` closed balls of
  radius `R` about `chart w`, `w ∈ closure V`, lie in the chart image of `closure V'`.
* **Child 4b-P2** `closedRowBallForward` (proved here): on a closed row regular on `[t₀, T]`,
  `T - t₀ ≤ 2`, if `|Rm| ≤ K` on the time-`t₀` closed ball `B` of radius `R` about `p` over
  `[t₀, T]`, then every time-`σ` closed ball of radius `R / (2 e^{2n²K})` about `p`,
  `σ ∈ [t₀, T]`, lies in `B` (`metric_inner_exp_bounds_of_curvature_bound`,
  `closedBall_isCompact_subset_of_local_metric_lower`).

`weakBckwdsDevFinalWindowParabolicBall_of_sliceCapture`: with `V'` from 4b-P1, the final
window bound for `V'` (`τ', C'`) and the past smallness for `V'` at `t₂ = -τ'/2`, `η = 1`, give
`|Rm| ≤ K = max C' 1 + 1` on the chart image of `closure V'` over `[tᵢ, Tᵢ]`; 4b-P2 with
`t₀ = tᵢ` gives the balls; `τ₁ = τ'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Child 4b-P2: forward control of small balls -/

/-- **Child 4b-P2: small balls stay in a ball with bounded curvature.** For `K, R > 0` there
is `ρ > 0` such that on every closed row regular on `[t₀, T]`, `T - t₀ ≤ 2`, if `|Rm| ≤ K`
on the time-`t₀` closed ball of radius `R` about `p` at all times of `[t₀, T]`, then for every
`σ ∈ [t₀, T]` the time-`σ` closed ball of radius `ρ = R / (2 e^{2n²K})` about `p` lies in
that ball: `g(t₀) ≤ e^{4n²K} g(σ)` on the ball. -/
theorem closedRowBallForward {K R : ℝ} (hK : 0 < K) (hR : 0 < R) :
    ∀ (X : ClosedUnitRicciSource.{u} E) (t₀ T : ℝ), t₀ ≤ T → T - t₀ ≤ 2 →
      Icc t₀ T ⊆ X.domain.regular → ∀ p : X.data.M,
      (∀ y ∈ riemannianClosedBallOf (X.data.S.base.metric t₀) p R, ∀ r ∈ Icc t₀ T,
        weakBckwdsDevRmNorm X r y ≤ K) →
      ∀ σ ∈ Icc t₀ T, riemannianClosedBallOf (X.data.S.base.metric σ) p
        (R / (2 * Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K))) ⊆
        riemannianClosedBallOf (X.data.S.base.metric t₀) p R := by
  set Lc := Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K) with hLc
  have hL : 0 < Lc := Real.exp_pos _
  intro X t₀ T hT hT2 hreg p hcurv σ hσ
  have hcar : Icc t₀ T ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hlower : ∀ y ∈ riemannianClosedBallOf (X.data.S.base.metric t₀) p R,
      ∀ v : TangentSpace 𝓘(ℝ, E) y, (X.data.S.base.metric t₀).inner y v v ≤
        Lc ^ 2 * (X.data.S.base.metric σ).inner y v v := by
    intro y hy v
    have hsq : ∀ r ∈ Icc t₀ T,
        normSq0S (X.data.S.base.metric r) y 4 (X.data.S.base.rm04 r y) ≤ K ^ 2 := by
      intro r hr
      have h1 := hcurv y hy r hr
      rw [finalWindowShi_rmNorm_eq] at h1
      have h0 := nablaKRm04NormSqIntrinsic_nonneg (I := 𝓘(ℝ, E)) X.data.S 0 r y
      have h2 := Real.sq_sqrt h0
      have h3 : 0 ≤ Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) X.data.S 0 r y) :=
        Real.sqrt_nonneg _
      change nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) X.data.S 0 r y ≤ K ^ 2
      nlinarith
    have hcmp := (metric_inner_exp_bounds_of_curvature_bound X.data.S X.data.isSolution hcar
      (fun r hr => hreg (Ioo_subset_Icc_self hr)) y hsq hσ ⟨le_rfl, hT⟩ v).1
    rw [Real.sqrt_sq hK.le] at hcmp
    have hpos : 0 ≤ (X.data.S.base.metric σ).inner y v v :=
      metric_inner_self_nonneg (X.data.S.base.metric σ) y v
    have habs : |σ - t₀| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
    have hexp : Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K * |σ - t₀|) ≤ Lc ^ 2 := by
      rw [hLc, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) ^ 2 * K := by positivity
      push_cast
      nlinarith
    have hmul : (X.data.S.base.metric t₀).inner y v v ≤
        Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K * |σ - t₀|) *
          (X.data.S.base.metric σ).inner y v v := by
      have he := Real.exp_pos (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K * |σ - t₀|)
      rw [Real.exp_neg] at hcmp
      have := mul_le_mul_of_nonneg_left hcmp he.le
      rwa [← mul_assoc, mul_inv_cancel₀ he.ne', one_mul] at this
    exact hmul.trans (mul_le_mul_of_nonneg_right hexp hpos)
  have hcpt : IsCompact (riemannianClosedBallOf (X.data.S.base.metric t₀) p R) :=
    (isClosed_le (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ _)
      continuous_const).isCompact
  have hr : R / (2 * Lc) < R / Lc := div_lt_div_of_pos_left hR hL (by linarith)
  exact (Perelman.CanonicalNeighborhood.FiniteHorn.closedBall_isCompact_subset_of_local_metric_lower
    (X.data.S.base.metric t₀) (X.data.S.base.metric σ) p hR hL hr hcpt hlower).2

/-! ## Child 4b-P1: capture at the slice -/

variable (E) in
/-- **Child 4b-P1: the chart images of an admissible `V'` capture uniform row balls at the
slices** (Bamler III, line 7294; Bamler II, `Thm_smooth_convergence`). For every admissible
`V` there are an admissible `V'` and `R > 0` such that eventually, for every `w ∈ closure V`,
the time-`tᵢ` closed ball of radius `R` about `chart w` lies in the chart image of
`closure V'`.

*Why true (route).* The sector is open (`weakBckwdsDevSectorOpen`) and `closure V` is compact
in it; cover `closure V` by finitely many atlas charts `cₖ` with closed coordinate balls
`B̄(cₖ wₖ, 2rₖ) ⊆ cₖ.target`, `cₖ.symm (B̄(cₖ wₖ, 2rₖ)) ⊆ sector`, such that the balls
`B(cₖ wₖ, rₖ)` cover `closure V`. Put `V' = V ∪ ⋃ₖ cₖ.symm (B(cₖ wₖ, 2rₖ))`: open,
preconnected (each piece is preconnected and meets `V`, since it is open and meets
`closure V`), with compact closure in the sector. At the slice (`metric_converges`,
offset `0`) the pulled-back metrics `chartᵢ^* g(tᵢ)` in the coordinates `cₖ` converge in `C⁰`
on `B̄(cₖ wₖ, 2rₖ)` to the limit coefficients, which are bounded below by some `λₖ > 0`;
so eventually `chartᵢ^* g(tᵢ) ≥ (λₖ/2)|·|²` there, and `chartBallCapture'` puts the
time-`tᵢ` ball of radius `√(λₖ/2) rₖ` about `chart w`, `w ∈ cₖ.symm B(cₖ wₖ, rₖ)`, into
the chart image of `cₖ.symm B̄(w-centred ball of radius rₖ) ⊆ closure V'`. Take
`R = minₖ √(λₖ/2) rₖ / 2`.

*Refute verdict.* Static flat rows (flat tori, charts isometric): `R` = a fixed fraction of
the distance from `closure V` to the axis. `R` comes after `V`, before `j`. Only the slice
`tᵢ` is used, where `metric_converges` holds; no completeness of a chart is claimed (the
balls are small and stay in a compact part of the sector). -/
def WeakBckwdsDevFinalWindowSliceCaptureStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitConeLimitGen n (n - 2) 1 X y t) (ξ : ℕ → ℕ), StrictMono ξ →
  ∀ (θ₀ : L.Link) (x₀ : L.Limit) (V : Set L.Limit), IsOpen V → IsPreconnected V → x₀ ∈ V →
    IsCompact (closure V) → closure V ⊆ L.sector θ₀ →
  ∃ V' : Set L.Limit, IsOpen V' ∧ IsPreconnected V' ∧ x₀ ∈ V' ∧ IsCompact (closure V') ∧
    closure V' ⊆ L.sector θ₀ ∧ ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ w ∈ closure V,
      riemannianClosedBallOf
          ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
          (L.chart (ξ j) w) R ⊆ L.chart (ξ j) '' closure V'

/-! ## Child 4b-P over 4b-P1 and 4b-P2 -/

/-- **Child 4b-P (`WeakBckwdsDevFinalWindowParabolicBallStatement`) over child 4b-P1.**
See the module docstring; 4b-P2 is `closedRowBallForward`. -/
theorem weakBckwdsDevFinalWindowParabolicBall_of_sliceCapture
    (hP1 : WeakBckwdsDevFinalWindowSliceCaptureStatement.{u} E) :
    WeakBckwdsDevFinalWindowParabolicBallStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hpast hfin
  obtain ⟨V', hV'o, hV'c, hx₀', hcl', hsub', R₀, hR₀, hcap⟩ :=
    hP1 n hdim h2n X y t L ξ hξ θ₀ x₀ V hVo hVc hx₀ hcl hsub
  obtain ⟨τ', hτ', C', hC'⟩ := hfin V' hV'o hV'c hx₀' hcl' hsub'
  have hK : 0 < max C' 1 + 1 := by linarith [le_max_right C' 1]
  have hp := hpast V' hV'o hV'c hx₀' hcl' hsub' (-(τ' / 2))
    ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩ 1 one_pos
  have hDt : Tendsto (fun j => D (L.subsequence (ξ j))) atTop atTop :=
    h.window_tendsto.comp (L.strictMono.comp hξ).tendsto_atTop
  refine ⟨τ', hτ', R₀ / (2 * Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * (max C' 1 + 1))),
    by positivity, max C' 1 + 1, hK, ?_⟩
  filter_upwards [hcap, hC', hp, hDt.eventually_ge_atTop 2] with j hcapj hC'j hpj hDj
    w hw σ hσ q hq s hs
  have hT := ht (L.subsequence (ξ j))
  have hreg : Icc (t (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time ⊆
      (X (L.subsequence (ξ j))).domain.regular := by
    refine (Icc_subset_Icc ?_ le_rfl).trans (h.regular (L.subsequence (ξ j)))
    linarith [h.kernel_start (L.subsequence (ξ j)), hT.2]
  have hcurvV' : ∀ q' ∈ riemannianClosedBallOf
      ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
      (L.chart (ξ j) w) R₀, ∀ r ∈ Icc (t (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time,
      weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) r q' ≤ max C' 1 + 1 := by
    intro q' hq' r hr
    obtain ⟨w', hw', rfl⟩ := hcapj w hw hq'
    rcases le_total r ((X (L.subsequence (ξ j))).time + -(τ' / 2)) with h1 | h1
    · have := (hpj w' hw').2 r ⟨hr.1, h1⟩
      linarith [le_max_right C' 1]
    · have := hC'j w' hw' r ⟨by linarith [hτ'.1], hr.2⟩
      linarith [le_max_left C' 1]
  have hball := closedRowBallForward hK hR₀ (X (L.subsequence (ξ j)))
    (t (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time (by linarith [hT.1])
    (by linarith [hT.2]) hreg (L.chart (ξ j) w) hcurvV' σ
    ⟨by linarith [hσ.1, hT.1, hτ'.2], hσ.2⟩ hq
  exact hcurvV' q hball s ⟨by linarith [hs.1, hT.1, hτ'.2], hs.2⟩

end RicciFlow.Bamler.Structure
