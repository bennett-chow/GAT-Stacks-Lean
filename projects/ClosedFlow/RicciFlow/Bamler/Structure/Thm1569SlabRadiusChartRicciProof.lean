/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusChartBoundProof
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm
import RicciFlow.Geometry.Curvature.Metric.NormConversion

/-! # Theorem 15.69, child (a1) of (FL-a): the chart with a uniform Ricci lower bound (J645)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm` (a), (g),
TeX l.4741–4760; proof of (g) l.4830–4844 via Bamler II Theorem 9.24).

`Thm1569SlabRadiusChartRicciStatement'` (`Thm1569SlabRadiusChartBoundProof.lean`) is proved here
(`thm1569SlabRadiusChartRicci'_of_children`) over one child:

* (r1) `Thm1569SlabRadiusBackwardChartStatement'`: for each `r > 0` a constant `Λ` such that every
  regular `z` with `𝔱(z) < 0` and `r̃(z) ≥ r` is `c(p, 𝔱(z))` for an `n`-dimensional regular
  chart `c` whose interior times contain `(𝔱(z) - r²/2, 𝔱(z) + ε₀)` (some `ε₀ > 0`), whose ball
  `B_{g_{𝔱(z)}}(p, r/2)` has compact closure, and with `|Rm_{g_s}| ≤ Λ` on that ball for
  `s ∈ (𝔱(z) - r²/2, 𝔱(z)]`.

The pointwise conversion `|Rm| ≤ Λ ⟹ Ric ≥ -d²Λ g, R ≥ -d²Λ`
(`ricci_scalar_lower_of_curvDerivNorm_le`) is proved here from the repository bounds
`abs_ricciTensor_le_pred_mul_rmNorm` and `abs_scalar_le_curvDerivNorm`. The glue takes
`ρ = r/2`, `δ₀ = r²/2`, `K = n² max(Λ, 0) + 1`.

No forward survival clause of `Lem_tdrrm` (g), `T*`, `Thm1560SlabRadiusUnscathedStatement`,
`Thm1569Statement`, `Thm1569TensorStatement`, box 2.18 hypothesis, `NashTransferCore`,
`NashRowStarCover`, `NashRowOriginalRadius*` or `hessTensorAt` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The pointwise curvature conversion (proved) -/

/-- **`|Rm| ≤ Λ` gives `Ric ≥ -d²Λ g` and `R ≥ -d²Λ`** at a point of a `d`-manifold. From
`|Ric(v, v)| ≤ (d - 1)|Rm| g(v, v)` and `|R| ≤ d²|Rm|`. -/
theorem ricci_scalar_lower_of_curvDerivNorm_le {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (q : M) {Λ : ℝ} (hΛ : curvDerivNorm 0 g q ≤ Λ) :
    (∀ v : TangentSpace (𝓡 d) q,
      -((d : ℝ) ^ 2 * Λ) * g.inner q v v ≤ ricciTensor g q v v) ∧
      -((d : ℝ) ^ 2 * Λ) ≤ metricScalarAt g q := by
  have hN : 0 ≤ curvDerivNorm 0 g q := Real.sqrt_nonneg _
  have hd : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  refine ⟨fun v => ?_, ?_⟩
  · have h := RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm g q v
    rw [← RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq, hd] at h
    have hg : 0 ≤ g.inner q v v := by
      rcases eq_or_ne v 0 with h0 | h0
      · rw [h0]; simp
      · exact (g.pos q v h0).le
    have h1 := neg_abs_le (ricciTensor g q v v)
    have hdd : ((d : ℝ) - 1) * curvDerivNorm 0 g q ≤ (d : ℝ) ^ 2 * Λ := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, zero_sub, neg_one_mul, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_mul, neg_nonpos]
        exact hN
      · have h1d : (1 : ℝ) ≤ d := by exact_mod_cast h0
        have hΛ0 : 0 ≤ Λ := hN.trans hΛ
        calc ((d : ℝ) - 1) * curvDerivNorm 0 g q ≤ ((d : ℝ) - 1) * Λ :=
              mul_le_mul_of_nonneg_left hΛ (by linarith)
          _ ≤ (d : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right (by nlinarith) hΛ0
    nlinarith [mul_le_mul_of_nonneg_right hdd hg]
  · have h := RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm g q
    rw [hd] at h
    have h1 := neg_abs_le (metricScalarAt g q)
    have h2 := mul_le_mul_of_nonneg_left hΛ (sq_nonneg (d : ℝ))
    linarith

/-! ## The child -/

variable (E) in
/-- **Child (r1): the backward unscathed chart with a curvature bound** (Bamler III,
`Lem_tdrrm` (a) and the backward half of (g), TeX l.4743–4755). In the setting of
`Thm1569SlabRadiusChartRicciStatement'`, for every `r > 0` there is `Λ` such that every regular
`z` with `𝔱(z) < 0` and `r̃(z) ≥ r` is `c(p, 𝔱(z))` for a regular chart `c` of dimension `n`
whose interior times contain `(𝔱(z) - r²/2, 𝔱(z) + ε₀)` for some `ε₀ > 0`, whose ball
`B_{g_{𝔱(z)}}(p, r/2)` has compact closure, and with `|Rm_{g_s}| ≤ Λ` on that ball for
`s ∈ (𝔱(z) - r²/2, 𝔱(z)]`.

*Why true.* For `r' < r ≤ r̃(z)`, the proved `lem1516g_finite` (Bamler II Theorem 9.24, over the
proved `lem1516gRowGeometry`) on a far window gives the unscathed `P°(z; r', -r'², T')`,
`T' > 0`, inside `R*` (`smoothSet`); its backward part (`thm1560SlabRadiusBackwardSurvival_of_lt`)
lets every point of `B(z, 3r/4)` survive back to every time of `(𝔱(z) - r'², 𝔱(z)]`, and
`B(z, 3r/4)` is relatively compact in `R*`. The forward times `(𝔱(z), 𝔱(z) + ε₀)` come from
`ℛ` open: the compact closure of `B(z, 3r/4)` has a product neighbourhood (`ε₀` depends on `z`).
The chart is the realization of this neighbourhood on the carrier `B(z, 3r/4)` (dimension `n`
by smooth convergence of the `n`-dimensional rows); the intrinsic ball of radius `r/2` lies in
the slice ball `B(z, r/2)`, whose closure is compact inside the carrier. Smooth convergence and
`Lem_tdrrm` (a) (row curvature radii `r_Rm(x_k) → r̃(z) > r'`, so `|Rm| ≤ r'⁻²` on
`P(x_k; r')`) give `|Rm| ≤ r⁻²` there, so `Λ = r⁻²` works. Estimated 200–300 lines (split:
chart realization of the backward unscathed neighbourhood with compact ball closure; forward
`ε₀` from openness of `ℛ`; curvature bound through the smooth convergence). -/
def Thm1569SlabRadiusBackwardChartStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
        ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
          (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∃ Λ : ℝ,
            ∀ z ∈ R.flow.regularPart, (z.time : ℝ) < 0 → ENNReal.ofReal r ≤ Rad z →
              ∃ (c : R.flow.RegularChart) (p : c.Carrier) (ε₀ : ℝ), c.dim = n ∧ 0 < ε₀ ∧
                Ioo ((z.time : ℝ) - r ^ 2 / 2) ((z.time : ℝ) + ε₀) ⊆ interior c.times ∧
                (∀ h : (z.time : ℝ) ∈ c.times, c.toSpaceTime (p, ⟨z.time, h⟩) = z) ∧
                IsCompact (closure (riemannianBallOf (c.metric z.time) p (r / 2))) ∧
                ∀ s ∈ Ioc ((z.time : ℝ) - r ^ 2 / 2) (z.time : ℝ),
                  ∀ q ∈ riemannianBallOf (c.metric z.time) p (r / 2),
                    curvDerivNorm 0 (c.metric s) q ≤ Λ

/-! ## Glue -/

/-- **(a1) over (r1)**: `ρ = r/2`, `δ₀ = r²/2`, `K = n² max(Λ, 0) + 1`, with the pointwise
conversion `ricci_scalar_lower_of_curvDerivNorm_le` in the `n`-dimensional chart. -/
theorem thm1569SlabRadiusChartRicci'_of_children {n Δ : ℕ}
    (h1 : Thm1569SlabRadiusBackwardChartStatement'.{u} E n Δ) :
    Thm1569SlabRadiusChartRicciStatement'.{u} E n Δ := by
  intro _ hn hCS h3Δ Y Z hlim φ R C hZ hWS hI hIn hcompat ψ Rad hRad r hr a b hb
  obtain ⟨Λ, hΛ⟩ := h1 hn hCS h3Δ Y Z hlim φ R C hZ hWS hI hIn hcompat ψ Rad hRad r hr
  have hΛ0 : 0 ≤ max Λ 0 := le_max_right _ _
  refine ⟨r / 2, r ^ 2 / 2, (n : ℝ) ^ 2 * max Λ 0 + 1, by positivity, by positivity,
    by positivity, fun z hz _ hzb hzr => ?_⟩
  obtain ⟨c, p, ε₀, hdim, hε₀, hwin, hp, hcpt, hcurv⟩ := hΛ z hz (by linarith) hzr
  refine ⟨c, p, ε₀, hε₀, hwin, hp, hcpt, fun s hs q hq => ?_⟩
  have hd : (c.dim : ℝ) = n := by exact_mod_cast hdim
  obtain ⟨hRic, hScal⟩ := ricci_scalar_lower_of_curvDerivNorm_le (c.metric s) q
    ((hcurv s hs q hq).trans (le_max_left Λ 0))
  rw [hd] at hRic hScal
  refine ⟨fun v => ?_, by linarith⟩
  have hg : 0 ≤ (c.metric s).inner q v v := by
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0]; simp
    · exact ((c.metric s).pos q v h0).le
  linarith [hRic v]

end RicciFlow.Bamler.Structure
