/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureProof
import RicciFlow.Bamler.Structure.LimitRowWindowStageRowBallChart
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonPacking
import RicciFlow.Bamler.Regularity.CurvatureRadiusCylinder

/-! # The time shift of the row distance (`LimitRowWindowStageRowBallStatement'`)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, proof of Claim 9.24.1 (l.6232–6275).

`limitRowWindowStageRowBall` proves the child `LimitRowWindowStageRowBallStatement'` of
`LimitRowRegularScaleWindowStageRowCaptureProof.lean`.

*Proof.* Eventually `r_Rm(zs k) > e ≥ n ρ'`, `d_{g(T + t₀)}(zs k, xs (k + M)) < ρ'/8` and
`|t(zs k) - t₀| < δ = e² / (2n² + 1)` (`t(zs k) → t(z) = t₀`). Then `|Rm| ≤ e⁻²` on
`B_{g(T + t(zs k))}(zs k, ρ'/4)` over the times between `T + t₀` and `T + t(zs k)` (the actual
curvature radius, `isCurvatureRadius_of_lt`), and `2 n² e⁻² |t(zs k) - t₀| ≤ 1`, so the distance
distortion `ChartCutoff.riemannianBallOf_half_subset_of_curvDerivNorm_le` gives
`d_{g(T + t(zs k))}(zs k, xs (k + M)) < ρ'/4`. A row ball at time `t(zs k)` lies in the slice
ball of the regular part (`LimitRow.exists_mem_sliceBall_of_riemannianEDistOf_lt`), which gives
the window point `v k` over `xs (k + M)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Distance distortion along a row at one index.** If `r_Rm(z, T + s) > e > 0`, `ρ/4 ≤ e`,
`s, t₀` lie in the slab, `|s - t₀| < e² / (2n² + 1)` and `d_{g(T + t₀)}(z, y) < ρ/8`, then
`d_{g(T + s)}(z, y) < ρ/4`. -/
theorem LimitRow.riemannianEDistOf_lt_of_curvatureRadius {Y : ℝ} (X : LimitRow.{u} E Y)
    {z y : X.M} {s t₀ e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) (hρe : ρ / 4 ≤ e)
    (hs : s ∈ Icc X.shiftStart 0) (ht₀ : t₀ ∈ Icc X.shiftStart 0)
    (hrad : ENNReal.ofReal e < curvatureRadius X.S z (X.T + s))
    (hst : |s - t₀| < e ^ 2 / (2 * (Module.finrank ℝ E : ℝ) ^ 2 + 1))
    (hd : riemannianEDistOf (I := 𝓘(ℝ, E)) (X.S.base.metric (X.T + t₀)) z y <
      ENNReal.ofReal (ρ / 8)) :
    riemannianEDistOf (I := 𝓘(ℝ, E)) (X.S.base.metric (X.T + s)) z y <
      ENNReal.ofReal (ρ / 4) := by
  by_cases heq : s = t₀
  · subst heq
    exact hd.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hD : ∀ r ∈ Icc X.shiftStart 0, X.T + r ∈ X.D.carrier := fun r hr => by
    have h := X.shift_slab_subset hr
    simpa only [mem_preimage, div_one] using h
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hden : 0 < 2 * n ^ 2 + 1 := by positivity
  have h12 : min (X.T + s) (X.T + t₀) < max (X.T + s) (X.T + t₀) :=
    min_lt_max.2 fun h => heq (by linarith)
  have hJ : Icc (min (X.T + s) (X.T + t₀)) (max (X.T + s) (X.T + t₀)) ⊆ X.D.carrier :=
    X.interval.uIcc_subset (hD s hs) (hD t₀ ht₀)
  have hw : max (X.T + s) (X.T + t₀) - min (X.T + s) (X.T + t₀) <
      e ^ 2 / (2 * n ^ 2 + 1) := by
    have h := abs_lt.1 hst
    rcases le_total (X.T + s) (X.T + t₀) with h' | h'
    · rw [min_eq_left h', max_eq_right h']
      linarith
    · rw [min_eq_right h', max_eq_left h']
      linarith
  have hδe : e ^ 2 / (2 * n ^ 2 + 1) ≤ e ^ 2 :=
    div_le_self (sq_nonneg e) (by nlinarith [sq_nonneg n])
  have hflowRF : RicciFlow.Geometry.IsRicciFlowOn X.S.base.metric
      (Icc (min (X.T + s) (X.T + t₀)) (max (X.T + s) (X.T + t₀))) :=
    ⟨fun c' hc d' hd' _ => metricFamilyLocallySmoothOn_of_locallySmoothOn
        X.flow.metric_local_extension ((Icc_subset_Icc hc.1 hd'.2).trans hJ),
      fun τ hτ x' v w => (X.flow.equation τ (hJ hτ) x' v w).mono hJ⟩
  have hcr : IsCurvatureRadius X.S z (X.T + s) e := isCurvatureRadius_of_lt _ he hrad
  have hsI : X.T + s ∈ Icc (min (X.T + s) (X.T + t₀)) (max (X.T + s) (X.T + t₀)) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have htI : X.T + t₀ ∈ Icc (min (X.T + s) (X.T + t₀)) (max (X.T + s) (X.T + t₀)) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  have hRm : ∀ y' ∈ riemannianBallOf (X.S.base.metric (X.T + s)) z (ρ / 4),
      ∀ σ' ∈ Icc (min (X.T + s) (X.T + t₀)) (max (X.T + s) (X.T + t₀)),
        curvDerivNorm 0 (X.S.base.metric σ') y' ≤ e⁻¹ ^ 2 := by
    intro y' hy' σ' hσ'
    have hσ2 : |σ' - (X.T + s)| ≤ e ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ'.1, hσ'.2, hsI.1, hsI.2]
    exact hcr.2 σ' (hJ hσ') hσ2 y' (lt_of_lt_of_le hy' (ENNReal.ofReal_le_ofReal hρe))
  have hQ : 2 * (n ^ 2 * e⁻¹ ^ 2) *
      (max (X.T + s) (X.T + t₀) - min (X.T + s) (X.T + t₀)) ≤ 1 := by
    set w := max (X.T + s) (X.T + t₀) - min (X.T + s) (X.T + t₀) with hwdef
    have hw0 : 0 ≤ w := by rw [hwdef]; linarith
    have hK0 : 0 ≤ e⁻¹ ^ 2 := sq_nonneg _
    have hKe : e⁻¹ ^ 2 * e ^ 2 = 1 := by field_simp
    have hw' : w * (2 * n ^ 2 + 1) ≤ e ^ 2 := by
      rw [← le_div_iff₀ hden]
      exact hw.le
    calc 2 * (n ^ 2 * e⁻¹ ^ 2) * w ≤ e⁻¹ ^ 2 * (w * (2 * n ^ 2 + 1)) := by
          nlinarith [mul_nonneg hK0 hw0]
      _ ≤ e⁻¹ ^ 2 * e ^ 2 := mul_le_mul_of_nonneg_left hw' hK0
      _ = 1 := hKe
  have hsub := RicciFlow.Geometry.ChartCutoff.riemannianBallOf_half_subset_of_curvDerivNorm_le
    X.S.base.metric hflowRF h12 subset_rfl hsI htI z (by positivity : (0 : ℝ) ≤ ρ / 4) hQ hRm
  have hy : y ∈ riemannianBallOf (X.S.base.metric (X.T + t₀)) z (ρ / 4 / 2) := by
    rw [show ρ / 4 / 2 = ρ / 8 by ring]
    exact hd
  exact hsub hy

/-- **The time shift of the row distance holds.** -/
theorem limitRowWindowStageRowBall : LimitRowWindowStageRowBallStatement'.{u} E := by
  intro _ Y Z φ R C σ xs a₀ M hlt hS hIn ρ' e t₀ hρ' hne hlo hhi z zs hzt hconv hrad hprox
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hρe : ρ' ≤ e := by nlinarith
  have he : 0 < e := by linarith
  have hρ4 : ρ' / 4 ≤ e := by linarith
  have hδ : 0 < e ^ 2 / (2 * n ^ 2 + 1) := by positivity
  have htk : Tendsto (fun k => ((zs k).time : ℝ)) atTop (𝓝 t₀) := hzt ▸ hconv.1
  have hclose : ∀ᶠ k in atTop, |((zs k).time : ℝ) - t₀| < e ^ 2 / (2 * n ^ 2 + 1) :=
    (Metric.tendsto_nhds.1 htk _ hδ).mono fun k hk => by rwa [Real.dist_eq] at hk
  have hρsq : 0 < ρ' ^ 2 := by positivity
  have hex : ∀ᶠ k in atTop, ∃ v : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime,
      v ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        (zs k) (ρ' / 4) ∧
      (show (Z (φ (σ (k + M)))).M from v.point.val) =
        (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val) := by
    filter_upwards [hrad, hprox, hclose] with k hk hpk hck
    have hsk : ((zs k).time : ℝ) ∈ Icc (Z (φ (σ (k + M)))).shiftStart 0 ∩ Ioo a₀ 0 :=
      (zs k).time.2.1
    have hltk : (Z (φ (σ (k + M)))).shiftStart < a₀ := hlt k
    have ht₀ : t₀ ∈ Icc (Z (φ (σ (k + M)))).shiftStart 0 :=
      ⟨by linarith, by linarith⟩
    have hball := LimitRow.riemannianEDistOf_lt_of_curvatureRadius (Z (φ (σ (k + M))))
      he hρ' hρ4 hsk.1 ht₀ hk hck hpk
    obtain ⟨hz, w, hw, hwb, hwy⟩ := LimitRow.exists_mem_sliceBall_of_riemannianEDistOf_lt
      (Z (φ (σ (k + M)))) a₀ (hlt k) (hS.ordConnected_times (some k)) (hIn (some k))
      (hS.regularPartsCompatible' (some k)) (zs k) _ hball
    refine ⟨w, ?_, hwy⟩
    rw [regularSliceBall,
      dite_eq_left (show zs k ∈ (lrwcP Z φ R σ M a₀ (some k)).flow.regularPart from hz)]
    exact ⟨⟨w, hw⟩, hwb, rfl⟩
  have hpick : ∀ k, ∃ v : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime,
      (∃ v : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime,
      v ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        (zs k) (ρ' / 4) ∧
      (show (Z (φ (σ (k + M)))).M from v.point.val) =
        (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val)) →
      v ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        (zs k) (ρ' / 4) ∧
      (show (Z (φ (σ (k + M)))).M from v.point.val) =
        (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val) := fun k => by
    by_cases h : ∃ v : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime,
      v ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        (zs k) (ρ' / 4) ∧
      (show (Z (φ (σ (k + M)))).M from v.point.val) =
        (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val)
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨zs k, fun h' => absurd h' h⟩
  choose v hv using hpick
  exact ⟨v, hex.mono fun k hk => hv k hk⟩

end RicciFlow.Bamler.Structure
