/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowStarCoverSmallRadius
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.RegularChartTimeSlab
import RicciFlow.Geometry.Metric.Distance.Neighborhood

/-! # F2: small regular two-sided parabolic balls in the limit (J238)

Bamler II, Definition 9.1 and Definition 9.6 (`ℛ` is a Ricci flow spacetime), for the limit of
Section 9.4. Target: `LimitRegularSmallParabolicBallStatement` (`NashRowStarCoverSmallRadius.lean`).

## Proof

Let `z ∈ ℛ` lie strictly between two limit times. A regular chart `φ` with `z = φ(y, t)` has its
time interval a neighbourhood of `t` in the limit times, hence in `ℝ` (the limit times are an
interval containing a time on each side of `t`), so `(t - ε, t + ε) ⊆ φ.times`. A compact
neighbourhood `K` of `y` contains a ball `B_{g'_t}(y, δ)`, and `|Rm| ≤ C₀` on
`[t - ε/2, t + ε/2] × K` (`RegularChart.exists_curvDerivNorm_le_of_isCompact`). For `ρ` below
`δ`, `s/2`, `ε/4` and `1/(C₀ + 1)`, the chart flow at `(y, t)` has `ChartFlow.Bounds ρ 0` and the
window `[t - ρ², t + ρ²]` lies in the open chart times; `regularClauses_of_bounds` (G2) then gives
both clauses at `r = ρ/2 < s`.

## Main results

* `limitRegularSmallParabolicBall`: F2.
* `nashRowFrequentRadiusSmallLimitCurvature'`: B1-ii♭, unconditionally (over F2).
* `nashRowStarCover'_of_B1iii`: `hstar` over CSR`(n, 3)` and B1-iii.
* `nashRowStarCover'_euclidean_of_spine_B1iii`: Euclidean `hstar` over `hA`, `hDevWA`, B1-iii.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **F2** (`LimitRegularSmallParabolicBallStatement`): every point of the regular part of the
limit strictly between two limit times has arbitrarily small two-sided unscathed parabolic balls
with `|Rm| ≤ r⁻²`. A regular chart through the point, a compact chart ball with a curvature bound
on a time slab, and G2 (`regularClauses_of_bounds`) at `r = ρ/2`. -/
theorem limitRegularSmallParabolicBall : LimitRegularSmallParabolicBallStatement.{u} := by
  intro I P A C W H hS hIn z hz ha hb s hs
  obtain ⟨φ, hφn, ⟨⟨y, ⟨t, htφ⟩⟩, rfl⟩⟩ := hz
  have hφn' : φ.times ∈ 𝓝[(P none).times] t := hφn
  obtain ⟨a, haJ, hat⟩ := ha
  obtain ⟨b, hbJ, htb⟩ := hb
  change a < t at hat
  change t < b at htb
  have hJ : (P none).times ∈ 𝓝 t :=
    mem_of_superset (Icc_mem_nhds hat htb) ((hS.ordConnected_times none).out haJ hbJ)
  have hφt : φ.times ∈ 𝓝 t := by rwa [nhdsWithin_eq_nhds.2 hJ] at hφn'
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hφt
  have hball : ∀ u : ℝ, t - ε < u → u < t + ε → u ∈ Metric.ball t ε := fun u h1 h2 => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have ha1 : t - ε / 2 ∈ φ.times := hεsub (hball _ (by linarith) (by linarith))
  have hb1 : t + ε / 2 ∈ φ.times := hεsub (hball _ (by linarith) (by linarith))
  have : LocallyCompactSpace φ.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds y
  obtain ⟨δ, hδ, hδK⟩ := exists_riemannianBallOf_subset_of_mem_nhds (φ.metric t) y hKn
  obtain ⟨C₀, hC₀, hC⟩ :=
    φ.exists_curvDerivNorm_le_of_isCompact ha1 hb1 (by linarith) hKc
  set ρ : ℝ := min (min (δ / 2) (s / 2)) (min (ε / 4) (1 / (C₀ + 1))) with hρdef
  have hC1 : 0 < C₀ + 1 := by linarith
  have hρ : 0 < ρ := lt_min (lt_min (half_pos hδ) (half_pos hs))
    (lt_min (by linarith) (one_div_pos.2 hC1))
  have hρδ : ρ ≤ δ := ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
  have hρs : ρ ≤ s / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρε : ρ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρC : ρ ≤ 1 / (C₀ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hρC' : ρ * (C₀ + 1) ≤ 1 := (le_div_iff₀ hC1).1 hρC
  have hρ1 : ρ ≤ 1 := hρC.trans ((div_le_one hC1).2 (by linarith))
  have hρ2 : ρ ^ 2 ≤ ε / 4 := by nlinarith
  have hCρ : C₀ ≤ (ρ ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hwin : Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ Icc (t - ε / 2) (t + ε / 2) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hw : Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ φ.openTimes := fun u hu =>
    φ.mem_openTimes_of_mem_nhds (mem_of_superset
      (Metric.isOpen_ball.mem_nhds (hball u (by linarith [hu.1]) (by linarith [hu.2]))) hεsub)
  have hsub : riemannianBallOf (φ.metric t) y ρ ⊆ K :=
    (riemannianBallOf_mono (φ.metric t) y hρδ).trans hδK
  have hcpt : IsCompact (closure (riemannianBallOf (φ.metric t) y ρ)) :=
    hKc.of_isClosed_subset isClosed_closure (closure_minimal hsub hKc.isClosed)
  have hcurv : ∀ u ∈ Icc (t - ρ ^ 2) (t + ρ ^ 2), ∀ w ∈ riemannianBallOf (φ.metric t) y ρ,
      curvDerivNorm 0 (φ.metric u) w ≤ (ρ ^ 2)⁻¹ := fun u hu w hw' =>
    (hC u (hwin hu) w (hsub hw')).trans hCρ
  have hbd : (φ.toChartFlow y t).Bounds ρ 0 :=
    ⟨φ.isRicciFlowOn.mono (hw.trans φ.openTimes_subset), hcpt, hcurv,
      by rw [ENNReal.ofReal_zero]; exact zero_le⟩
  obtain ⟨-, hun, hcurv, -⟩ := regularClauses_of_bounds hS.ordConnected_times hIn
    hS.regularPartsCompatible' φ y htφ hρ hbd hw
  exact ⟨ρ / 2, half_pos hρ, by linarith, hun, hcurv⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **B1-ii♭** (`NashRowFrequentRadiusSmallLimitCurvatureStatement'`), from F2. -/
theorem nashRowFrequentRadiusSmallLimitCurvature' :
    NashRowFrequentRadiusSmallLimitCurvatureStatement'.{u} E :=
  nashRowFrequentRadiusSmallLimitCurvature'_of_F2 limitRegularSmallParabolicBall

/-- **`hstar` over CSR`(n, 3)` and B1-iii** (F2 proved). -/
theorem nashRowStarCover'_of_B1iii
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3)
    (hiii : NashRowLimitCurvatureRadiusFloorStatement'.{u} E) :
    NashRowStarCoverStatement'.{u} E :=
  nashRowStarCover'_of_F2 hcsr limitRegularSmallParabolicBall hiii

/-- **`hstar` (`E = ℝⁿ`, every `n`) over the spine leaves A, `hDevWA` and B1-iii** (B1-ii♭
proved). -/
theorem nashRowStarCover'_euclidean_of_spine_B1iii
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hiii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowLimitCurvatureRadiusFloorStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)) :=
  nashRowStarCover'_euclidean_of_B1iii hA hDevWA
    (fun n _ => nashRowFrequentRadiusSmallLimitCurvature' (EuclideanSpace ℝ (Fin n))) hiii

end RicciFlow.Bamler.Structure
