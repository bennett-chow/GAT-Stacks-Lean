/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.PoissonTestFunctional
import RicciFlow.Analysis.Elliptic.AsymptoticPoissonEnergy
import RicciFlow.Analysis.Sobolev.SupportedCheegerRecovery
import RicciFlow.Analysis.Sobolev.AsymptoticSlopeL2
import Mathlib.MeasureTheory.Measure.FiniteMeasure


/-! Finite Cheeger-energy Dirichlet tests for source Poisson forcing. Actual
fixed-support recovery passes the compact Lipschitz test estimates to canonical
energy, with the half-energy factor two explicit. This is not a Mosco theorem. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace
namespace RicciFlow.Analysis.Elliptic

private theorem norm_toLp_sq_integral
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ y, f y ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy, Real.inner_apply, pow_two]

private theorem integral_limits_of_preEnergy_recovery
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : FiniteMeasure Y) (v : Lp ℝ 2 (ν : Measure Y))
    (hv : cheegerEnergy (ν : Measure Y) v ≠ (⊤ : ℝ≥0∞))
    (f : ℕ → Y →ᵇ ℝ) (K : ℕ → ℝ≥0) (hK : ∀ j, LipschitzWith (K j) (f j))
    (hf : ∀ j, MemLp (f j) 2 (ν : Measure Y))
    (hlim : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 v))
    (hE : Tendsto (fun j => lipschitzPreEnergy (ν : Measure Y) (f j))
      atTop (𝓝 (cheegerEnergy (ν : Measure Y) v)))
    : Tendsto (fun j => ∫ y, f j y ∂(ν : Measure Y)) atTop
        (𝓝 (∫ y, v y ∂(ν : Measure Y))) ∧
      Tendsto (fun j => ∫ y, (asymptoticLipschitz (f j) y).toReal ^ 2 ∂(ν : Measure Y))
        atTop (𝓝 (2 * (cheegerEnergy (ν : Measure Y) v).toReal)) := by
  let one : Lp ℝ 2 (ν : Measure Y) :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)
  have hinner (w : Lp ℝ 2 (ν : Measure Y)) : inner ℝ one w = ∫ y, w y ∂(ν : Measure Y) := by
    simpa only [one, Measure.restrict_univ, Real.inner_apply, one_mul] using
      L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ MeasurableSet.univ
        (measure_ne_top (ν : Measure Y) univ) (1 : ℝ) w
  have hinnerf (j : ℕ) : inner ℝ one ((hf j).toLp (f j)) = ∫ y, f j y ∂(ν : Measure Y) :=
    (hinner _).trans (integral_congr_ae (hf j).coeFn_toLp)
  have hmean : Tendsto (fun j => ∫ y, f j y ∂(ν : Measure Y)) atTop
      (𝓝 (∫ y, v y ∂(ν : Measure Y))) := by
    have hh : Tendsto (fun j => inner ℝ one ((hf j).toLp (f j))) atTop
        (𝓝 (inner ℝ one v)) := tendsto_const_nhds.inner hlim
    simpa only [hinnerf, hinner] using hh
  have hsm (j : ℕ) : MemLp (fun y => (asymptoticLipschitz (f j) y).toReal) 2
      (ν : Measure Y) := by
    apply MemLp.of_bound (measurable_asymptoticLipschitz (f j)).ennreal_toReal.aestronglyMeasurable
      (K j : ℝ)
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono
      ENNReal.coe_ne_top (asymptoticLipschitz_le (hK j) y)
  have hraw (j : ℕ) : (∫ y, (asymptoticLipschitz (f j) y).toReal ^ 2 ∂(ν : Measure Y)) =
      2 * (lipschitzPreEnergy (ν : Measure Y) (f j)).toReal := by
    rw [lipschitzPreEnergy_eq_half_norm_slope_toLp_sq (hK j) (hsm j),
      norm_toLp_sq_integral, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    ring
  have hrawlim : Tendsto
      (fun j => ∫ y, (asymptoticLipschitz (f j) y).toReal ^ 2 ∂(ν : Measure Y)) atTop
      (𝓝 (2 * (cheegerEnergy (ν : Measure Y) v).toReal)) := by
    simp_rw [hraw]
    exact ((ENNReal.tendsto_toReal hv).comp hE).const_mul 2
  exact ⟨hmean, hrawlim⟩

private theorem forcing_bound_of_preEnergy_recovery
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : FiniteMeasure Y) (v : Lp ℝ 2 (ν : Measure Y))
    (hv : cheegerEnergy (ν : Measure Y) v ≠ (⊤ : ℝ≥0∞))
    (f : ℕ → Y →ᵇ ℝ) (K : ℕ → ℝ≥0) (hK : ∀ j, LipschitzWith (K j) (f j))
    (hf : ∀ j, MemLp (f j) 2 (ν : Measure Y))
    (hlim : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 v))
    (hE : Tendsto (fun j => lipschitzPreEnergy (ν : Measure Y) (f j))
      atTop (𝓝 (cheegerEnergy (ν : Measure Y) v)))
    (c C : ℝ)
    (hbound : ∀ j, (c * ∫ y, f j y ∂(ν : Measure Y)) ^ 2 ≤
      C * ∫ y, (asymptoticLipschitz (f j) y).toReal ^ 2 ∂(ν : Measure Y)) :
    (c * ∫ y, v y ∂(ν : Measure Y)) ^ 2 ≤
      2 * C * (cheegerEnergy (ν : Measure Y) v).toReal := by
  obtain ⟨hmean, hrawlim⟩ := integral_limits_of_preEnergy_recovery ν v hv f K hK hf hlim hE
  have hh := le_of_tendsto_of_tendsto ((hmean.const_mul c).pow 2)
    (hrawlim.const_mul C) (Eventually.of_forall hbound)
  convert hh using 1
  ring

private theorem forcing_lower_bound_of_preEnergy_recovery
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : FiniteMeasure Y) (v : Lp ℝ 2 (ν : Measure Y))
    (hv : cheegerEnergy (ν : Measure Y) v ≠ (⊤ : ℝ≥0∞))
    (f : ℕ → Y →ᵇ ℝ) (K : ℕ → ℝ≥0) (hK : ∀ j, LipschitzWith (K j) (f j))
    (hf : ∀ j, MemLp (f j) 2 (ν : Measure Y))
    (hlim : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 v))
    (hE : Tendsto (fun j => lipschitzPreEnergy (ν : Measure Y) (f j))
      atTop (𝓝 (cheegerEnergy (ν : Measure Y) v)))
    (c : ℝ) (A : ℝ≥0∞)
    (hpos : 0 < (cheegerEnergy (ν : Measure Y) v).toReal)
    (hbound : ∀ j, 0 < ∫ y, (asymptoticLipschitz (f j) y).toReal ^ 2 ∂(ν : Measure Y) →
      ENNReal.ofReal ((c * ∫ y, f j y ∂(ν : Measure Y)) ^ 2 /
        (∫ y, (asymptoticLipschitz (f j) y).toReal ^ 2 ∂(ν : Measure Y))) ≤ A) :
    ENNReal.ofReal ((c * ∫ y, v y ∂(ν : Measure Y)) ^ 2 /
      (2 * (cheegerEnergy (ν : Measure Y) v).toReal)) ≤ A := by
  obtain ⟨hmean, hrawlim⟩ := integral_limits_of_preEnergy_recovery ν v hv f K hK hf hlim hE
  have hden : 0 < 2 * (cheegerEnergy (ν : Measure Y) v).toReal := by positivity
  have hratio := ENNReal.tendsto_ofReal (((hmean.const_mul c).pow 2).div hrawlim hden.ne')
  apply le_of_tendsto hratio
  filter_upwards [hrawlim.eventually (Ioi_mem_nhds hden)] with j hj
  exact hbound j hj

end RicciFlow.Analysis.Elliptic

open Bundle Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Analysis.Estimates
open Metric
open scoped NNReal ENNReal BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The limiting Poisson forcing extends to every finite Cheeger-energy test
class supported almost everywhere in a strictly smaller ball. The exact factor
two reflects the half-energy convention; zero test energy is allowed. -/
theorem poisson_dirichlet_forcing_sq_le_uniform_energy_mul_cheegerEnergy
    (M : ℕ → Type*) [∀ n, MetricSpace (M n)] [∀ n, ProperSpace (M n)]
    [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n))
    (hmetric : ∀ n (x y : M n), edist x y = riemannianEDistOf (g n) x y)
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {a R : ℝ} (hR : 0 < R) (haR : a < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, Metric.closedBall (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, mem_closedBall_self hR.le⟩ = z)
    (hdist : ∀ n (x y : Metric.closedBall (o n) R),
      |dist (F n x) (F n y) - dist (x : M n) y| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (Metric.ball (o n) R))
    (c : ℕ → ℝ) {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hΔ : ∀ n x, x ∈ Metric.ball (o n) R →
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n)
    :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, FiniteMeasure (Metric.closedBall (o n) R)) (d : ℕ → ℝ≥0),
    (∀ n, (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val =
      d n • (riemannianVolumeMeasure I (M n) (g n)).restrict (Metric.ball (o n) R)) →
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    (∀ n, Integrable (fun x : Metric.closedBall (o n) R =>
      normGradSqFun (g n) (u n) x) (σ n : Measure _)) →
    ∀ (v : Lp ℝ 2 (ν : Measure Y)),
    cheegerEnergy (ν : Measure Y) v ≠ (⊤ : ℝ≥0∞) →
    (∀ᵐ y ∂(ν : Measure Y), y ∉ Metric.closedBall z a → v y = 0) →
    ∀ C : ℝ, (∀ᶠ n in atTop,
      (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x
        ∂(σ n : Measure _)) ≤ C) →
    (cLim * ∫ y, v y ∂(ν : Measure Y)) ^ 2 ≤
      2 * C * (cheegerEnergy (ν : Measure Y) v).toReal := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ d hσ hFm ν hweak hEi v hv hsupp C hbound
  let b := (a + R) / 2
  have hab : a < b := by dsimp only [b]; linarith
  have hbR : b < R := by dsimp only [b]; linarith
  obtain ⟨f, K, hK, _hfc, hfs, hf, hlim, hE⟩ :=
    exists_cheegerEnergy_recovery_supported_closedBall z v hv hab hsupp
  apply forcing_bound_of_preEnergy_recovery ν v hv f K hK hf hlim hE cLim C
  intro j
  exact poisson_test_forcing_sq_le_uniform_energy_mul_asymptoticSlope_energy
    M g hmetric o z hR
    (show b < (2 * b + R) / 3 by linarith)
    (show (2 * b + R) / 3 < (b + 2 * R) / 3 by linarith)
    (show (b + 2 * R) / 3 < R by linarith)
    δ hδ hδlim F hbase hdist hdense u hu c hc hΔ
    (f j) (hK j) (hfs j) σ d hσ hFm ν hweak hEi C hbound

end RicciFlow.Analysis.Elliptic

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Analysis.Estimates
open Metric
open scoped NNReal ENNReal BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A finite-energy Dirichlet test bounds the lower limit of actual source
Poisson energies by its forcing-to-energy ratio. This tests canonical limit
energy but does not assert a Mosco lower bound for arbitrary scalar limits. -/
theorem poisson_dirichlet_forcing_sq_div_cheegerEnergy_le_liminf
    (M : ℕ → Type*) [∀ n, MetricSpace (M n)] [∀ n, ProperSpace (M n)]
    [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n))
    (hmetric : ∀ n (x y : M n), edist x y = riemannianEDistOf (g n) x y)
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {a R : ℝ} (hR : 0 < R) (haR : a < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, Metric.closedBall (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, mem_closedBall_self hR.le⟩ = z)
    (hdist : ∀ n (x y : Metric.closedBall (o n) R),
      |dist (F n x) (F n y) - dist (x : M n) y| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (Metric.ball (o n) R))
    (c : ℕ → ℝ) {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hΔ : ∀ n x, x ∈ Metric.ball (o n) R →
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n)
    :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, FiniteMeasure (Metric.closedBall (o n) R)) (d : ℕ → ℝ≥0),
    (∀ n, (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val =
      d n • (riemannianVolumeMeasure I (M n) (g n)).restrict (Metric.ball (o n) R)) →
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    (∀ n, Integrable (fun x : Metric.closedBall (o n) R =>
      normGradSqFun (g n) (u n) x) (σ n : Measure _)) →
    ∀ (v : Lp ℝ 2 (ν : Measure Y)),
    cheegerEnergy (ν : Measure Y) v ≠ (⊤ : ℝ≥0∞) →
    (∀ᵐ y ∂(ν : Measure Y), y ∉ Metric.closedBall z a → v y = 0) →
    0 < (cheegerEnergy (ν : Measure Y) v).toReal →
    ENNReal.ofReal ((cLim * ∫ y, v y ∂(ν : Measure Y)) ^ 2 /
      (2 * (cheegerEnergy (ν : Measure Y) v).toReal)) ≤
      Filter.liminf (fun n => ENNReal.ofReal
        (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x
          ∂(σ n : Measure _))) atTop := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ d hσ hFm ν hweak hEi v hv hsupp hpos
  let b := (a + R) / 2
  have hab : a < b := by dsimp only [b]; linarith
  have hbR : b < R := by dsimp only [b]; linarith
  obtain ⟨f, K, hK, _hfc, hfs, hf, hlim, hE⟩ :=
    exists_cheegerEnergy_recovery_supported_closedBall z v hv hab hsupp
  apply forcing_lower_bound_of_preEnergy_recovery ν v hv f K hK hf hlim hE cLim _ hpos
  intro j hj
  exact poisson_forcing_sq_div_asymptoticSlope_energy_le_liminf
    M g hmetric o z hR
    (show b < (2 * b + R) / 3 by linarith)
    (show (2 * b + R) / 3 < (b + 2 * R) / 3 by linarith)
    (show (b + 2 * R) / 3 < R by linarith)
    δ hδ hδlim F hbase hdist hdense u hu c hc hΔ
    (f j) (hK j) (hfs j) σ d hσ hFm ν hweak hEi hj

end RicciFlow.Analysis.Elliptic
