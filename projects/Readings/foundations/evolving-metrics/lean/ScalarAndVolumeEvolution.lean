/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import VolumeOfRicciFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities

/-! # Scalar curvature, its integral, and the second time derivative of volume -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.ScalarAndVolumeEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar curvature at a fixed point has ordinary time derivative
Laplacian plus twice the squared norm of the covariant Ricci tensor. -/
theorem scalar_hasDerivAt_heat_reaction (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => S.scalar s x)
      (laplacianAt (flowG S) t (S.scalar t) x + 2 * ricciNorm S t x) t := by
  exact (scalar_curvature_evolution S hS ⟨t,ht⟩ x).hasDerivAt (D.regular_mem_nhds ht)
-- End of scalar_hasDerivAt_heat_reaction

/-- The ordinary time derivative in the one fixed coordinate frame at x.
The two Ricci reactions use that frame's actual inverse metric. -/
theorem covariant_ricci_hasDerivAt_heat_reaction (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) (x : M)
    (i j : CoordinateIdx (𝕜 := ℝ) E) :
    let b := coordinateFrameAt (I := I) x
    let inv := coordInv S x
    HasDerivAt (fun s => ricciCompInFrame S b s x i j)
      (coordRoughRic S x (coordNab2Ric S x) t x i j -
       2 * rmRicciContractionCompInFrame S S.base.rm04 inv b t x i j -
       2 * ricciQuadraticCompInFrame S inv b t x i j) t := by
  exact (coordRicciEvolution S hS x ⟨t,ht⟩ i j).hasDerivAt (D.regular_mem_nhds ht)
-- End of covariant_ricci_hasDerivAt_heat_reaction

variable [CompactSpace M]

/-- The precise reaction remaining after the Laplacian integrates to zero on
a compact boundaryless manifold with its evolving Riemannian measure. -/
theorem integrated_scalar_hasDerivAt (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun s => ∫ x, S.scalar s x ∂riemannianVolumeMeasure I M (S.base.metric s))
      (∫ x, 2 * ricciNorm S t x - (S.scalar t x) ^ 2
        ∂riemannianVolumeMeasure I M (S.base.metric t)) t := by
  let g := S.base.metric t
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hR : ContMDiff I 𝓘(ℝ) ∞ (S.scalar t) := metricScalar_smooth g
  let L := ΔG g ⟨S.scalar t,hR⟩
  let F := fun x => 2 * ricciNorm S t x - (S.scalar t x) ^ 2
  have hz : ∫ x, L x ∂μ = 0 := laplacian_integral_eq_zero g hR
  have hL : Integrable L μ := (Δ_g_contMDiff g _).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hn : Continuous (ricciNorm S t) := by
    change Continuous (fun x : M => normSq0S g x 2 (metricRicci g x))
    exact (DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hFcont : Continuous F := (hn.const_mul 2).sub (hR.continuous.pow 2)
  have hF : Integrable F μ := hFcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h := hasDerivAt_riemannianIntegral_of_isSolutionOn S hS D.regular_isOpen Subset.rfl ht
    (scalar_joint S hS)
  apply h.congr_deriv
  calc
    _ = ∫ x, L x + F x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [(scalar_hasDerivAt_heat_reaction S hS ht x).deriv,
        laplacianAt_eq_delta (flowG S) t hR rfl x]
      dsimp only [L,F,g,flowG]
      ring
    _ = _ := by rw [integral_add hL hF, hz, zero_add]
-- End of integrated_scalar_hasDerivAt

/-- Differentiate the volume derivative on the same open set of regular times. -/
theorem volume_derivative_hasDerivAt (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (deriv (fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ))
      (-(∫ x, 2 * ricciNorm S t x - (S.scalar t x) ^ 2
        ∂riemannianVolumeMeasure I M (S.base.metric t))) t := by
  apply (integrated_scalar_hasDerivAt S hS ht).neg.congr_of_eventuallyEq
  filter_upwards [D.regular_isOpen.mem_nhds ht] with s hs
  exact (hasDerivAt_real_volume_of_ricci_flow S hS hs).deriv
-- End of volume_derivative_hasDerivAt

private theorem mean_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (hm : 0 < μ.real univ) {f : α → ℝ} (hf : Integrable f μ)
    {a b : ℝ} (h : ∀ x, f x ∈ Icc a b) :
    (∫ x, f x ∂μ) / μ.real univ ∈ Icc a b := by
  constructor
  · apply (le_div_iff₀ hm).2
    have hi := integral_mono (integrable_const a) hf (fun x => (h x).1)
    simpa only [integral_const, smul_eq_mul, mul_comm] using hi
  · apply (div_le_iff₀ hm).2
    have hi := integral_mono hf (integrable_const b) (fun x => (h x).2)
    simpa only [integral_const, smul_eq_mul, mul_comm] using hi

/-- Slice-wise curvature bounds on a closed nonempty flow give bounds for the
normalized first and second derivatives of its actual Riemannian volume. -/
theorem scaled_volume_derivatives_mem_Icc [Nonempty M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (u : ℝ) {a b c d : ℝ}
    (hR : ∀ x, u * S.scalar t x ∈ Icc a b)
    (hQ : ∀ x, u ^ 2 * ((S.scalar t x) ^ 2 - 2 * ricciNorm S t x) ∈ Icc c d) :
    let V := fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ
    (-(u * deriv V t)) / V t ∈ Icc a b ∧ u ^ 2 * deriv (deriv V) t / V t ∈ Icc c d := by
  let g := S.base.metric t
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hm : 0 < μ.real univ := measureReal_univ_pos
  have hSc : Continuous (S.scalar t) := (metricScalar_smooth g).continuous
  have hn : Continuous (ricciNorm S t) := by
    change Continuous (fun x : M => normSq0S g x 2 (metricRicci g x))
    exact (DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hC := (hSc.pow 2).sub (hn.const_mul 2)
  dsimp only
  rw [(hasDerivAt_real_volume_of_ricci_flow S hS ht).deriv,
    (volume_derivative_hasDerivAt S hS ht).deriv]
  constructor
  · have hi := mean_mem_Icc μ hm ((hSc.const_mul u).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hR
    simpa only [integral_const_mul, mul_neg, neg_neg] using hi
  · have hi := mean_mem_Icc μ hm ((hC.const_mul (u ^ 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hQ
    change (∫ x, u ^ 2 * ((S.scalar t x) ^ 2 - 2 * ricciNorm S t x) ∂μ) /
      μ.real univ ∈ Icc c d at hi
    have hr : (∫ x, (S.scalar t x) ^ 2 - 2 * ricciNorm S t x ∂μ) =
        -(∫ x, 2 * ricciNorm S t x - (S.scalar t x) ^ 2 ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      ring
    simpa only [integral_const_mul, hr, mul_neg] using hi
-- End of scaled_volume_derivatives_mem_Icc

/-- Uniform convergence of the two scaled curvature integrands along regular
slices implies convergence of both scaled volume derivatives. -/
theorem scaled_volume_derivatives_tendsto [Nonempty M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t u : ℕ → ℝ} (ht : ∀ i, t i ∈ D.regular) {A B : ℝ}
    (hu : ∀ ε > 0, ∀ᶠ i in Filter.atTop, ∀ x,
      |u i * S.scalar (t i) x - A| < ε ∧
      |(u i) ^ 2 * ((S.scalar (t i) x) ^ 2 - 2 * ricciNorm S (t i) x) - B| < ε) :
    let V := fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ
    Filter.Tendsto (fun i => -(u i * deriv V (t i)) / V (t i)) Filter.atTop (𝓝 A) ∧
    Filter.Tendsto (fun i => (u i) ^ 2 * deriv (deriv V) (t i) / V (t i)) Filter.atTop (𝓝 B) := by
  let V := fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ
  have h (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in Filter.atTop,
      |-(u i * deriv V (t i)) / V (t i) - A| < ε ∧
      |(u i) ^ 2 * deriv (deriv V) (t i) / V (t i) - B| < ε := by
    filter_upwards [hu (ε / 2) (half_pos hε)] with i hi
    have hs (x : M) := abs_lt.mp (hi x).1
    have hq (x : M) := abs_lt.mp (hi x).2
    obtain ⟨h₁, h₂⟩ := scaled_volume_derivatives_mem_Icc S hS (ht i) (u i)
      (a := A - ε / 2) (b := A + ε / 2) (c := B - ε / 2) (d := B + ε / 2)
      (fun x => ⟨by linarith [(hs x).1], by linarith [(hs x).2]⟩)
      (fun x => ⟨by linarith [(hq x).1], by linarith [(hq x).2]⟩)
    change -(u i * deriv V (t i)) / V (t i) ∈ _ at h₁
    change (u i) ^ 2 * deriv (deriv V) (t i) / V (t i) ∈ _ at h₂
    exact ⟨abs_lt.mpr ⟨by linarith [h₁.1], by linarith [h₁.2]⟩,
      abs_lt.mpr ⟨by linarith [h₂.1], by linarith [h₂.2]⟩⟩
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    simpa only [Real.dist_eq] using (h ε hε).mono (fun _ hi => hi.1)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    simpa only [Real.dist_eq] using (h ε hε).mono (fun _ hi => hi.2)
-- End of scaled_volume_derivatives_tendsto

/-- If the scaled scalar and squared Ricci norm tend uniformly to their round
values and the normalized volume tends to C, the first two volume derivatives
have leading coefficients 3C/2 and 3C/4. -/
theorem volume_derivative_rates_of_round_profile [Nonempty M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T C : ℝ} {t : ℕ → ℝ} (ht : ∀ i, t i ∈ D.regular) (hlt : ∀ i, t i < T)
    (hround : ∀ ε > 0, ∀ᶠ i in Filter.atTop, ∀ x,
      |(T - t i) * S.scalar (t i) x - 3 / 2| < ε ∧
      |(T - t i) ^ 2 * ricciNorm S (t i) x - 3 / 4| < ε)
    (hvol : Filter.Tendsto (fun i =>
      (riemannianVolumeMeasure I M (S.base.metric (t i))).real univ /
        ((T - t i) * Real.sqrt (T - t i))) Filter.atTop (𝓝 C)) :
    let V := fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ
    Filter.Tendsto (fun i => -(deriv V (t i)) / Real.sqrt (T - t i))
      Filter.atTop (𝓝 (3 / 2 * C)) ∧
    Filter.Tendsto (fun i => Real.sqrt (T - t i) * deriv (deriv V) (t i))
      Filter.atTop (𝓝 (3 / 4 * C)) := by
  let u := fun i => T - t i
  let V := fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ
  have hu (i : ℕ) : 0 < u i := sub_pos.mpr (hlt i)
  have hV (i : ℕ) : 0 < V (t i) := by
    let μ := riemannianVolumeMeasure I M (S.base.metric (t i))
    let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
    let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
    exact (measureReal_univ_pos : 0 < μ.real univ)
  have h := scaled_volume_derivatives_tendsto S hS ht (u := u) (A := 3 / 2) (B := 3 / 4)
  have hh := h (by
    intro ε hε
    let δ := min 1 (ε / 8)
    have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
    filter_upwards [hround δ hδ] with i hi
    intro x
    have ⟨hp, hq⟩ := hi x
    let z := u i * S.scalar (t i) x
    change |z - 3 / 2| < δ at hp
    change |(u i) ^ 2 * ricciNorm S (t i) x - 3 / 4| < δ at hq
    have h₁ : δ ≤ 1 := min_le_left _ _
    have h₂ : δ ≤ ε / 8 := min_le_right _ _
    have hz : |z + 3 / 2| ≤ 4 := abs_le.mpr
      ⟨by linarith [(abs_lt.mp hp).1], by linarith [(abs_lt.mp hp).2]⟩
    have hs : |z ^ 2 - 9 / 4| ≤ δ * 4 := by
      rw [show z ^ 2 - 9 / 4 = (z - 3 / 2) * (z + 3 / 2) by ring, abs_mul]
      exact mul_le_mul hp.le hz (abs_nonneg _) hδ.le
    refine ⟨by change |z - 3 / 2| < ε; linarith, ?_⟩
    apply abs_lt.mpr
    have hs' := abs_le.mp hs
    have hq' := abs_lt.mp hq
    dsimp only [z] at hs'
    constructor <;> nlinarith [hs'.1, hs'.2, hq'.1, hq'.2])
  change Filter.Tendsto (fun i => V (t i) / (u i * Real.sqrt (u i))) _ _ at hvol
  constructor
  · apply (hh.1.mul hvol).congr
    intro i
    change (-(u i * deriv V (t i)) / V (t i)) * (V (t i) / (u i * Real.sqrt (u i))) =
      -(deriv V (t i)) / Real.sqrt (u i)
    field_simp [(hu i).ne', (hV i).ne', (Real.sqrt_pos.2 (hu i)).ne']
  · apply (hh.2.mul hvol).congr
    intro i
    change ((u i) ^ 2 * deriv (deriv V) (t i) / V (t i)) *
      (V (t i) / (u i * Real.sqrt (u i))) = Real.sqrt (u i) * deriv (deriv V) (t i)
    field_simp [(hu i).ne', (hV i).ne', (Real.sqrt_pos.2 (hu i)).ne']
    rw [Real.sq_sqrt (hu i).le, mul_comm]
-- End of volume_derivative_rates_of_round_profile


/-- At a regular time with the spatially constant scalar and squared Ricci
norm of a Berger metric, compute both derivatives of total volume. -/
theorem volume_derivatives_of_berger_curvatures [Nonempty M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) {B : ℝ} (hB : 0 < B) (q : ℝ)
    (hR : ∀ x, S.scalar t x = (8 - 2 * q) / B)
    (hn : ∀ x, ricciNorm S t x = ((2 * q) ^ 2 + 2 * (4 - 2 * q) ^ 2) / B ^ 2) :
    let V := fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ
    deriv V t / V t = -((8 - 2 * q) / B) ∧
      deriv (deriv V) t / V t = 4 * q * (8 - 5 * q) / B ^ 2 := by
  let R := (8 - 2 * q) / B
  let K := 4 * q * (8 - 5 * q) / B ^ 2
  have hcurv (x : M) : (S.scalar t x) ^ 2 - 2 * ricciNorm S t x = K := by
    rw [hR x, hn x]
    dsimp only [K]
    field_simp [hB.ne']
    ring
  obtain ⟨hv, hw⟩ := scaled_volume_derivatives_mem_Icc S hS ht 1
    (a := R) (b := R) (c := K) (d := K)
    (fun x => by rw [one_mul, hR x]; exact ⟨le_rfl, le_rfl⟩)
    (fun x => by rw [one_pow, one_mul, hcurv x]; exact ⟨le_rfl, le_rfl⟩)
  have h₁ := le_antisymm hv.2 hv.1
  have h₂ := le_antisymm hw.2 hw.1
  constructor
  · simpa only [one_mul, neg_div, neg_neg] using congrArg Neg.neg h₁
  · simpa only [one_pow, one_mul] using h₂
-- End of volume_derivatives_of_berger_curvatures

end RicciFlow.ScalarAndVolumeEvolution
