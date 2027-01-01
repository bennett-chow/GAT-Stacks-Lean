/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import DifferentialGeometry.Geometry.Metric.Coordinates.QuadraticBounds
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Local metric fields from covariant chart data

Reconstruct the actual tangent vector from its covariant chart components using
its inverse Gram matrix. On a precompact chart domain, geometry alone controls
the weighted metric energy of arbitrary coordinate L² tuples.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff ENNReal Matrix

namespace DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Eucl" => EuclideanSpace ℝ Idx

/-- The tangent vector with specified covariant chart components. -/
def chartMetricVector (g : SmoothRiemannianMetric I M) (α x : M) (b : Idx → ℝ) :
    TangentSpace I x :=
  ∑ i, (chartInvGramMatrix g α x *ᵥ b) i • chartBasisVecFiber (I := I) α i x

/-- The inverse Gram reconstruction has the prescribed pairings with the chart frame. -/
theorem chartMetricVector_pairing (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (b : Idx → ℝ) (i : Idx) :
    g.inner x (chartMetricVector g α x b) (chartBasisVecFiber (I := I) α i x) = b i := by
  classical
  rw [g.symm]
  calc
    g.inner x (chartBasisVecFiber (I := I) α i x) (chartMetricVector g α x b) =
        (chartGramMatrix g α x *ᵥ (chartInvGramMatrix g α x *ᵥ b)) i := by
      simp only [chartMetricVector, map_sum, map_smul, smul_eq_mul, Matrix.mulVec,
        dotProduct, chartGramMatrix_apply]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = b i := by
      rw [Matrix.mulVec_mulVec, chartGramMatrix_mul_chartInvGramMatrix g α hx,
        Matrix.one_mulVec]

/-- Metric pairing is exactly the inverse-Gram bilinear form, with coefficient one. -/
theorem chartMetricVector_inner (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (b d : Idx → ℝ) :
    g.inner x (chartMetricVector g α x b) (chartMetricVector g α x d) =
      b ⬝ᵥ (chartInvGramMatrix g α x *ᵥ d) := by
  classical
  conv_lhs => rhs; unfold chartMetricVector
  simp only [map_sum, map_smul, smul_eq_mul, chartMetricVector_pairing g α hx,
    dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma chartMetricVector_sub (g : SmoothRiemannianMetric I M) (α x : M)
    (b d : Idx → ℝ) :
    chartMetricVector g α x (b - d) = chartMetricVector g α x b - chartMetricVector g α x d := by
  simp only [chartMetricVector, Matrix.mulVec_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma inverse_energy_le (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ z : Idx → ℝ, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (chartGramMatrix g α x *ᵥ z))
    (b : Idx → ℝ) :
    g.inner x (chartMetricVector g α x b) (chartMetricVector g α x b) ≤
      (b ⬝ᵥ b) / c := by
  classical
  let z := chartInvGramMatrix g α x *ᵥ b
  have hAz : chartGramMatrix g α x *ᵥ z = b := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, chartGramMatrix_mul_chartInvGramMatrix g α hx,
      Matrix.one_mulVec]
  have hl := hlower z
  rw [hAz] at hl
  have hCS : (z ⬝ᵥ b) ^ 2 ≤ (z ⬝ᵥ z) * (b ⬝ᵥ b) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z b
  have hzz : 0 ≤ z ⬝ᵥ z := by
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
  have hzb : 0 ≤ z ⬝ᵥ b := le_trans (mul_nonneg hc.le hzz) hl
  rw [chartMetricVector_inner g α hx, dotProduct_comm b]
  change z ⬝ᵥ b ≤ (b ⬝ᵥ b) / c
  apply (le_div_iff₀ hc).mpr
  by_cases hz : z ⬝ᵥ z = 0
  · have he : z ⬝ᵥ b = 0 := by
      rw [hz, zero_mul] at hCS
      nlinarith only [hCS, hzb]
    rw [he, zero_mul]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (b i))
  · have hzpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne hzz (Ne.symm hz)
    have hm := mul_le_mul_of_nonneg_right hl hzb
    have hfinal : (z ⬝ᵥ z) * ((z ⬝ᵥ b) * c) ≤ (z ⬝ᵥ z) * (b ⬝ᵥ b) := by
      nlinarith
    exact (mul_le_mul_iff_right₀ hzpos).mp hfinal

omit [IsManifold I ∞ M] in
private lemma chart_inverse_target (α : M) {O : Set Eucl}
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) {y : Eucl}
    (hy : y ∈ closure O) :
    (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
  obtain ⟨z, hz, rfl⟩ := hOs hy
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz

omit [IsManifold I ∞ M] in
private lemma chart_inverse_source (α : M) {O : Set Eucl}
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) {y : Eucl}
    (hy : y ∈ closure O) :
    (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ (chartAt H α).source := by
  simpa only [extChartAt_source_eq_chartAt_source] using
    (extChartAt I α).map_target (chart_inverse_target α hOs hy)

private lemma chart_density_continuous (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ContinuousOn (fun y => chartDensity g α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) (closure O) :=
  (Chart.chartDensity_symm_continuousOn_target g α).comp
    (toEuclidean (E := E)).symm.continuous.continuousOn
    (fun _ hy => chart_inverse_target α hOs hy)

private lemma chart_inverse_continuous (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) (i j : Idx) :
    ContinuousOn (fun y => chartInvGramMatrix g α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) i j) (closure O) := by
  apply (chartInvGramMatrix_entry_contMDiffOn g α i j).continuousOn.comp
    ((continuousOn_extChartAt_symm (I := I) α).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn
      (fun _ hy => chart_inverse_target α hOs hy))
  exact fun _ hy => chart_inverse_source α hOs hy

private lemma exists_chart_metric_constants
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hOc : IsCompact (closure O)) (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ jMax c : ℝ, 0 < jMax ∧ 0 < c ∧
      (∀ y ∈ closure O, 0 < chartDensity g α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ∧
        chartDensity g α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ≤ jMax) ∧
      ∀ y ∈ closure O, ∀ z : Idx → ℝ, c * (z ⬝ᵥ z) ≤
        z ⬝ᵥ (chartGramMatrix g α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *ᵥ z) := by
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have hκ : ContinuousOn κ (closure O) :=
    (continuousOn_extChartAt_symm (I := I) α).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn
      (fun _ hy => chart_inverse_target α hOs hy)
  obtain ⟨c, hc, hcl⟩ := exists_pos_mul_dotProduct_le_chartGramMatrix g α
    (hOc.image_of_continuousOn hκ) (by
      rintro x ⟨y, hy, rfl⟩
      exact chart_inverse_source α hOs hy)
  obtain ⟨B, hB⟩ := hOc.bddAbove_image (chart_density_continuous g α hOs)
  refine ⟨max 1 B, c, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hc, ?_, ?_⟩
  · intro y hy
    exact ⟨Chart.chartDensity_pos_on_target g α (chart_inverse_target α hOs hy),
      (hB ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
  · intro y hy z
    exact hcl (κ y) ⟨y, hy, rfl⟩ z

private lemma chart_coeff_measurable (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {b : Idx → Eucl → ℝ} (hb : ∀ i, AEStronglyMeasurable (b i) (volume.restrict O))
    (i : Idx) :
    AEStronglyMeasurable (fun y => (chartInvGramMatrix g α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *ᵥ (fun j => b j y)) i)
      (volume.restrict O) := by
  exact Finset.univ.aestronglyMeasurable_fun_sum (fun j _ =>
    (((chart_inverse_continuous g α hOs i j).mono subset_closure).aestronglyMeasurable
      hO.measurableSet).mul (hb j))

private lemma chart_pair_measurable (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {b d : Idx → Eucl → ℝ} (hb : ∀ i, AEStronglyMeasurable (b i) (volume.restrict O))
    (hd : ∀ i, AEStronglyMeasurable (d i) (volume.restrict O)) :
    AEStronglyMeasurable (fun y =>
      let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
      g.inner x (chartMetricVector g α x (fun i => b i y))
        (chartMetricVector g α x (fun i => d i y))) (volume.restrict O) := by
  refine (Finset.univ.aestronglyMeasurable_fun_sum (fun i _ =>
    (hb i).mul (chart_coeff_measurable g α hO hOs hd i))).congr ?_
  filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
  exact (chartMetricVector_inner g α (chart_inverse_source α hOs (subset_closure hy)) _ _).symm

private lemma chart_energy_integrable_bound (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {jMax c : ℝ} (hc : 0 < c)
    (hJ : ∀ y ∈ O, 0 ≤ chartDensity g α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ∧
      chartDensity g α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ≤ jMax)
    (hA : ∀ y ∈ O, ∀ z : Idx → ℝ, c * (z ⬝ᵥ z) ≤
      z ⬝ᵥ (chartGramMatrix g α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *ᵥ z))
    (b : Idx → Eucl → ℝ) (hb : ∀ i, MemLp (b i) 2 (volume.restrict O)) :
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let q := fun y => g.inner (κ y) (chartMetricVector g α (κ y) (fun i => b i y))
      (chartMetricVector g α (κ y) (fun i => b i y)) * chartDensity g α (κ y)
    Integrable q (volume.restrict O) ∧
      (∫ y, q y ∂volume.restrict O) ≤ (jMax / c) * ∑ i, ∫ y, (b i y) ^ 2 ∂volume.restrict O := by
  dsimp only
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let q := fun y => g.inner (κ y) (chartMetricVector g α (κ y) (fun i => b i y))
    (chartMetricVector g α (κ y) (fun i => b i y)) * chartDensity g α (κ y)
  have hmeas : AEStronglyMeasurable q (volume.restrict O) :=
    (chart_pair_measurable g α hO hOs (fun i => (hb i).aestronglyMeasurable)
      (fun i => (hb i).aestronglyMeasurable)).mul
      (((chart_density_continuous g α hOs).mono subset_closure).aestronglyMeasurable
        hO.measurableSet)
  have hint : Integrable (fun y => (jMax / c) * ∑ i, (b i y) ^ 2) (volume.restrict O) :=
    (integrable_finsetSum _ (fun i _ => (hb i).integrable_sq)).const_mul _
  have hbound : ∀ᵐ y ∂volume.restrict O, 0 ≤ q y ∧ q y ≤ (jMax / c) * ∑ i, (b i y) ^ 2 := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    have hnon : 0 ≤ g.inner (κ y) (chartMetricVector g α (κ y) (fun i => b i y))
        (chartMetricVector g α (κ y) (fun i => b i y)) := by
      by_cases hz : chartMetricVector g α (κ y) (fun i => b i y) = 0
      · simp only [hz, map_zero, le_refl]
      · exact (g.pos _ _ hz).le
    refine ⟨mul_nonneg hnon (hJ y hy).1, ?_⟩
    have hl := inverse_energy_le g α (chart_inverse_source α hOs (subset_closure hy)) hc
      (hA y hy) (fun i => b i y)
    have hsum : 0 ≤ ∑ i, (b i y) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    calc
      q y ≤ ((∑ i, (b i y) ^ 2) / c) * chartDensity g α (κ y) := by
        apply mul_le_mul_of_nonneg_right _ (hJ y hy).1
        simpa only [dotProduct, ← sq] using hl
      _ ≤ ((∑ i, (b i y) ^ 2) / c) * jMax :=
        mul_le_mul_of_nonneg_left (hJ y hy).2 (div_nonneg hsum hc.le)
      _ = (jMax / c) * ∑ i, (b i y) ^ 2 := by ring
  have hqi : Integrable q (volume.restrict O) := hint.mono_nonneg hmeas
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  refine ⟨hqi, ?_⟩
  calc
    (∫ y, q y ∂volume.restrict O) ≤ ∫ y, (jMax / c) * ∑ i, (b i y) ^ 2 ∂volume.restrict O :=
      integral_mono_ae hqi hint (hbound.mono fun _ h => h.2)
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hb i).integrable_sq)]

omit [Module.Finite ℝ E] in
private lemma metric_pair_abs_le (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    |g.inner x v w| ≤ (g.inner x v v + g.inner x w w) / 2 := by
  have hp := metric_inner_self_nonneg g x (v + w)
  have hm := metric_inner_self_nonneg g x (v - w)
  simp only [map_add, map_sub, add_apply, sub_apply, g.symm x w v] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma chart_cross_integrable (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {b d : Idx → Eucl → ℝ} (hb : ∀ i, AEStronglyMeasurable (b i) (volume.restrict O))
    (hd : ∀ i, AEStronglyMeasurable (d i) (volume.restrict O))
    (hbi : Integrable (fun y =>
      let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
      g.inner x (chartMetricVector g α x (fun i => b i y))
        (chartMetricVector g α x (fun i => b i y)) * chartDensity g α x) (volume.restrict O))
    (hdi : Integrable (fun y =>
      let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
      g.inner x (chartMetricVector g α x (fun i => d i y))
        (chartMetricVector g α x (fun i => d i y)) * chartDensity g α x) (volume.restrict O)) :
    Integrable (fun y =>
      let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
      g.inner x (chartMetricVector g α x (fun i => b i y))
        (chartMetricVector g α x (fun i => d i y)) * chartDensity g α x) (volume.restrict O) := by
  refine ((hbi.add hdi).div_const 2).mono'
    ((chart_pair_measurable g α hO hOs hb hd).mul
      (((chart_density_continuous g α hOs).mono subset_closure).aestronglyMeasurable
        hO.measurableSet)) ?_
  filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
  have hj := (Chart.chartDensity_pos_on_target g α
    (chart_inverse_target α hOs (subset_closure hy))).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hj]
  exact (mul_le_mul_of_nonneg_right (metric_pair_abs_le g _ _ _) hj).trans_eq
    (by simp only [Pi.add_apply]; ring)

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma integral_sq_Lp {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} (b : Lp ℝ 2 μ) :
    (∫ y, (b y) ^ 2 ∂μ) = ‖b‖ ^ 2 := by
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, ← sq] using
    (real_inner_self_eq_norm_sq b)

/-- On a fixed precompact chart domain, geometry alone controls arbitrary covariant
L² data. Reconstruction uses the actual inverse Gram matrix, and all energies
use the actual chart density. No global weak-gradient conclusion is asserted. -/
theorem exists_chartMetricVector_L2_bounds
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let J := fun y : Eucl => chartDensity g α (κ y)
    let A := fun y : Eucl => chartGramMatrix g α (κ y)
    let B := fun y : Eucl => chartInvGramMatrix g α (κ y)
    let μO : Measure Eucl := volume.restrict O
    let V := fun (b : Idx → Eucl → ℝ) (y : Eucl) =>
      chartMetricVector g α (κ y) (fun j => b j y)
    ∃ jMax c : ℝ, 0 < jMax ∧ 0 < c ∧
      (∀ y ∈ closure O, 0 < J y ∧ J y ≤ jMax) ∧
      (∀ y ∈ closure O, ∀ z : Idx → ℝ, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A y *ᵥ z)) ∧
      ∀ β γ : Idx → Lp ℝ 2 μO,
      let b : Idx → Eucl → ℝ := fun i => β i
      let d : Idx → Eucl → ℝ := fun i => γ i
      (∀ i, AEStronglyMeasurable (fun y => (B y *ᵥ (fun j => b j y)) i) μO) ∧
      (∀ i, (fun y => g.inner (κ y) (V b y) (chartBasisVecFiber (I := I) α i (κ y)))
        =ᵐ[μO] b i) ∧
      AEStronglyMeasurable (fun y => g.inner (κ y) (V b y) (V d y)) μO ∧
      ((fun y => g.inner (κ y) (V b y) (V d y))
        =ᵐ[μO] (fun y => (fun i => b i y) ⬝ᵥ (B y *ᵥ (fun i => d i y)))) ∧
      Integrable (fun y => g.inner (κ y) (V b y) (V d y) * J y) μO ∧
      (∫ y, g.inner (κ y) (V b y) (V d y) * J y ∂μO) =
        ∫ y, ((fun i => b i y) ⬝ᵥ (B y *ᵥ (fun i => d i y))) * J y ∂μO ∧
      (∫ y, g.inner (κ y) (V b y) (V b y) * J y ∂μO) ≤
        (jMax / c) * ∑ i, ‖β i‖ ^ 2 ∧
      Integrable (fun y => g.inner (κ y) (V b y - V d y) (V b y - V d y) * J y) μO ∧
      (∫ y, g.inner (κ y) (V b y - V d y) (V b y - V d y) * J y ∂μO) ≤
        (jMax / c) * ∑ i, ‖β i - γ i‖ ^ 2 ∧
      ∀ b' : Idx → Eucl → ℝ, (∀ i, b' i =ᵐ[μO] b i) →
        (fun y => (V b' y : E)) =ᵐ[μO] (fun y => (V b y : E)) := by
  dsimp only
  obtain ⟨jMax, c, hjMax, hc, hJ, hA⟩ := exists_chart_metric_constants g α hOc hOs
  refine ⟨jMax, c, hjMax, hc, hJ, hA, ?_⟩
  intro β γ
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let b : Idx → Eucl → ℝ := fun i => β i
  let d : Idx → Eucl → ℝ := fun i => γ i
  have hJO : ∀ y ∈ O, 0 ≤ chartDensity g α (κ y) ∧ chartDensity g α (κ y) ≤ jMax :=
    fun y hy => ⟨(hJ y (subset_closure hy)).1.le, (hJ y (subset_closure hy)).2⟩
  have hAO := fun y (hy : y ∈ O) => hA y (subset_closure hy)
  have hb : ∀ i, MemLp (b i) 2 (volume.restrict O) := fun i => Lp.memLp (β i)
  have hd : ∀ i, MemLp (d i) 2 (volume.restrict O) := fun i => Lp.memLp (γ i)
  have hbe := chart_energy_integrable_bound g α hO hOs hc hJO hAO b hb
  have hde := chart_energy_integrable_bound g α hO hOs hc hJO hAO d hd
  have hse := chart_energy_integrable_bound g α hO hOs hc hJO hAO
    (fun i y => b i y - d i y) (fun i => (hb i).sub (hd i))
  have hsubnorm (i : Idx) :
      (∫ y, (b i y - d i y) ^ 2 ∂volume.restrict O) = ‖β i - γ i‖ ^ 2 := by
    calc
      _ = ∫ y, ((β i - γ i) y) ^ 2 ∂volume.restrict O := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (β i) (γ i)] with y hy
        exact congrArg (fun t : ℝ => t ^ 2) hy.symm
      _ = _ := integral_sq_Lp _
  have hsub (y : Eucl) : chartMetricVector g α (κ y) (fun i => b i y - d i y) =
      chartMetricVector g α (κ y) (fun i => b i y) -
        chartMetricVector g α (κ y) (fun i => d i y) :=
    chartMetricVector_sub g α (κ y) (fun i => b i y) (fun i => d i y)
  dsimp only [κ] at hsub
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact chart_coeff_measurable g α hO hOs (fun i => (hb i).aestronglyMeasurable)
  · intro i
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact chartMetricVector_pairing g α (chart_inverse_source α hOs (subset_closure hy)) _ i
  · exact chart_pair_measurable g α hO hOs (fun i => (hb i).aestronglyMeasurable)
      (fun i => (hd i).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact chartMetricVector_inner g α (chart_inverse_source α hOs (subset_closure hy)) _ _
  · exact chart_cross_integrable g α hO hOs (fun i => (hb i).aestronglyMeasurable)
      (fun i => (hd i).aestronglyMeasurable) hbe.1 hde.1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    rw [chartMetricVector_inner g α (chart_inverse_source α hOs (subset_closure hy))]
  · simpa only [b, integral_sq_Lp] using hbe.2
  · simpa only [hsub] using hse.1
  · simpa only [hsub, hsubnorm] using hse.2
  · intro b' hb'
    filter_upwards [ae_all_iff.mpr hb'] with y hy
    exact congrArg (chartMetricVector g α (κ y)) (funext (fun i => hy i))

end DifferentialGeometry.Tensor.Coordinates
