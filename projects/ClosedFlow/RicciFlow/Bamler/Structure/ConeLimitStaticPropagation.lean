/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitProperShells
import RicciFlow.Bamler.Structure.AlmostStaticIntegral
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic

/-! # Propagation of almost staticity to re-pointed rows

Bamler III, arXiv:2009.03243v2, proof of `Thm_limit_from_almost_cone`, the Claim.
For the conjugate kernel `ν` based at `(x, T)` of a Ricci flow,
`d/ds ∫ R dν_s = 2 ∫ |Ric|² dν_s ≥ 0` and `ν_T = δ_x`, so every earlier scalar mean
is at most `R(x, T)` and the Ricci energy over the band is at most half the scalar
increase. Hence a pointwise lower bound `R ≥ -ε r⁻²` on the band and the pole bound
`r² R(x, T) ≤ ε` give scale-normalized almost staticity at `(x, T)`
(`isScaleNormalizedAlmostStatic_of_pole_scalar`, proved).

For the re-pointed rows of the cone-limit, the lower bound comes from the almost
staticity of the rows at the original pole (the band lies in the pole band on late
rows), and the pole bound from the convergence of the row scalar curvature at the
chart images to the scalar curvature of the Ricci-flat limit
(`RowChartScalarConvergenceStatement`, the one child).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

section Criterion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A pointwise scalar lower bound `-ε r⁻²` on the band and the pole bound
`r² R(p, T) ≤ ε` give scale-normalized almost staticity at `(p, T)` and radius `r`.
The Ricci energy and the scalar means are derived from the scalar evolution and the
terminal Dirac slice. -/
theorem isScaleNormalizedAlmostStatic_of_pole_scalar
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ε r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a T ⊆ J.regular)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hcarrier : Icc (splittingStart T ε r) T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (p : M)
    (hlower : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r), ∀ x,
      -ε * r⁻¹ ^ 2 ≤ metricScalarAt (S.base.metric t) x)
    (hpole : r ^ 2 * metricScalarAt (S.base.metric T) p ≤ ε) :
    IsScaleNormalizedAlmostStatic S K T ε r p := by
  let u := splittingStart T ε r
  let v := splittingEnd T ε r
  let F := fun t => ∫ x, metricScalarAt (S.base.metric t) x
    ∂conjugateKernelMeasure S.base.metric K T p t
  obtain ⟨huv, hvT⟩ := splitting_time_order (T := T) hε.1 hε.2 hr
  have hband : Icc u v ⊆ J.carrier := (Icc_subset_Icc le_rfl hvT.le).trans hcarrier
  have hFu : -ε * r⁻¹ ^ 2 ≤ F u := by
    let := hK.isProbabilityMeasure_conjugate has (huv.trans hvT).le hTb p
    have hi : Integrable (fun x => metricScalarAt (S.base.metric u) x)
        (conjugateKernelMeasure S.base.metric K T p u) :=
      (metricScalar_smooth (S.base.metric u)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hh := integral_mono (integrable_const (-ε * r⁻¹ ^ 2)) hi
      (hlower u ⟨le_rfl, huv.le⟩)
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      using hh
  have hFT : F T = metricScalarAt (S.base.metric T) p := by
    simp only [F, conjugateKernelMeasure_self]
    exact integral_dirac _ _
  have hmono (t : ℝ) (ht : u ≤ t) (htT : t ≤ T) : F t ≤ F T :=
    integral_conjugate_scalar_mono S hS hflow hg hK (has.trans ht) htT le_rfl hTb
      ((Icc_subset_Icc ht le_rfl).trans hcarrier) p
  have heq := (integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK
    has huv.le hvT.le hTb hband p).2
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hinv : r ^ 2 * r⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  have hFv := hmono v huv.le hvT.le
  have henergy : r ^ 2 * (∫ t in u..v, ∫ x,
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε := by
    have h2 : 2 * (∫ t in u..v, ∫ x,
        normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
          ∂conjugateKernelMeasure S.base.metric K T p t) ≤
        metricScalarAt (S.base.metric T) p + ε * r⁻¹ ^ 2 := by
      change _ = F v - F u at heq
      linarith only [heq, hFu, hFv, hFT]
    have h3 := mul_le_mul_of_nonneg_left h2 hr2.le
    have h4 : r ^ 2 * (ε * r⁻¹ ^ 2) = ε := by rw [mul_left_comm, hinv, mul_one]
    rw [mul_add, h4] at h3
    linarith only [h3, hpole]
  refine ⟨hε.1, hε.2, hr, hcarrier, ?_, ?_, hlower⟩
  · rw [staticRicciEnergy_eq_ofReal_integral S hS hK hg hflow has hTb hband
      hε.1 hε.2 hr p]
    exact ENNReal.ofReal_le_ofReal henergy
  · intro t ht
    have hh := hmono t ht.1 (ht.2.trans hvT.le)
    have hh' := mul_le_mul_of_nonneg_left hh hr2.le
    rw [hFT] at hh'
    exact hh'.trans hpole

end Criterion

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child: scalar curvature at the chart images -/

/-- **REVISE: false as stated** (no rows, no age: with `t i` outside the flow's domain the
metric slice is unconstrained, and `metric_converges` then gives only `C⁰` control; a flat
`T⁴` counterexample with conformal factors `cos(i x¹)/i` has scalar curvature `→ ∞`).
Kept because it is frozen; use `RowChartScalarConvergenceRowsStatement`.
**Scalar convergence at chart images.** In dimension four, the scalar curvature of
the row metric at the slice `t i`, evaluated at the chart image of a limit point,
converges to the scalar curvature of the static limit metric there. (On late rows `z`
lies in the chart domain; the `C²` convergence of the pulled back metrics in a chart
around `z` makes the row chart a local diffeomorphism near `z`, and the scalar
curvature is a continuous function of the `2`-jet of a positive definite metric.) -/
def RowChartScalarConvergenceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t) (z : L.Limit),
    Tendsto (fun i => metricScalarAt
        ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))) (L.chart i z))
      atTop (𝓝 (metricScalarAt L.metric z))

/-- The static limit is scalar flat. -/
theorem SplitStaticLimit.metricScalarAt_eq_zero {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimit k X y t)
    (z : L.Limit) : metricScalarAt L.metric z = 0 := by
  have h := metricTracePair0SAt_sub L.metric (x := z) (metricRicciAt L.metric z)
    (metricRicciAt L.metric z)
  rw [sub_self, sub_self] at h
  unfold metricScalarAt
  rw [L.ricci_flat z]
  exact h

/-! ## The closure -/

/-- **(ii) Propagation of almost staticity**, closed over the scalar convergence at the
chart images. Any `r₀` works; we take `r₀ = 1`. -/
theorem rowStaticPropagation_of_scalarConvergence {k : ℕ}
    (hscalar : RowChartScalarConvergenceStatement.{u} E k) :
    RowStaticPropagationStatement.{u} E k := by
  intro hdim A X δ y hrows _htime _hself t hage L a b R _ha ε hε
  refine ⟨1, one_pos, fun r hr z _hz => ?_⟩
  have hφ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hconv := hscalar hdim X y t L z
  rw [L.metricScalarAt_eq_zero z] at hconv
  have hr2 : 0 < r ^ 2 := pow_pos hr.1 2
  have hpole_ev := hconv.eventually (gt_mem_nhds (div_pos hε.1 hr2))
  have hη : 0 < min (2 + ε⁻¹ * r ^ 2)⁻¹ (ε * r⁻¹ ^ 2) := by
    have := hε.1
    have := hr.1
    positivity
  have hδ_ev := (hrows.tolerance_tendsto.comp hφ).eventually (gt_mem_nhds hη)
  filter_upwards [hrows.eventually_window hage hφ hε.1 r, hpole_ev, hδ_ev] with
    i hwin hpole hsmall
  have hst := hrows.static (L.subsequence i)
  have ha := hage (L.subsequence i)
  have hTn : t (L.subsequence i) ≤ (X (L.subsequence i)).time := by linarith [ha.1]
  have hreg : Icc (X (L.subsequence i)).kernelStart (t (L.subsequence i)) ⊆
      (X (L.subsequence i)).domain.regular :=
    (Icc_subset_Icc le_rfl hTn).trans (hrows.regular (L.subsequence i))
  change IsScaleNormalizedAlmostStatic (X (L.subsequence i)).data.S
    (X (L.subsequence i)).kernel (t (L.subsequence i)) ε r (L.chart i z)
  refine isScaleNormalizedAlmostStatic_of_pole_scalar (X (L.subsequence i)).data.S
    (X (L.subsequence i)).data.isSolution
    (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).isKernel
    ((X (L.subsequence i)).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      hreg)
    (Ioo_subset_Icc_self.trans hreg) hwin.1 le_rfl hwin.2 hε hr.1 (L.chart i z) ?_ ?_
  · intro s hs x
    have hδpos := hrows.tolerance_pos (L.subsequence i)
    have hδle := hrows.tolerance_le (L.subsequence i)
    have hs1 : splittingStart (X (L.subsequence i)).time (δ (L.subsequence i)) 1 ≤ s := by
      have h1 : δ (L.subsequence i) < (2 + ε⁻¹ * r ^ 2)⁻¹ := lt_of_lt_of_le hsmall
        (min_le_left _ _)
      have hη' : 0 < (2 + ε⁻¹ * r ^ 2)⁻¹ := lt_of_lt_of_le hη (min_le_left _ _)
      have hinv : (2 + ε⁻¹ * r ^ 2) < (δ (L.subsequence i))⁻¹ := by
        have h := (inv_lt_inv₀ hη' hδpos).mpr h1
        rwa [inv_inv] at h
      have hs' := hs.1
      simp only [splittingStart, one_pow, mul_one] at hs' ⊢
      linarith [ha.2]
    have hs2 : s ≤ splittingEnd (X (L.subsequence i)).time (δ (L.subsequence i)) 1 := by
      have hs' := hs.2
      have hεr : 0 ≤ ε * r ^ 2 := by
        have := hε.1
        positivity
      simp only [splittingEnd, one_pow, mul_one] at hs' ⊢
      linarith [ha.1]
    have hl := hst.scalar_lower s ⟨hs1, hs2⟩ x
    have h2 : δ (L.subsequence i) ≤ ε * r⁻¹ ^ 2 := (lt_of_lt_of_le hsmall
      (min_le_right _ _)).le
    simp only [inv_one, one_pow, mul_one] at hl
    linarith
  · have h := (lt_div_iff₀ hr2).mp hpole
    linarith

/-- **Scalar convergence at chart images along split static rows** (REVISE of
`RowChartScalarConvergenceStatement`). With the rows and the age window, the band
`[t i - 2, t i + 1]` lies in the regular domain, so the rows' metrics are jointly smooth
there and `metric_converges` controls the spatial `C²` jet at the slice. -/
def RowChartScalarConvergenceRowsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (z : L.Limit),
    Tendsto (fun i => metricScalarAt
        ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))) (L.chart i z))
      atTop (𝓝 (metricScalarAt L.metric z))

/-- Static propagation over the row-side scalar child (REVISE closure). -/
theorem rowStaticPropagation_of_scalarConvergenceRows {k : ℕ}
    (hscalar : RowChartScalarConvergenceRowsStatement.{u} E k) :
    RowStaticPropagationStatement.{u} E k := by
  intro hdim A X δ y hrows _htime _hself t hage L a b R _ha ε hε
  refine ⟨1, one_pos, fun r hr z _hz => ?_⟩
  have hφ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hconv := hscalar hdim A X δ y hrows t hage L z
  rw [L.metricScalarAt_eq_zero z] at hconv
  have hr2 : 0 < r ^ 2 := pow_pos hr.1 2
  have hpole_ev := hconv.eventually (gt_mem_nhds (div_pos hε.1 hr2))
  have hη : 0 < min (2 + ε⁻¹ * r ^ 2)⁻¹ (ε * r⁻¹ ^ 2) := by
    have := hε.1
    have := hr.1
    positivity
  have hδ_ev := (hrows.tolerance_tendsto.comp hφ).eventually (gt_mem_nhds hη)
  filter_upwards [hrows.eventually_window hage hφ hε.1 r, hpole_ev, hδ_ev] with
    i hwin hpole hsmall
  have hst := hrows.static (L.subsequence i)
  have ha := hage (L.subsequence i)
  have hTn : t (L.subsequence i) ≤ (X (L.subsequence i)).time := by linarith [ha.1]
  have hreg : Icc (X (L.subsequence i)).kernelStart (t (L.subsequence i)) ⊆
      (X (L.subsequence i)).domain.regular :=
    (Icc_subset_Icc le_rfl hTn).trans (hrows.regular (L.subsequence i))
  change IsScaleNormalizedAlmostStatic (X (L.subsequence i)).data.S
    (X (L.subsequence i)).kernel (t (L.subsequence i)) ε r (L.chart i z)
  refine isScaleNormalizedAlmostStatic_of_pole_scalar (X (L.subsequence i)).data.S
    (X (L.subsequence i)).data.isSolution
    (hrows.rowPointSource hage (L.subsequence i) (L.chart i z)).isKernel
    ((X (L.subsequence i)).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      hreg)
    (Ioo_subset_Icc_self.trans hreg) hwin.1 le_rfl hwin.2 hε hr.1 (L.chart i z) ?_ ?_
  · intro s hs x
    have hδpos := hrows.tolerance_pos (L.subsequence i)
    have hδle := hrows.tolerance_le (L.subsequence i)
    have hs1 : splittingStart (X (L.subsequence i)).time (δ (L.subsequence i)) 1 ≤ s := by
      have h1 : δ (L.subsequence i) < (2 + ε⁻¹ * r ^ 2)⁻¹ := lt_of_lt_of_le hsmall
        (min_le_left _ _)
      have hη' : 0 < (2 + ε⁻¹ * r ^ 2)⁻¹ := lt_of_lt_of_le hη (min_le_left _ _)
      have hinv : (2 + ε⁻¹ * r ^ 2) < (δ (L.subsequence i))⁻¹ := by
        have h := (inv_lt_inv₀ hη' hδpos).mpr h1
        rwa [inv_inv] at h
      have hs' := hs.1
      simp only [splittingStart, one_pow, mul_one] at hs' ⊢
      linarith [ha.2]
    have hs2 : s ≤ splittingEnd (X (L.subsequence i)).time (δ (L.subsequence i)) 1 := by
      have hs' := hs.2
      have hεr : 0 ≤ ε * r ^ 2 := by
        have := hε.1
        positivity
      simp only [splittingEnd, one_pow, mul_one] at hs' ⊢
      linarith [ha.1]
    have hl := hst.scalar_lower s ⟨hs1, hs2⟩ x
    have h2 : δ (L.subsequence i) ≤ ε * r⁻¹ ^ 2 := (lt_of_lt_of_le hsmall
      (min_le_right _ _)).le
    simp only [inv_one, one_pow, mul_one] at hl
    linarith
  · have h := (lt_div_iff₀ hr2).mp hpole
    linarith

end RicciFlow.Bamler.Structure
