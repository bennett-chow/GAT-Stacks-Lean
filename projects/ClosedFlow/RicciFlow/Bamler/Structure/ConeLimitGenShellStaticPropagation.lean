/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellProperShells
import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation

/-! # Propagation of almost staticity to re-pointed rows, dimension `n`

Bamler III, arXiv:2009.03243v2, proof of `Thm_limit_from_almost_cone`, the Claim. The
mirror of `ConeLimitStaticPropagation` over `SplitStaticLimitGen`: the dimension-generic
criterion `isScaleNormalizedAlmostStatic_of_pole_scalar` is reused, and the one child is the
scalar convergence at chart images along split static rows (`RowChartScalarConvergenceRows`,
with `𝓡 n`).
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

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The static limit is scalar flat. -/
theorem SplitStaticLimitGen.metricScalarAt_eq_zero {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    (z : L.Limit) : metricScalarAt L.metric z = 0 := by
  have h := metricTracePair0SAt_sub L.metric (x := z) (metricRicciAt L.metric z)
    (metricRicciAt L.metric z)
  rw [sub_self, sub_self] at h
  unfold metricScalarAt
  rw [L.ricci_flat z]
  exact h

/-- **Scalar convergence at chart images along split static rows** (REVISE of
`RowChartScalarConvergenceStatement`). With the rows and the age window, the band
`[t i - 2, t i + 1]` lies in the regular domain, so the rows' metrics are jointly smooth
there and `metric_converges` controls the spatial `C²` jet at the slice. -/
def RowChartScalarConvergenceRowsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t) (z : L.Limit),
    Tendsto (fun i => metricScalarAt
        ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))) (L.chart i z))
      atTop (𝓝 (metricScalarAt L.metric z))

/-- Static propagation over the row-side scalar child (REVISE closure). -/
theorem rowStaticPropagation_of_scalarConvergenceRowsGen {n k : ℕ}
    (hscalar : RowChartScalarConvergenceRowsStatementGen.{u} E n k) :
    RowStaticPropagationStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows _htime _hself t hage L a b R _ha ε hε
  refine ⟨1, one_pos, fun r hr z _hz => ?_⟩
  have hφ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hconv := hscalar hdim hk A X δ y hrows t hage L z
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
