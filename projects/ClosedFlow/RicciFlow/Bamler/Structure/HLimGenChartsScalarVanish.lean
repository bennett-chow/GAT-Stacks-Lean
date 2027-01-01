/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartsScalarVanishProof

/-! # hLim general-`n` port, row 18 part: the scalar curvature vanishes at the chart images

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147 (second half). Add-only
dimension-`n` sibling of `chartsScalarVanish` (`ChartsScalarVanishProof.lean`, unchanged).
The jet algebra there (`svAssemble`, `svBilin`, `svInner`, `svJ0`, `chartDefect`,
`injective_mfderiv_of_chartDefect`, `norm_jet2_coefficientGram_sub_le`) is already general
in `n` and is reused as is. The dimension enters only through the two smallness constants

* `τ₁ n = 1 / (2 (‖svAssemble n‖ + 1))`, so `‖svAssemble n‖ τ₁ ≤ 1 / 2` (injective
  differentials on `thickening 1 K`);
* `τ₂ n ε = δ / (2 (‖coefficientGramCLM ∘ svAssemble n‖ + 1))`, with `δ = δ(n, ε)` the
  continuity radius of `scalarJet` at `svJ0 n`,

both fixed from `n` and `ε` before the eventual statement in `i` is opened.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

open DifferentialGeometry.Analysis DifferentialGeometry.Geometry
open RicciFlow.Bamler.Structure.ChartScalar

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child B in dimension `n`** (sibling of `ChartsScalarVanishStatement`). Under chart
convergence to `ℝⁿ`, for every `ε > 0` and compact `K`, eventually `|R(ψ i x)| ≤ ε` on `K`.

*Why true (checked by hand, any `n`).* As at `n = 4`: `R(ψ i x)` is `scalarJet` of the two-jet
of the pulled-back Gram matrix, which is within `‖coefficientGramCLM ∘ svAssemble n‖ τ` of
the identity jet `svJ0 n` once the `C²` defects are `≤ τ`; `scalarJet` is continuous at
`svJ0 n` with value `0`. -/
def ChartsScalarVanishStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  EuclideanChartsConverge X n T p U ψ →
  ∀ ε : ℝ, 0 < ε → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K,
      |metricScalarAt ((X i).data.S.base.metric (T i)) (ψ i x)| ≤ ε

/-- **Child B in dimension `n`, proved.** The n=4 proof `chartsScalarVanish` with `svAssemble 4`
replaced by `svAssemble n`; the constants `τ₁, τ₂` depend on `n` (module docstring). -/
theorem chartsScalarVanishGen (n : ℕ) : ChartsScalarVanishStatementGen.{u} E n := by
  intro hn _ X T p U ψ hconv ε hε K hK
  obtain ⟨hU, hexh, hsm, hC⟩ := hconv
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hn]
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (contDiffAt_scalarJet (svJ0_det n)).continuousAt ε hε
  have hΦ := norm_nonneg (svAssemble n)
  have hΨ := norm_nonneg ((coefficientGramCLM (EuclideanSpace ℝ (Fin n))).comp (svAssemble n))
  obtain ⟨τ1, hτ1, hΦτ⟩ : ∃ τ : ℝ, 0 < τ ∧ ‖svAssemble n‖ * τ ≤ 1 / 2 := by
    refine ⟨1 / (2 * (‖svAssemble n‖ + 1)), by positivity, ?_⟩
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨τ2, hτ2, hΨτ⟩ : ∃ τ : ℝ, 0 < τ ∧
      ‖(coefficientGramCLM (EuclideanSpace ℝ (Fin n))).comp (svAssemble n)‖ * τ < δ := by
    refine ⟨δ / (2 * (‖(coefficientGramCLM (EuclideanSpace ℝ (Fin n))).comp
      (svAssemble n)‖ + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hΨ hδ.le]
  have hK' : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  filter_upwards [hexh _ hK', hC _ hK' 0 τ1 hτ1, hC K hK 0 τ2 hτ2, hC K hK 1 τ2 hτ2,
    hC K hK 2 τ2 hτ2] with i hsub h0' h0 h1 h2 x hx
  have hWK' := Metric.thickening_subset_cthickening (1 : ℝ) K
  have hxW : x ∈ Metric.thickening 1 K := Metric.self_subset_thickening one_pos K hx
  have hψW := (hsm i).1.mono (hWK'.trans hsub)
  have hinj : ∀ y ∈ Metric.thickening 1 K, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (ψ i) y) := by
    intro y hy
    refine injective_mfderiv_of_chartDefect ((X i).data.S.base.metric (T i)) (ψ i) hτ1.le
      hΦτ fun q => ?_
    have h := h0' y (hWK' hy) q.1 q.2
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hR := metricScalarAt_eq_scalarJet ((X i).data.S.base.metric (T i))
    Metric.isOpen_thickening hψW hinj hV hxW
  have hxU : x ∈ U i := hsub (Metric.self_subset_cthickening K hx)
  have hJ := norm_jet2_coefficientGram_sub_le ((X i).data.S.base.metric (T i))
    (hU i).1 (hsm i).1 hxU hτ2.le fun r hr q => by
      interval_cases r
      exacts [h0 x hx q.1 q.2, h1 x hx q.1 q.2, h2 x hx q.1 q.2]
  have hd := hcont (x := jet2 (coefficientGram (pullbackMetricCoefficients
    ((X i).data.S.base.metric (T i)) (ψ i))) x) (by rw [dist_eq_norm]; linarith)
  rw [scalarJet_svJ0, Real.dist_eq, sub_zero] at hd
  rw [hR]
  exact hd.le

end RicciFlow.Bamler.Structure
