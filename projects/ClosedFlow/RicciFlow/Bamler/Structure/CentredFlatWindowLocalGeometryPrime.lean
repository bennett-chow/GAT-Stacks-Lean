/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCorePStarProof

/-! # The local geometry of flatly converging charts, with regular rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX line 6454) and HK paper arXiv:2008.07093v3, `Cor_P_sub_Pvar`(a).

Add-only primed sibling of `CentredFlatWindowLocalGeometryStatement`
(`CentredFlatCorePStarProof.lean`), which is false as stated (see the docstring of
`CentredFlatWindowLocalGeometryStatement'`). The primed statement adds the row hypothesis
`∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular`. Both chart-window consumers are
re-derived over it (`centredChartWindowPStar_of_localGeometry'`,
`centredChartWindowPStarLinear_of_localGeometry'`); their frozen statements carry the larger
window `[T i - 100, T i + 100]`.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or `WorkingAssumptionStatement` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable (E) in
/-- **Child: local geometry of flatly converging charts, on regular rows.** As
`CentredFlatWindowLocalGeometryStatement`, with the added row hypothesis
`∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular`. Under flat window convergence of the
centred charts `χᵢ` on `[-1/8, 1/8]`, for every `ρ`, eventually for all `|x| ≤ ρ`:
`d_{Tᵢ}(pᵢ, χᵢ x) ≤ 2 |x|`, and `|Ric_{g(s)}| ≤ 1` at every point of every time-`τ` ball
`B(χᵢ x, τ, 1/4)`, for `τ, s ∈ [Tᵢ - 1/8, Tᵢ + 1/8]`.

*Why the unprimed statement is false.* `FlatWindowConverges` bounds the iterated derivatives
of the joint function `(σ, z, v, w) ↦ g(Tᵢ + σ)(dχᵢ v, dχᵢ w)`. Outside the regular part of
the time domain `SolutionFamily.metric` is unconstrained, so a row may carry, at the single
slice `Tᵢ + σ₀`, a metric with `|Ric| > 1` at `χᵢ 0` that is `C⁰`-close (by `εᵢ → 0`) to the
flat pulled-back metric but not equal to it. The joint function then jumps at `σ = σ₀` and
is not differentiable there, where Mathlib's `iteratedFDeriv` of order `≥ 1` is `0`, while
its `C⁰` read stays small; so the window convergence holds while the curvature conclusion
fails at that slice. Regularity on `[Tᵢ - 1, Tᵢ + 1]` makes the joint function smooth near
the window, so that its joint derivatives control the spatial `2`-jets of every slice
(`FlatWindowConverges.slice`).

*Why true.* The pulled-back metrics converge in `C^∞` to `δ` on `[-1/8, 1/8] × B̄(0, ρ + 2)`,
uniformly in the time, so eventually they lie between `½ δ` and `2 δ` there and `|Ric|²`, a
continuous function of the `2`-jet near the flat jet, is at most `1`. The segment from `0`
to `x` gives `d_{Tᵢ}(pᵢ, χᵢ x) ≤ √2 |x|`. The ball capture through `χᵢ` (lower bound `½`,
radius `1`) puts `B(χᵢ x, τ, 1/4)` in `χᵢ(B̄(x, 1))`. -/
def CentredFlatWindowLocalGeometryStatement' : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set E4) (χ : ∀ i, E4 → (X i).data.M),
  (∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular) →
  CentredChartsRegular X p U χ → FlatWindowConverges X T χ (-1 / 8) (1 / 8) →
  ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Metric.closedBall (0 : E4) ρ,
    riemannianEDistOf ((X i).data.S.base.metric (T i)) (p i) (χ i x) ≤
      ENNReal.ofReal (2 * ‖x‖) ∧
    ∀ τ ∈ Icc (T i - 1 / 8) (T i + 1 / 8), ∀ s ∈ Icc (T i - 1 / 8) (T i + 1 / 8),
      ∀ y : (X i).data.M,
        riemannianEDistOf ((X i).data.S.base.metric τ) (χ i x) y < ENNReal.ofReal (1 / 4) →
          Real.sqrt (normSq0S ((X i).data.S.base.metric s) y 2
            ((X i).data.S.ricciAt s y)) ≤ 1

/-- **`CentredChartWindowPStarStatement` over the primed local geometry child.** -/
theorem centredChartWindowPStar_of_localGeometry'
    (hgeo : CentredFlatWindowLocalGeometryStatement'.{u} E) :
    CentredChartWindowPStarStatement.{u} E := by
  intro hdim X T p U χ hreg ha hb hch hflat ρ
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  refine ⟨(2 * ρ + pstarWindowConstant 4 (1 / 4) 1 + 1).toNNReal, ?_⟩
  filter_upwards [hgeo hdim X T p U χ hreg1 hch hflat ρ] with i hi σ hσ x hx
  obtain ⟨hd, hRic⟩ := hi x hx
  have hxρ : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
  have hC := pstarWindowConstant_nonneg 4 (R := 1 / 4) (by norm_num) 1
  refine (X i).mem_pstar_of_localGeometry hdim (hreg i) (ha i) (hb i)
    (by positivity) hσ hd hRic ?_
  rw [Real.coe_toNNReal _ (by linarith [norm_nonneg x])]
  linarith

/-- **`CentredChartWindowPStarLinearStatement` over the primed local geometry child.** -/
theorem centredChartWindowPStarLinear_of_localGeometry'
    (hgeo : CentredFlatWindowLocalGeometryStatement'.{u} E) :
    CentredChartWindowPStarLinearStatement.{u} E := by
  intro hdim X T p U χ hreg ha hb hch hflat
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  have hC := pstarWindowConstant_nonneg 4 (R := 1 / 4) (by norm_num) 1
  refine ⟨(pstarWindowConstant 4 (1 / 4) 1 + 2).toNNReal, fun ρ => ?_⟩
  filter_upwards [hgeo hdim X T p U χ hreg1 hch hflat ρ] with i hi σ hσ x hx
  obtain ⟨hd, hRic⟩ := hi x hx
  refine (X i).mem_pstar_of_localGeometry hdim (hreg i) (ha i) (hb i)
    (by positivity) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hd hRic ?_
  rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm,
    Real.coe_toNNReal _ (by linarith)]
  nlinarith [norm_nonneg x]

end RicciFlow.Bamler.Structure
