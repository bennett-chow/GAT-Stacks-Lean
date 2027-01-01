/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowPrice
import OriginalEndpointCostSources

/-! # A single tail for all bounded comparison weights -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- The center and clocks come from the same shifted family. The smooth
truncation may vary after a sample and its compact have been selected. -/
def nativeSampledPriceContract : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : ℕ → ℝ → Measure Ω) (X : ℕ → Ω → ℝ)
    (l y B : ℝ) (q : ℕ → ℝ), nativeProfileControl ν X l y B q →
    ∀ (L : ℕ) (H K : ℝ), 0 ≤ H → 0 ≤ K →
    ∀ᶠ i in atTop,
      let b := fun j : ℕ => y + j * Real.sqrt (q i)
      let σ := ν i y
      b L ≤ l ∧
      ∀ (R c C A D P : ℝ) (F χ θ τ : Ω → ℝ) (Q : Set Ω),
        0 < R → 0 ≤ c → 0 ≤ C → A ∈ Icc (L : ℝ) H →
        IsProbabilityMeasure σ → IsProbabilityMeasure (ν i (b L)) →
        Measurable (X i) → Measurable F → Measurable τ →
        (∀ x, F x ∈ Icc 0 A) → (∀ x, τ x ∈ Icc 0 (2 * K)) →
        Integrable F σ → Integrable (fun x => A - F x) (ν i (b L)) →
        (∫ x, F x ∂σ) ≤ D → (∫ x, A - F x ∂ν i (b L)) ≤ D →
        (∀ z ∈ Icc y l, Integrable τ (ν i z) ∧ (∫ x, τ x ∂ν i z) ≤ P) →
        Integrable (fun x => 1 - χ x) σ → Integrable (fun x => 1 - θ x) σ →
        (A - L) * ((∫ x, 1 - χ x ∂σ) + (∫ x, 1 - θ x ∂σ)) ≤ 2 →
        MeasurableSet Q → 1 / 2 ≤ σ.real Q →
        let I := Q.indicator (fun _ => (1 : ℝ))
        let J := fun x =>
          nativeProfileMajorant L R c C A (X i x) (F x) (χ x) (θ x) (τ x) (I x)
        Integrable J σ ∧ (∫ x, J x ∂σ) ≤
          C * (3 * (6 + D + P) + 1) + c * (2 * P + 1) * ((L : ℝ) + 1) / R + 1 - (A - L) / 4

/-- Absorb a single unit using the uniform shifted error for the
largest test. No test or late comparison clock enters the threshold. -/
theorem native_sampled_price : nativeSampledPriceContract := by
  intro Ω _ ν X l y B q h L H K hH hK
  let N := 6 + H + 2 * K
  have hn : 0 ≤ N := by unfold N; positivity
  have hL : (0 : ℝ) ≤ L := by positivity
  obtain ⟨ht, htail⟩ := h L hL
  have hε := ht.const_mul N
  rw [mul_zero] at hε
  filter_upwards [htail, hε.eventually_lt_const zero_lt_one] with i hi hsmall
  intro b σ
  have hj (j : ℕ) (hj : j ≤ L) : (j : ℝ) ∈ Icc 0 (L : ℝ) :=
    ⟨by positivity, by exact_mod_cast hj⟩
  have hmem (j : ℕ) (hjl : j ≤ L) : b j ∈ Icc y l :=
    ⟨le_add_of_nonneg_right (by positivity), (hi j (hj j hjl)).1⟩
  refine ⟨(hmem L le_rfl).2, ?_⟩
  intro R c C A D P F χ θ τ Q hr hc hC ha hσ hμ hx hf hτ hb hτ' hF hF' hd hd'
    hP hχ hθ hcost hQ hmass I J
  have hbase := hP y ⟨le_rfl, (hmem L le_rfl).1.trans (hmem L le_rfl).2⟩
  refine native_row_price σ (fun j => ν i (b j)) hσ L R c C A N D P hr hc hC ha.1 hn hμ
    (X i) F χ θ τ I hx hf hτ hb (fun x => ⟨(hτ' x).1, ?_⟩)
    hF hF' hd hd' hbase.1 hbase.2 (fun j hle => hP _ (hmem j hle))
    hχ hθ hcost ((integrable_const _).indicator hQ) ?_ ?_
  · unfold N
    linarith only [ha.2, (hτ' x).2]
  · unfold I
    rw [integral_indicator_const _ hQ, smul_eq_mul, mul_one]
    exact hmass
  intro j hle Z hz hz'
  have hh := (hi j (hj j hle)).2.2.2 Z N hz hn (fun x => (hz' x).1) (fun x => (hz' x).2)
  exact hh.1.trans (add_le_add le_rfl hsmall.le)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_sampled_price))

end DifferentialGeometry.PDE.RicciFlow
end
