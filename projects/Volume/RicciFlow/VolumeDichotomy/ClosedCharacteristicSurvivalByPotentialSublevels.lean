/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffSurvival

/-! # Localized vanishing cutoff cost gives almost-everywhere survival -/
noncomputable section
open Set Filter Bundle DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]


/-- A separate sequence of compact cutoffs may be used on each bounded potential
sublevel. Zero directional cost in the limit on each sublevel proves survival of
almost every initial point, without a cost bound uniform in the sublevel. -/
theorem maximal_backward_survival_ae_of_localized_cutoff_cost
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (μ : Measure M) [SFinite μ] (ν : ℝ → Measure M) {a : ℝ} (ha : a ≤ 0)
    (transport : ∀ r ∈ Icc a 0,
      Measure.map (fun x => maximalIntegralCurve Z x r)
        (μ.restrict {x | r ∈ maximalIntegralCurveInterval Z x}) ≤ ν r)
    (f : ℕ → M → ℝ≥0∞) (meas : ∀ k, Measurable (f k))
    (cover : ∀ᵐ x ∂μ, ∃ k, 0 < f k x)
    (localCost : ∀ k, ∃ η : ℕ → M → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ) ∞ (η n)) ∧ (∀ n, HasCompactSupport (η n)) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => ENNReal.ofReal |η n x|) atTop (𝓝 (f k x))) ∧
      Tendsto (fun n => ∫⁻ r in Icc a 0,
        ∫⁻ y, ENNReal.ofReal |mvfderiv I (η n) y (Z y)| ∂ν r) atTop (𝓝 0)) :
    μ {x | a ∉ maximalIntegralCurveInterval Z x} = 0 := by
  let B := {x | a ∉ maximalIntegralCurveInterval Z x}
  have trivialMass (k : ℕ) : ∀ᵐ x ∂μ.restrict B, f k x = 0 := by
    obtain ⟨η, sm, comp, exh, small⟩ := localCost k
    have cap := maximal_backward_cutoff_limit_mass_le Z smooth μ ν ha transport
      η sm comp (f k) exh
    exact (lintegral_eq_zero_iff (meas k)).mp (le_antisymm (cap.trans_eq small.liminf_eq) bot_le)
  have impossible : ∀ᵐ _x ∂μ.restrict B, False := by
    filter_upwards [ae_all_iff.mpr trivialMass, ae_restrict_of_ae cover] with x all pos
    obtain ⟨k, hk⟩ := pos
    exact hk.ne' (all k)
  simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using
    (ae_iff.mp impossible)

end RicciFlow.VolumeDichotomy
