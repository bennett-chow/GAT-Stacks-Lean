/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSamplingScale
import OriginalMarkedLimitSources

/-! # Bad mass for the original distance observable -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

open UniformSpace

/-- Use the same completion pole, scalar smoothings and neighborhood at
all scales. The background volume and terminal volume stay distinct. -/
def nativeBadMassContract : Prop :=
  ∀ (k Q : ℕ) (θ : ℝ), 0 < θ →
    ∃ A : ℕ, 1 < A ∧
    ∀ {G R : Type*} [PseudoMetricSpace G] [MeasurableSpace G] [BorelSpace G]
      [MeasurableSpace R] (j : G → R) (μ ρ : Measure G)
      [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
      (z : Completion G) (N : Set R) (W : ℝ → R → ℝ) (c D C : ℝ),
      Measurable j → MeasurableSet N → 0 < c → 0 ≤ D → 0 ≤ C →
      (∀ B : Set G, MeasurableSet B → μ.real B ≤ D * ρ.real B ^ θ) →
      (∀ᶠ s in 𝓝[>] (0 : ℝ),
        let u := fun x : G => dist z (x : Completion G) - W s (j x)
        Measurable (W s) ∧ IntegrableOn (fun x => u x ^ 2) (j ⁻¹' N) ρ ∧
        (∫ x in j ⁻¹' N, u x ^ 2 ∂ρ) ≤ C * s ^ 2) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        μ.real {x : G | j x ∈ N ∧ r < |dist z (x : Completion G) - W (r ^ A) (j x)|} <
          c * (r ^ k / 2) ^ Q

/-- Apply Chebyshev on the fixed neighborhood in the background
measure. Only the resulting event changes measure. -/
theorem native_bad_mass : nativeBadMassContract := by
  intro k Q θ hθ
  obtain ⟨A, hA, hscale⟩ := native_sampling_scale k Q θ hθ
  refine ⟨A, hA, ?_⟩
  intro G R _ _ _ _ j μ ρ _ _ z N W c D C hj hN hc hD hC hdom herr
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpow : Tendsto (fun r : ℝ => r ^ A) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [zero_pow (show A ≠ 0 by omega)] using ht.pow A
    · filter_upwards [self_mem_nhdsWithin] with r hr using pow_pos (show 0 < r from hr) A
  filter_upwards [hpow.eventually herr, hscale c D C hc hD hC, self_mem_nhdsWithin]
    with r hs hcmp hr
  let u := fun x : G => dist z (x : Completion G) - W (r ^ A) (j x)
  obtain ⟨hW, hi, hb⟩ := hs
  have hu : Measurable u :=
    (continuous_const.dist (Completion.continuous_coe G)).measurable.sub (hW.comp hj)
  have hN' := hj hN
  let B := {x : G | j x ∈ N ∧ r < |u x|}
  have hB : MeasurableSet B := hN'.inter (measurableSet_lt measurable_const hu.abs)
  apply hcmp (ρ.real B) _ measureReal_nonneg (hdom B hB)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (f := fun x => u x ^ 2) (Eventually.of_forall fun x => sq_nonneg (u x)) hi (r ^ 2)
  rw [measureReal_restrict_apply' hN'] at hm
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r))
    (hm.trans hb)
  intro x hx
  refine ⟨?_, hx.1⟩
  exact (pow_le_pow_left₀ (show 0 ≤ r from le_of_lt hr) hx.2.le 2).trans_eq (sq_abs (u x))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_bad_mass))

end DifferentialGeometry.PDE.RicciFlow
end
