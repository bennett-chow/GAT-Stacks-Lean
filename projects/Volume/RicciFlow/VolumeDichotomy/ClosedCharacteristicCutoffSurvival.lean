/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffMass
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # A full-measure survival criterion from genuine cutoff costs

The same vector field, partial transport and observation band precede every
cutoff. All unavailable cutoff and geometric cost producers remain explicit.
-/
noncomputable section
open Set Filter Bundle DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Fatou retains any nonnegative terminal localization in the actual cutoff
loss. In particular, different bounded potential sublevels need no common cost. -/
theorem maximal_backward_cutoff_limit_mass_le
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (μ : Measure M) [SFinite μ] (ν : ℝ → Measure M) {a : ℝ} (ha : a ≤ 0)
    (transport : ∀ r ∈ Icc a 0,
      Measure.map (fun x => maximalIntegralCurve Z x r)
        (μ.restrict {x | r ∈ maximalIntegralCurveInterval Z x}) ≤ ν r)
    (η : ℕ → M → ℝ) (sη : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (η n))
    (compact : ∀ n, HasCompactSupport (η n))
    (f : M → ℝ≥0∞)
    (exhaust : ∀ᵐ x ∂μ, Tendsto (fun n => ENNReal.ofReal |η n x|) atTop (𝓝 (f x))) :
    (∫⁻ x in {x | a ∉ maximalIntegralCurveInterval Z x}, f x ∂μ) ≤
      liminf (fun n => ∫⁻ r in Icc a 0,
        ∫⁻ y, ENNReal.ofReal |mvfderiv I (η n) y (Z y)| ∂ν r) atTop := by
  let B := {x | a ∉ maximalIntegralCurveInterval Z x}
  let F (n : ℕ) (x : M) := ENNReal.ofReal |η n x|
  have hF (n : ℕ) : Measurable (F n) := (sη n).continuous.abs.measurable.ennreal_ofReal
  have lim : ∀ᵐ x ∂μ.restrict B, liminf (fun n => F n x) atTop = f x := by
    filter_upwards [ae_restrict_of_ae exhaust] with x hx
    exact hx.liminf_eq
  have fatou := lintegral_liminf_le (μ := μ.restrict B) (u := atTop) hF
  have eqn := lintegral_congr_ae lim
  rw [eqn] at fatou
  exact fatou.trans (liminf_le_liminf (Eventually.of_forall fun n =>
    maximal_backward_cutoff_mass_loss Z smooth (η n) (sη n) (compact n) μ ν ha transport))

/-- The distinguished measure gives zero mass to backward nonsurvivors once
smooth compact cutoffs exhaust its terminal slice and their true directional
spacetime costs vanish. No full-measure or endpoint-exit assumption is used. -/
theorem maximal_backward_survival_ae_of_cutoff_cost
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (μ : Measure M) [SFinite μ] (ν : ℝ → Measure M) {a : ℝ} (ha : a ≤ 0)
    (transport : ∀ r ∈ Icc a 0,
      Measure.map (fun x => maximalIntegralCurve Z x r)
        (μ.restrict {x | r ∈ maximalIntegralCurveInterval Z x}) ≤ ν r)
    (η : ℕ → M → ℝ) (sη : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (η n))
    (compact : ∀ n, HasCompactSupport (η n))
    (exhaust : ∀ᵐ x ∂μ, Tendsto (fun n => η n x) atTop (𝓝 1))
    (small : Tendsto (fun n => ∫⁻ r in Icc a 0,
      ∫⁻ y, ENNReal.ofReal |mvfderiv I (η n) y (Z y)| ∂ν r) atTop (𝓝 0)) :
    μ {x | a ∉ maximalIntegralCurveInterval Z x} = 0 := by
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => ENNReal.ofReal |η n x|) atTop (𝓝 1) := by
    filter_upwards [exhaust] with x hx
    simpa only [abs_one, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hx.abs
  have bound := maximal_backward_cutoff_limit_mass_le Z smooth μ ν ha transport
    η sη compact (fun _ => 1) lim
  have zero := bound.trans_eq small.liminf_eq
  exact le_antisymm (by simpa using zero) zero_le

end RicciFlow.VolumeDichotomy
