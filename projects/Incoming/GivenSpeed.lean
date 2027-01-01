/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with the pointwise scalar flow equation.
-/
import CurveRatio

/-! # Measure and pointwise forms of the scalar equation

Use one interior metric as reference for the measure and for every
other metric. The factorial in the definition of the Kähler volume is
present on both sides of the measure identity.
-/

noncomputable section
open Set Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [FiniteDimensional ℂ F] [T2Space V] [SigmaCompactSpace V]

local notation "II" => 𝓘(ℝ, F)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Exponentiate the pointwise equation and multiply the reference
measure by the two densities. -/
theorem measure_of_speed (h g : SmoothRiemannianMetric II V) (R u : V → ℝ)
    (hR : Continuous R) (hp : ∀ v, 0 < R v)
    (hs : ∀ v, u v = 2 * Real.log (riemannianVolumeDensity h g v / R v)) :
    kahlerVolume g = (adaptedVolume h R).withDensity
      (fun v => ENNReal.ofReal (Real.exp (u v / 2))) := by
  let μ := riemannianVolumeMeasure II V h
  let d := riemannianVolumeDensity h g
  let c : ℝ := (Module.finrank ℂ F).factorial
  have hc : 0 < c := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : Continuous d := (riemannianVolumeDensity_contMDiff h g).continuous
  have he : (fun v => Real.exp (u v / 2)) = (fun v => d v / R v) := by
    funext v
    rw [hs v, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
      Real.exp_log (div_pos (riemannianVolumeDensity_pos h g v) (hp v))]
  have md : Measurable (fun v => ENNReal.ofReal (d v)) :=
    ENNReal.measurable_ofReal.comp hd.measurable
  have mc : Measurable (fun _ : V => ENNReal.ofReal c) := measurable_const
  have mR : Measurable (fun v => ENNReal.ofReal (c * R v)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul hR).measurable
  have mP : Measurable (fun v => ENNReal.ofReal (Real.exp (u v / 2))) := by
    apply ENNReal.measurable_ofReal.comp
    rw [he]
    exact (hd.div hR fun v => (hp v).ne').measurable
  unfold kahlerVolume adaptedVolume
  rw [riemannianVolumeMeasure_eq_withDensity h g, ← withDensity_mul μ md mc,
    ← withDensity_mul μ mR mP]
  congr 1
  funext v
  change ENNReal.ofReal (d v) * ENNReal.ofReal c =
    ENNReal.ofReal (c * R v) * ENNReal.ofReal (Real.exp (u v / 2))
  have hdv : 0 < d v := riemannianVolumeDensity_pos h g v
  rw [← ENNReal.ofReal_mul hdv.le, ← ENNReal.ofReal_mul (mul_pos hc (hp v)).le,
    congrFun he v, mul_assoc, mul_div_cancel₀ _ (hp v).ne', mul_comm]

/-- Compare the given volume and all the proper metrics against g τ. -/
def PointwiseVolume (T τ : ℝ) (g : ℝ → SmoothRiemannianMetric II V)
    (ν : Measure V) (φ : ℝ → V → ℝ) : Prop :=
  ∃ R : V → ℝ, Continuous R ∧ (∀ x, 0 < R x) ∧ ν = adaptedVolume (g τ) R ∧
    ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => φ s x)
      (2 * Real.log (riemannianVolumeDensity (g τ) (g t) x / R x)) t

/-- In either formulation the reference time may be chosen arbitrarily. -/
theorem pointwise_volume_iff {T τ : ℝ} (hτ : τ ∈ Ioo 0 T)
    (g : ℝ → SmoothRiemannianMetric II V) (ν : Measure V) (φ : ℝ → V → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ)) :
    PointwiseVolume T τ g ν φ ↔
      ∀ t ∈ Ioo 0 T, kahlerVolume (g t) = ν.withDensity
        (fun v => ENNReal.ofReal (Real.exp (deriv (fun s => φ s v) t / 2))) := by
  constructor
  · rintro ⟨R, hR, hp, rfl, hs⟩ t ht
    exact measure_of_speed (g τ) (g t) R (fun v => deriv (fun s => φ s v) t)
      hR hp fun v => (hs t ht v).deriv
  intro hν
  obtain ⟨R, hR, hp, he⟩ := curve_measure_ratio g ν φ hτ hφ (hν τ hτ)
  subst ν
  exact ⟨R, hR, hp, rfl, fun t ht =>
    scalar_speed_at (g τ) (g t) R hR hp φ ht hφ (hν t ht)⟩

end MMPCheck
end
