/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted recovery of the prescribed volume on a proper slice.
-/
import TimeMeasure

/-! # The volume ratio at an interior time

Read the measure equation backwards at one proper time. Multiplication
by the reciprocal exponential recovers the prescribed measure with the
same factorial normalization in every complex dimension.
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

/-- Take the reference metric from the given family. The inverse weight
recovers ν without any separate finiteness or regularity hypothesis on ν. -/
theorem curve_measure_ratio (g : ℝ → SmoothRiemannianMetric II V) (ν : Measure V)
    (φ : ℝ → V → ℝ) {T τ : ℝ} (hτ : τ ∈ Ioo 0 T)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ))
    (he : kahlerVolume (g τ) = ν.withDensity
      (fun v => ENNReal.ofReal (Real.exp (deriv (fun s => φ s v) τ / 2)))) :
    ∃ R : V → ℝ, Continuous R ∧ (∀ v, 0 < R v) ∧ ν = adaptedVolume (g τ) R := by
  let u := fun v => deriv (fun s => φ s v) τ
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro v
    have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
        (fun a : ℝ × V => φ a.1 a.2) (τ, v) :=
      hφ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hτ, mem_univ v⟩)
    exact (Pro.MovingMass.contMDiffAt_time_deriv hf).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  let R := fun v => Real.exp (-(u v / 2))
  have hR : Continuous R := Real.continuous_exp.comp (hu.div_const 2).neg
  refine ⟨R, hR, fun _ => Real.exp_pos _, ?_⟩
  let P := fun v => ENNReal.ofReal (Real.exp (u v / 2))
  let W := fun v => ENNReal.ofReal (R v)
  have mP : Measurable P :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (hu.div_const 2)).measurable
  have mW : Measurable W := ENNReal.measurable_ofReal.comp hR.measurable
  have hone : P * W = 1 := by
    funext v
    change ENNReal.ofReal (Real.exp (u v / 2)) * ENNReal.ofReal (Real.exp (-(u v / 2))) = 1
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  change kahlerVolume (g τ) = ν.withDensity P at he
  calc
    ν = (kahlerVolume (g τ)).withDensity W := by
      rw [he, ← withDensity_mul ν mP mW, hone, withDensity_one]
    _ = adaptedVolume (g τ) R := by
      let c : ℝ := (Module.finrank ℂ F).factorial
      have hc : 0 < c := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have mc : Measurable (fun _ : V => ENNReal.ofReal c) := measurable_const
      unfold kahlerVolume adaptedVolume
      rw [← withDensity_mul _ mc mW]
      congr 1
      funext v
      exact (ENNReal.ofReal_mul hc.le).symm

end MMPCheck
end
