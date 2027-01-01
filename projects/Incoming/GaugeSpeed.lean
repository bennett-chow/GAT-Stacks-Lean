/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the affine reference gauge.
-/
import GaugeRatio
import GaugePotential

/-! # The same scalar solution in the affine reference gauge -/

noncomputable section
open Set Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "II" => 𝓘(ℝ, F)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Time differentiation sees b, but the time independent a drops out. -/
theorem gauge_deriv (a b : C^∞⟮II, V; ℝ⟯) (φ : ℝ → C^∞⟮II, V; ℝ⟯)
    {T s : ℝ} (hs : s ∈ Ioo 0 T)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ)) (v : V) :
    deriv (fun t => gaugePotential a b φ t v) s = deriv (fun t => φ t v) s - b v := by
  have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × V => φ p.1 p.2) (s, v) :=
    hφ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ v⟩)
  have hv : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => φ t v) s :=
    hf.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
  have hd := (hv.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have he := (hd.sub_const (a v)).sub ((hasDerivAt_id' s).mul_const (b v))
  rw [one_mul] at he
  exact he.deriv

variable [IsManifold 𝓘(ℂ, F) ∞ V]

/-- The extra exponential from the volume cancels the one from the
derivative at each proper time. The measure can have infinite mass. -/
theorem gauge_speed (a b : C^∞⟮II, V; ℝ⟯) (φ : ℝ → C^∞⟮II, V; ℝ⟯)
    {T s : ℝ} (hs : s ∈ Ioo 0 T)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ)) (μ : Measure V) :
    μ.withDensity (fun v => ENNReal.ofReal (Real.exp (deriv (fun t => φ t v) s / 2))) =
    (gaugeVolume μ b).withDensity
      (fun v => ENNReal.ofReal (Real.exp (deriv (fun t => gaugePotential a b φ t v) s / 2))) := by
  let u := fun v => deriv (fun t => φ t v) s
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro v
    have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
        (fun p : ℝ × V => φ p.1 p.2) (s, v) :=
      hφ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ v⟩)
    exact (Pro.MovingMass.contMDiffAt_time_deriv hf).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have hb := b.contMDiff.continuous
  have h₁ := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (hb.div_const 2)).measurable
  have h₂ := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp ((hu.sub hb).div_const 2)).measurable
  simp only [gauge_deriv a b φ hs hφ]
  unfold gaugeVolume
  erw [← withDensity_mul μ h₁ h₂]
  congr 1
  funext v
  change ENNReal.ofReal (Real.exp (u v / 2)) =
    ENNReal.ofReal (Real.exp (b v / 2)) * ENNReal.ofReal (Real.exp ((u v - b v) / 2))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show b v / 2 + (u v - b v) / 2 = u v / 2 by ring]

end MMPCheck
end
