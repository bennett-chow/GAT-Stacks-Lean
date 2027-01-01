/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the scalar equation and its volume measures.
-/
import ScalarMeasure
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.Helpers.TimeDerivative

/-! # The measure equation in proper time

Differentiate only on the open time interval. Joint smoothness gives
the needed spatial continuity of the time derivative.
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

/-- Time differentiation and the measure identity suffice to give the
pointwise speed with the prescribed factor two, on the same time slice. -/
theorem scalar_speed_at (h g : SmoothRiemannianMetric II V)
    (R : V → ℝ) (hR : Continuous R) (hp : ∀ v, 0 < R v) (φ : ℝ → V → ℝ)
    {T s : ℝ} (hs : s ∈ Ioo 0 T)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ))
    (he : kahlerVolume g = (adaptedVolume h R).withDensity
      (fun v => ENNReal.ofReal (Real.exp (deriv (fun t => φ t v) s / 2)))) :
    ∀ v, HasDerivAt (fun t => φ t v)
      (2 * Real.log (riemannianVolumeDensity h g v / R v)) s := by
  let u := fun v => deriv (fun t => φ t v) s
  have hf (v : V) : ContMDiffAt (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun a : ℝ × V => φ a.1 a.2) (s, v) :=
    hφ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ v⟩)
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (Pro.MovingMass.contMDiffAt_time_deriv (hf v)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  intro v
  rw [← speed_of_measure h g R u hR hp hu he v]
  have hv : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => φ t v) s :=
    (hf v).comp s (contMDiffAt_id.prodMk contMDiffAt_const)
  exact (hv.contDiffAt.differentiableAt (by simp)).hasDerivAt

end MMPCheck
end
