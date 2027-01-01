/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass

/-! # Signed compact heat tests on the original slice metrics

The positive and negative parts are tested on the same compact set. The
compact-mass theorem applies even when its boundary has positive volume.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Signed test integrals converge with the changing chart volume on every
fixed compact set, for any locally uniformly convergent signed integrands. -/
theorem closedLine_signed_chart_integral_tendsto
    (g : ℕ → SmoothRiemannianMetric (𝓡 d) M) (g₀ : SmoothRiemannianMetric (𝓡 d) M)
    (hg : ∀ C : Set M, IsCompact C → MetricCPConvergenceOn C 0 g g₀ g₀)
    (f : ℕ → M → ℝ) (v : M → ℝ) (hf : ∀ᶠ i in atTop, Continuous (f i))
    (hv : TendstoLocallyUniformly f v atTop) {C : Set M} (hC : IsCompact C) :
    Tendsto (fun i => ∫ x in C, f i x ∂riemannianVolumeMeasure (𝓡 d) M (g i)) atTop
      (𝓝 (∫ x in C, v x ∂riemannianVolumeMeasure (𝓡 d) M g₀)) := by
  let V (m : SmoothRiemannianMetric (𝓡 d) M) := riemannianVolumeMeasure (𝓡 d) M m
  let A (m : SmoothRiemannianMetric (𝓡 d) M) (u : M → ℝ) :=
    ((V m).withDensity (fun x => ENNReal.ofReal (u x))).real C
  have mass (m : SmoothRiemannianMetric (𝓡 d) M) (u : M → ℝ) (hu : Continuous u) :
      ∫ x in C, u x ∂V m = A m u - A m (-u) := by
    let : IsFiniteMeasureOnCompacts (V m) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts m
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hu.continuousOn.integrableOn_compact
      (μ := V m) hC)]
    simp only [A, Measure.real, withDensity_apply _ hC.measurableSet, Pi.neg_apply]
  have hn : ∀ᶠ i in atTop, Continuous (-(f i)) := hf.mono fun _ h => h.neg
  have h₁ := tendsto_real_withDensity_on_isCompact hg hf hv hC
  have h₂ := tendsto_real_withDensity_on_isCompact hg hn hv.neg hC
  rw [mass g₀ v (hv.continuous hf.frequently)]
  exact (h₁.sub h₂).congr' (hf.mono fun i hi => (mass (g i) (f i) hi).symm)

end RicciFlow.VolumeDichotomy
