/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianPastBuffer
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianCurveUniform

/-! # Actual uniform curve moments without a supplied Gaussian envelope -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine moving-curve first moment, with both the Gaussian and its
source scalar floor discharged on a closed-flow slab with a physical past
buffer. Only the genuine curve energy and Nash lower bound remain analytic
inputs. -/
theorem closedRicciKernel_curve_first_moment_le_of_past_buffer
    {g : ℝ → SmoothRiemannianMetric I M} {a b T ℓ C H₀ : ℝ}
    (hclosed : RicciFlow.Geometry.IsRicciFlowOn g (Icc a b))
    (hdim : 2 ≤ Module.finrank ℝ E) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K)
    (hℓ : ℓ ∈ Ioc 0 (T - a)) (hℓH : ℓ ≤ H₀) (hTb : T ≤ b)
    (p : M) (γ : ℝ → M) (hcγ : Continuous γ) (hγ₀ : γ 0 = p)
    (v : (r : ℝ) → TangentSpace I (γ r))
    (hγ : ∀ r ∈ Ico 0 ℓ,
      HasMFDerivAt 𝓘(ℝ) I γ r ((1 : ℝ →L[ℝ] ℝ).smulRight (v r)))
    (henergy : ∀ r ∈ Ioo 0 ℓ,
      metricScalarAt (g (T - r)) (γ r) + (g (T - r)).inner (γ r) (v r) (v r) ≤ C)
    (hwarm : 2 * ℓ ≤ T - a) {Y : ℝ}
    (hN : -Y ≤ pointedNashEntropy g K (T - ℓ) T p) :
    (∫⁻ y, riemannianEDistOf (g (T - ℓ)) (γ ℓ) y
      ∂conjugateKernelMeasure g K T p (T - ℓ)) ≤
      ENNReal.ofReal (Real.sqrt (64 * max 0
        (Real.log (coarsePairGaussianCoefficient (Module.finrank ℝ E)
            ((Module.finrank ℝ E : ℝ) / 2)) +
          max C 0 * H₀ / 3 + Y + (Module.finrank ℝ E : ℝ) / 2 +
          (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi))) * Real.sqrt ℓ) := by
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  have hst : T - ℓ < T := by linarith only [hℓ.1]
  have hgap : T - (T - ℓ) = ℓ := by ring
  have hfloor : ∀ y, -((Module.finrank ℝ E : ℝ) / 2) / ℓ ≤
      metricScalarAt (g (T - ℓ)) y := by
    intro y
    have hh := closedRicciFlow_scalar_floor_of_past_buffer hclosed
      (by omega : 0 < Module.finrank ℝ E)
      hst hTb (by linarith only [hwarm]) y
    simpa only [hgap] using hh
  exact closedRicciKernel_curve_first_moment_le_of_scalar_floor hclosed hdim hK
    hℓ hℓH hTb p γ hcγ hγ₀ v hγ henergy (by positivity) hfloor hN

end RicciFlow.VolumeDichotomy
