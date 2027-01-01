/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianUniformPair
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianCurveMoment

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

/-- The actual backward-curve first moment has a coefficient depending only on
dimension, scaled source scalar deficit, genuine curve energy cap, age cap and
actual entropy floor. The Ricci solution interface and Gaussian are constructed
from the supplied closed flow; neither is an independent caller hypothesis. -/
theorem closedRicciKernel_curve_first_moment_le_of_scalar_floor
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
    {κ Y : ℝ} (hκ : 0 ≤ κ)
    (hR : ∀ y, -κ / ℓ ≤ metricScalarAt (g (T - ℓ)) y)
    (hN : -Y ≤ pointedNashEntropy g K (T - ℓ) T p) :
    (∫⁻ y, riemannianEDistOf (g (T - ℓ)) (γ ℓ) y
      ∂conjugateKernelMeasure g K T p (T - ℓ)) ≤
      ENNReal.ofReal (Real.sqrt (64 * max 0
        (Real.log (coarsePairGaussianCoefficient (Module.finrank ℝ E) κ) +
          max C 0 * H₀ / 3 + Y + (Module.finrank ℝ E : ℝ) / 2 +
          (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi))) * Real.sqrt ℓ) := by
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have has : a ≤ T - ℓ := by linarith only [hℓ.2]
  have hst : T - ℓ < T := by linarith only [hℓ.1]
  have hab : a < b := (has.trans_lt hst).trans_le hTb
  let D := RealTimeInterval.closed a b hab.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hg₀ : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) :=
    hclosed.locallySmooth a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab.le
  have hnew : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b) := ⟨hg₀, hclosed.equation⟩
  have hS : IsSolutionOn S := hnew.isSolutionOn (uniqueDiffOn_Icc hab)
  have hflow : Ioo a T ⊆ D.regular := fun q hq => ⟨hq.1, hq.2.trans_le hTb⟩
  have hgap : T - (T - ℓ) = ℓ := by ring
  have hpair (y : M) :
      K p T (γ ℓ) (T - ℓ) * K p T y (T - ℓ) ≤
        coarsePairGaussianCoefficient (Module.finrank ℝ E) κ *
          Real.exp (-2 * pointedNashEntropy g K (T - ℓ) T p) *
          ℓ ^ (-(Module.finrank ℝ E : ℝ)) *
          Real.exp (-(riemannianEDistOf (g (T - ℓ)) (γ ℓ) y).toReal ^ 2 /
            (64 * ℓ)) := by
    have hh := closedRicciKernel_pair_le_entropy_scaled_gaussian hclosed hab hK hdim
      has hst hTb hκ (by simpa only [hgap] using hR) p (γ ℓ) y
    simpa only [hgap] using hh
  exact actual_curve_kernel_first_moment_le_of_pair_gaussian S hS hflow hg₀ hK hℓ hℓH hTb
    p γ hcγ hγ₀ v hγ henergy (by norm_num)
    (coarsePairGaussianCoefficient_pos (Module.finrank ℝ E) κ) hN hpair

end RicciFlow.VolumeDichotomy
