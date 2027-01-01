/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashAverage
import RicciFlow.Bamler.Entropy.KernelPotentialLower

/-! # Uniform original-source constants for the Gaussian-core entropy bound

The constant depends on dimension, the original pointed Nash floor and the
scaled scalar deficit. It is independent of the source flow, pole and age.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Manifold
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- The native heat-kernel estimate's dimensionless lower-potential constant. -/
def regularNashPotentialFloor (n : ℕ) (Y κ : ℝ) : ℝ :=
  max 0 (Y + Real.log (kernelBound n κ) + (n : ℝ) / 2 * Real.log (4 * Real.pi))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine source entropy floor and scalar bound supply the global
potential floor; only the Gaussian core and its probability tail remain. -/
theorem pointedNashEntropy_ge_neg_of_source_floor_core_and_tail
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s T Y κ ε : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (hκ : 0 ≤ κ) (hdeficit : -Rmin * (T - s) ≤ κ)
    (p : M) (hN : -Y ≤ pointedNashEntropy S.family.metric K s T p)
    {B : Set M} (hB : MeasurableSet B)
    (hcore : (Module.finrank ℝ E : ℝ) / 2 - ε ≤
      ∫ y in B, kernelPotential S.family.metric K s T p y
        ∂conjugateKernelMeasure S.family.metric K T p s)
    (htail : (conjugateKernelMeasure S.family.metric K T p s).real Bᶜ ≤ ε) :
    -(regularNashPotentialFloor (Module.finrank ℝ E) Y κ + 1) * ε ≤
      pointedNashEntropy S.family.metric K s T p := by
  apply pointedNashEntropy_ge_neg_of_core_and_tail hK has hsT hTb p hB
    (le_max_left 0 _) _ hcore htail
  exact Eventually.of_forall (kernelPotential_ge_neg_entropy_bound S hS hK hg hflow hcarrier
    has hsT hTb hn Rmin hR κ hκ hdeficit p hN)

/-- Uniform dimension/entropy/scalar constants bound the literal shrinking
age average on one original closed row. Bad sample ages may be null. -/
theorem pointedNashEntropy_half_age_average_ge_neg_of_source_floor
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T τ Y κ ε : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hT : T ≤ b) (hτ : 0 < τ) (hadmit : τ ≤ T - a)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ ξ ∈ Icc (τ / 2) τ, ∀ y, Rmin ≤ metricScalarAt (S.family.metric (T - ξ)) y)
    (hκ : 0 ≤ κ) (hdeficit : -Rmin * τ ≤ κ) (p : M)
    (hN : ∀ ξ ∈ Icc (τ / 2) τ, -Y ≤ pointedNashEntropy S.family.metric K (T - ξ) T p)
    (B : ℝ → Set M) (hB : ∀ ξ, MeasurableSet (B ξ))
    (hcoretail : ∀ᵐ ξ ∂volume.restrict (Icc (τ / 2) τ),
      ((Module.finrank ℝ E : ℝ) / 2 - ε ≤
        ∫ y in B ξ, kernelPotential S.family.metric K (T - ξ) T p y
          ∂conjugateKernelMeasure S.family.metric K T p (T - ξ)) ∧
      (conjugateKernelMeasure S.family.metric K T p (T - ξ)).real (B ξ)ᶜ ≤ ε) :
    -(regularNashPotentialFloor (Module.finrank ℝ E) Y κ + 1) * ε ≤
      (2 / τ) * ∫ ξ in (τ / 2)..τ, pointedNashEntropy S.family.metric K (T - ξ) T p := by
  apply pointedNashEntropy_half_age_average_ge_neg_of_core_and_tail hK hg hT hτ hadmit p B hB
    (le_max_left 0 _)
  filter_upwards [hcoretail, ae_restrict_mem measurableSet_Icc] with ξ hξ hξage
  have hξpos : 0 < ξ := by linarith [hξage.1]
  have hd : -Rmin * (T - (T - ξ)) ≤ κ := by
    rw [sub_sub_cancel]
    by_cases hRm : Rmin ≤ 0
    · exact (mul_le_mul_of_nonneg_left hξage.2 (neg_nonneg.mpr hRm)).trans hdeficit
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hξpos.le).trans hκ
  refine ⟨?_, hξ⟩
  exact Eventually.of_forall (kernelPotential_ge_neg_entropy_bound S hS hK hg hflow hcarrier
    (by linarith [hξage.2]) (by linarith) hT hn Rmin (hR ξ hξage) κ hκ hd p (hN ξ hξage))

end RicciFlow.VolumeDichotomy.Closing
