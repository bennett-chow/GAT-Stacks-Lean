/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.HeatPotential
import RicciFlow.Analysis.Integration.EnergySlice
import RicciFlow.CheegerJiangNaber.Entropy.LocalEnergyDrop

/-! The first sharp-regularization step: a real time slice of the actual
heat potential has full corrected energy controlled by entropy pinching.
The coefficient 16 follows from the displayed averaging argument; the paper's
intermediate coefficient 8 is recorded as a correspondence issue. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian.BonnetMyers
open RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual integrated corrected-energy budget gives a time slice with the
full heat-potential energy. Neither a time slice nor its spatial energy is
supplied as an input. -/
theorem PositiveHeatKernel.exists_heatPotential_slice (K : PositiveHeatKernel g)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (hφ0 : ∀ y, 0 ≤ φ y) (δ : ℝ) {t η : ℝ} (ht : 0 < t) (x : M)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hbudget : (∫ s in t..2 * t, 2 * s *
      localizedCorrectedDissipation g (Module.finrank ℝ E) K.density φ δ s x) ≤ η) :
    ∃ s ∈ Icc t (2 * t),
      (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ
        (heatPotential (Module.finrank ℝ E) K.density s x) y * φ y
          ∂kernelMeasure g K.density s x) ≤ 16 * η := by
  have hD := (K.correctedDissipation_continuousOn hφ hc δ x).mono
    (fun s (hs : s ∈ Icc t (2 * t)) => ht.trans_le hs.1)
  have hD0 (s : ℝ) (hs : s ∈ Icc t (2 * t)) :
      0 ≤ localizedCorrectedDissipation g (Module.finrank ℝ E) K.density φ δ s x :=
    (localizedHessianDefectEnergy_nonneg g _ K.density hφ0 s x).trans
      (K.hessianEnergy_le_correctedDissipation hφ hc hφ0 δ hRic (ht.trans_le hs.1) x)
  obtain ⟨s, hs, _hsmall, hscaled⟩ := exists_weighted_energy_slice ht hD hD0 hbudget
  refine ⟨s, hs, ?_⟩
  rw [K.integral_sharpPoissonEnergy_heatPotential _ δ φ (ht.trans_le hs.1) x]
  exact hscaled

/-- The previously proved entropy-drop inequality supplies the budget in the
time-slice theorem, with the source's actual entropy times t and 2t. -/
theorem PositiveHeatKernel.exists_heatPotential_slice_of_entropy_drop
    (K : PositiveHeatKernel g) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (C : ℝ) (x : M)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hInt : ∀ s ∈ Icc t (2 * t), IntervalIntegrable
      (fun r => 4 * r * ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
        localizedGradientEnergy g (Module.finrank ℝ E) K.density φ r x) volume 0 s)
    (hboundary : ∀ s ∈ Icc t (2 * t),
      (∫ y, pointedEntropyDensity g (Module.finrank ℝ E) K.density s x y *
        laplacian (LeviCivita g) g φ y ∂kernelMeasure g K.density s x) ≤
          C * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * s))) :
    ∃ s ∈ Icc t (2 * t),
      (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ
        (heatPotential (Module.finrank ℝ E) K.density s x) y * φ y
          ∂kernelMeasure g K.density s x) ≤
        16 * |localPointedEntropy g (Module.finrank ℝ E) K.density φ δ C t x -
          localPointedEntropy g (Module.finrank ℝ E) K.density φ δ C (2 * t) x| := by
  apply K.exists_heatPotential_slice hφ hc hφ0 δ ht x hRic
  exact (K.integral_correctedDissipation_le_localEntropy_drop
    hφ hc hδ ht (by linarith) C x hInt hboundary).trans (le_abs_self _)

end CheegerJiangNaber
