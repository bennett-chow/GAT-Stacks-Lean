/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.HeatSlice
import RicciFlow.CheegerJiangNaber.Sharp.ParabolicAverage

/-! Combined sharp-regularization input: entropy dissipation selects a heat
potential whose actual normalized spatial full energy has a uniform bound. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine heat potential at a selected time has full corrected average
energy controlled uniformly by the dissipation budget. The chosen function is
still the preliminary heat potential, before solving the Poisson problem. -/
theorem EntropyCutoff.exists_heatPotential_average_le
    {p : M} {δ Ccut C : ℝ} (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g)
    (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {t R v η : ℝ} (ht : 0 < t) (hR : 0 < R) (hv : 0 < v) (x : M)
    (hinner : ∀ s ∈ Icc t (2 * t),
      riemannianBallOf g x (R * Real.sqrt s) ⊆ riemannianBallOf g p δ⁻¹)
    (hlog : ∀ s ∈ Icc t (2 * t), ∀ y ∈ riemannianBallOf g x (R * Real.sqrt s),
      GaussianLogBoundsAt g (Module.finrank ℝ E) K.density C s x y)
    (hvol : ∀ s ∈ Icc t (2 * t), v * s ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (R * Real.sqrt s)))
    (hbudget : (∫ s in t..2 * t, 2 * s *
      localizedCorrectedDissipation g (Module.finrank ℝ E) K.density A.value δ s x) ≤ η) :
    ∃ s ∈ Icc t (2 * t),
      (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ
        (heatPotential (Module.finrank ℝ E) K.density s x) y
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (R * Real.sqrt s)]) ≤
          (16 / (gaussianLowerCoefficient (Module.finrank ℝ E) C R * v)) * η := by
  obtain ⟨s, hs, he⟩ := K.exists_heatPotential_slice A.smooth A.compact_support
    A.nonneg δ ht x hRic hbudget
  have hs0 := ht.trans_le hs.1
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (heatPotential (Module.finrank ℝ E) K.density s x) := by
    unfold heatPotential
    exact contMDiff_const.mul (K.heatLogDensity_smooth _ hs0 x)
  refine ⟨s, hs, ?_⟩
  have hb := A.average_sharpPoissonEnergy_le_of_gaussian K hg hh hRic hs0 hR hv x
    (hinner s hs) (hlog s hs) (hvol s hs) he
  convert hb using 1
  ring

end CheegerJiangNaber
