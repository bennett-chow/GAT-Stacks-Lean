/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.NormalizedHeatPotential

/-! A selected normalized heat potential with both actual preliminary estimates.
All domain, heat and noncollapse inputs remain explicit. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Integral.Measure Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The source's two preliminary estimates for the actual normalized heat
potential, before the Dirichlet Poisson correction. -/
theorem EntropyCutoff.exists_normalizedHeatPotential_estimates
    {p : M} {δ Ccut C : ℝ} (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {t v η : ℝ} (ht : 0 < t) (hv : 0 < v) (x : M)
    (hscale : ∀ s ∈ Icc t (2 * t), δ * (4 * Real.sqrt s) ≤ 1)
    (hinner : ∀ s ∈ Icc t (2 * t),
      riemannianBallOf g x (12 * Real.sqrt s) ⊆ riemannianBallOf g p δ⁻¹)
    (hlog : ∀ s ∈ Icc t (2 * t), ∀ y ∈ riemannianBallOf g x (12 * Real.sqrt s),
      GaussianLogBoundsAt g (Module.finrank ℝ E) K.density C s x y)
    (hvol : ∀ s ∈ Icc t (2 * t), v * s ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (12 * Real.sqrt s)))
    (hbudget : (∫ s in t..2 * t, 2 * s *
      localizedCorrectedDissipation g (Module.finrank ℝ E) K.density A.value δ s x) ≤ η) :
    let CE := 16 / (gaussianLowerCoefficient (Module.finrank ℝ E) C 12 * v)
    ∃ s ∈ Icc t (2 * t),
      ContMDiff I 𝓘(ℝ, ℝ) ∞
        (normalizedHeatPotential g (Module.finrank ℝ E) K.density s x) ∧
      (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ
        (normalizedHeatPotential g (Module.finrank ℝ E) K.density s x) y
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (12 * Real.sqrt s)]) ≤
          CE * η ∧
      (∫ y, (squaredDistanceDefect g
        (normalizedHeatPotential g (Module.finrank ℝ E) K.density s x) y) ^ 2
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (4 * Real.sqrt s)]) ≤
          (1024 * scalarDefectPoincareConstant (Module.finrank ℝ E) * (C + 72) * CE) *
            s ^ 2 * η := by
  dsimp only
  obtain ⟨s, hs, he⟩ := A.exists_heatPotential_average_le K hg hRic ht
    (show (0 : ℝ) < 12 by norm_num) hv x hinner hlog hvol hbudget
  have hs0 := ht.trans_le hs.1
  refine ⟨s, hs, K.normalizedHeatPotential_smooth _ hs0 x, ?_, ?_⟩
  · convert he using 1
    apply integral_congr_ae
    filter_upwards [] with y
    exact K.sharpPoissonEnergy_normalizedHeatPotential _ hs0 δ x y
  · have hb := K.normalizedHeatPotential_scalarDefect_le hg hn hδ hs0 hC
      (hscale s hs) x hRic (hlog s hs) he
    convert hb using 1
    ring

end CheegerJiangNaber
