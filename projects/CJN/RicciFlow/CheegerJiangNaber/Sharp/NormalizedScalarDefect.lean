/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PotentialNormalization
import RicciFlow.CheegerJiangNaber.Sharp.PoincareUniform

/-! The normalized preliminary potential has a small actual scalar defect,
with a uniform dimension constant and the correct r² times gradient scaling. -/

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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Adding one quarter of the actual inner-ball mean gives the source's scalar
defect estimate. The triple-ball input and curvature-scale condition are explicit. -/
theorem average_normalizedPotential_scalarDefect_sq_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {δ r G η : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hscale : δ * r ≤ 1) (hG : 0 ≤ G) (x : M)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hgrad : ∀ y ∈ riemannianBallOf g x (3 * r), normGradSqFun g h y ≤ G)
    (henergy : (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ h y
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (3 * r)]) ≤ η) :
    let μ := riemannianVolumeMeasure I M g
    let c := ∫ y, squaredDistanceDefect g h y ∂μ[|riemannianBallOf g x r]
    (∫ y, (squaredDistanceDefect g (normalizedPotential h c) y) ^ 2
      ∂μ[|riemannianBallOf g x r]) ≤
        4 * scalarDefectPoincareConstant (Module.finrank ℝ E) * r ^ 2 * G * η := by
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  let c := ∫ y, squaredDistanceDefect g h y ∂μ[|riemannianBallOf g x r]
  have hη : 0 ≤ η := (integral_nonneg (fun y =>
    sharpPoissonEnergy_nonneg g (show 1 ≤ n by omega) δ hRic h y)).trans henergy
  have hP := average_scalarDefect_centered_sq_le g hg hn hh hδ hr hG x hRic hgrad henergy
  have hfactor := scalarDefectPoincareFactor_le n (by omega) hδ hr hscale
  calc
    (∫ y, (squaredDistanceDefect g (normalizedPotential h c) y) ^ 2
        ∂μ[|riemannianBallOf g x r]) =
        ∫ y, (squaredDistanceDefect g h y - c) ^ 2 ∂μ[|riemannianBallOf g x r] := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp only
        rw [squaredDistanceDefect_normalizedPotential g hh c y])
    _ ≤ 4 * scalarDefectPoincareFactor n δ r * G * η := hP
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_right hfactor
        (show 0 ≤ 4 * G * η by positivity)
      nlinarith only [hb]

end CheegerJiangNaber
