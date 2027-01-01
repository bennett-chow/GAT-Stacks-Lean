/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.HeatPoissonSupBound
import RicciFlow.CheegerJiangNaber.Sharp.ObservationScale
import RicciFlow.CheegerJiangNaber.Sharp.SelectedTimeTransfer

/-! One actual heat-Poisson witness satisfies the frozen source-ball outputs
after deriving the observation geometry. Heat bounds, a small numerical
dissipation budget and preliminary distance approximation remain explicit. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure
  Analysis.Parabolic.TensorSpectral Integral.L2 Analysis.Sobolev.IntrinsicLp
open RicciFlow.Analysis.Elliptic RicciFlow.Geometry.Operator

/-- A common output coefficient depending only on dimension, the Gaussian
constant and the observation-volume coefficient. -/
def heatPoissonRegularizationConstant (n : ℕ) (C v : ℝ) : ℝ :=
  let CE := 16 / (gaussianLowerCoefficient n C 12 * v)
  let CV := Real.exp ((n - 1 : ℕ) : ℝ) * 3 ^ n
  let CG := 16 * n * dirichletPoincareConstant n * CV * CE
  let CW := 256 * n * dirichletPoincareConstant n ^ 2 * CV * CE
  let CQ := 1024 * scalarDefectPoincareConstant n * (C + 72) * CE
  let F0 := 16 * (C + 8)
  let CH := 2 * constantPoissonGradientBound n * (F0 + CG)
  let CD := Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n
  let CS := CD * (2 * CQ + 8 * (CH + F0) * CG + 64 * CW)
  selectedPoissonConstant n (poissonFullAverageConstant n * CV * CE) CS CH

/-- Positivity of the output coefficient in positive dimension. -/
theorem heatPoissonRegularizationConstant_pos {n : ℕ} (hn : 1 ≤ n)
    {C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v) :
    0 < heatPoissonRegularizationConstant n C v := by
  have hCE := div_pos (by norm_num : (0 : ℝ) < 16)
    (mul_pos (gaussianLowerCoefficient_pos n C 12) hv)
  have hP := dirichletPoincareConstant_pos n
  have hQ := scalarDefectPoincareConstant_pos n
  have hG := constantPoissonGradientBound_pos n
  have hF := poissonFullAverageConstant_pos (by omega : 1 ≤ n)
  unfold heatPoissonRegularizationConstant
  apply selectedPoissonConstant_pos n <;> positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Large-scale noncollapse discharges the observation geometry, and the
same selected heat-Poisson potential satisfies all five frozen source-ball
outputs. The heat-to-distance comparison and small dissipation budget are
explicit analytic prerequisites. -/
theorem EntropyCutoff.exists_sharpPoisson_of_heat_bounds [BoundarylessManifold I M]
    {p : M} {δ Ccut C v r ε η : ℝ} (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hv : 0 < v) (hr : 0 < r) (hε : 0 < ε)
    (hsmall : δ ≤ observationScaleThreshold (Module.finrank ℝ E) v)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p δ⁻¹))
    {x : M} (hsub : riemannianBallOf g x r ⊆ riemannianBallOf g p 5)
    (hlog : ∀ s ∈ Icc (r ^ 2) (2 * r ^ 2), ∀ y ∈ riemannianBallOf g x (12 * Real.sqrt s),
      GaussianLogBoundsAt g (Module.finrank ℝ E) K.density C s x y)
    (hη : η ∈ Icc 0 1)
    (hsmallη : η ≤ heatPoissonCorrectionThreshold (Module.finrank ℝ E) C
      (observationVolumeCoefficient (Module.finrank ℝ E) v) (ε / 4))
    (hbudget : (∫ s in r ^ 2..2 * r ^ 2, 2 * s *
      localizedCorrectedDissipation g (Module.finrank ℝ E) K.density A.value δ s x) ≤ η)
    (hmodel : ∀ s ∈ Icc (r ^ 2) (2 * r ^ 2), ∀ y ∈ riemannianBallOf g x (2 * r),
      |normalizedHeatPotential g (Module.finrank ℝ E) K.density s x y -
        (riemannianEDistOf g x y).toReal ^ 2| ≤ (ε / 2) * r ^ 2) :
    ∃ h : M → ℝ, IsSharpPoissonRegularization g (Module.finrank ℝ E) δ ε
      (heatPoissonRegularizationConstant (Module.finrank ℝ E) C
        (observationVolumeCoefficient (Module.finrank ℝ E) v)) r x (ENNReal.ofReal η) h := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let n := Module.finrank ℝ E
  let vobs := observationVolumeCoefficient n v
  have hvobs : 0 < vobs := observationVolumeCoefficient_pos (by omega) hv
  have hgeo := (observationScale_geometry g hg hδ hv hr hsmall hRic p hvol hsub).2
  have hlocal := observationScale_volume_lower g hg hδ hv hr hsmall hRic p hvol hsub
  let CE := 16 / (gaussianLowerCoefficient n C 12 * vobs)
  let CV := Real.exp ((n - 1 : ℕ) : ℝ) * 3 ^ n
  let CG := 16 * n * dirichletPoincareConstant n * CV * CE
  let CW := 256 * n * dirichletPoincareConstant n ^ 2 * CV * CE
  let CQ := 1024 * scalarDefectPoincareConstant n * (C + 72) * CE
  let F0 := 16 * (C + 8)
  let CH := 2 * constantPoissonGradientBound n * (F0 + CG)
  let CD := Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n
  let CS := CD * (2 * CQ + 8 * (CH + F0) * CG + 64 * CW)
  have hCE : 0 < CE := div_pos (by norm_num) (mul_pos (gaussianLowerCoefficient_pos n C 12) hvobs)
  have hP := dirichletPoincareConstant_pos n
  have hQ := scalarDefectPoincareConstant_pos n
  have hG := constantPoissonGradientBound_pos n
  have hF := poissonFullAverageConstant_pos (by omega : 1 ≤ n)
  have hCV : 0 < CV := by dsimp only [CV]; positivity
  have hCG : 0 ≤ CG := by dsimp only [CG]; positivity
  have hCW : 0 ≤ CW := by dsimp only [CW]; positivity
  have hCQ : 0 ≤ CQ := by dsimp only [CQ]; positivity
  have hF0 : 0 ≤ F0 := by dsimp only [F0]; positivity
  have hCH : 0 ≤ CH := by dsimp only [CH]; positivity
  have hCS : 0 ≤ CS := by dsimp only [CS, CD]; positivity
  obtain ⟨s, hs, u, h, hhs, _hhu, hΔ, hE, hgrad, hdefect, hcorr⟩ :=
    A.exists_heatPoisson_uniformCorrection K hg hn hδ.le hC hRic
      (sq_pos_of_pos hr) hvobs (by positivity : 0 < ε / 4) x
      (fun s hs => (hgeo s hs).1) (fun s hs => (hgeo s hs).2.1) hlog hlocal
      (fun s hs => (hgeo s hs).2.2) hη hsmallη hbudget
  refine ⟨h, ?_⟩
  have hscale : δ * (2 * Real.sqrt s) ≤ 1 := by
    nlinarith only [(hgeo s hs).1, mul_nonneg hδ.le (Real.sqrt_nonneg s)]
  exact isSharpPoissonRegularization_of_selected_time g hg hδ.le hr hε.le hη.1
    (by positivity : 0 ≤ poissonFullAverageConstant n * CV * CE) hCS hCH
    hs hscale hRic x hhs hΔ hE hdefect hgrad hcorr (hmodel s hs)

end CheegerJiangNaber
