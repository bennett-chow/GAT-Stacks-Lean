/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorJoiningData
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrum

/-! # A single fixed spectral gap on the inner exterior ratio band -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One exterior threshold and one gap floor work for all later joining scales.
On b/w≤1/2 both the horizontal spectral gap and the horizontal Bianchi denominator
are bounded below. Potential regularity follows from the soliton identity. -/
theorem original_intrinsic_top_gap_floor_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ m F : ℝ, 0 < m ∧ 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
      let b := μ 1 + μ 2
      0 < normGradSqFun g f x ∧ 4*m ≤ metricScalarAt g x/2 ∧ 4*m ≤ μ 0 ∧ μ 0 ≤ 5 ∧
        (b/μ 0 ≤ 1/2 → m ≤ μ 0 - μ 2 ∧ 3*m ≤ μ 0 - b/2) := by
  obtain ⟨a,ha,hdata⟩ := original_signed_join_spectral_data_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  let η := min 1 (a/2)
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨F,hF,hrows⟩ := hdata η hη (min_le_left _ _)
  refine ⟨a/4,F,by positivity,hF,?_⟩
  intro x hf hS μ b
  obtain ⟨v,ν,hv,hON,hd,hu,hz,hsc,hw,hW,_,_,hcone⟩ := hrows x hf hS
  have he : μ = ν := signedPrincipalSpectrum_eq g x _ v ν hv hON hd hu hz
  have hr : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hF,hf,hS]
  dsimp only [b]
  rw [he]
  refine ⟨hr,by linarith only [hsc],by linarith only [hw],hW,?_⟩
  intro hratio
  have hb := (div_le_iff₀ (ha.trans_le hw)).mp hratio
  have heta : η ≤ a/2 := min_le_right _ _
  constructor <;> linarith only [hb,hcone,heta,hw]

end RicciFlow.VolumeDichotomy
