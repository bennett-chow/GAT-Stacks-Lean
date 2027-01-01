/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorScalarMargin

/-! # The positive part of the scalar reaction tends uniformly to zero on the exterior band -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform upper decay for Qa on the entire exterior low-scalar band. This
supplies the unsigned leftover h(1−χ)QL close to the cylindrical switch. -/
theorem original_signed_scalar_reaction_eventually_le_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℝ, 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      calibrationOperator g f (halfScalarWeight g) x ≤ ε := by
  let η := min 1 (ε/32)
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨m,hm,hframe⟩ := original_signed_join_spectral_data_of_zero_avr hn hdim hzero
    κ hcompare hreg hexclude hvol
  obtain ⟨F₀,hF₀,hrow⟩ := hframe η hη (min_le_left _ _)
  obtain ⟨F₁,C,_,_,hreact⟩ := original_signed_scalar_reaction_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude
  obtain ⟨F₂,hF₂⟩ := eventually_atTop.1 (eventually_signedBandError_mul_le C hη)
  refine ⟨max F₀ (max F₁ F₂),hF₀.trans (le_max_left _ _),?_⟩
  intro x hx hS
  obtain ⟨v,μ,hv,hON,hd,hu,hz,_,hw,hW,_,hb,hc⟩ := hrow x
    ((le_max_left _ _).trans hx) hS
  have hh := (le_max_right _ _).trans hx
  have h := ((abs_le.mp (hreact x ((le_max_left _ _).trans hh) hS v hON hv μ hd)).2).trans
    (hF₂ _ ((le_max_right _ _).trans hh))
  have hwb : -5*η ≤ μ 0*(μ 1+μ 2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hb.le (hm.le.trans hw),
      mul_le_mul_of_nonneg_right hW hη.le]
  have huz : -5*η ≤ μ 1*μ 2 := by
    by_cases hzn : 0 ≤ μ 2
    · nlinarith only [mul_le_mul_of_nonneg_right (show -η ≤ μ 1 by linarith only [hc,hη]) hzn,
        mul_le_mul_of_nonneg_left (hz.trans hW) hη.le]
    · nlinarith only [hη.le,mul_nonneg_of_nonpos_of_nonpos (hu.trans (le_of_not_ge hzn))
        (le_of_not_ge hzn)]
  nlinarith only [h,hwb,huz,show η ≤ ε/32 from min_le_right _ _,hε]

end RicciFlow.VolumeDichotomy
