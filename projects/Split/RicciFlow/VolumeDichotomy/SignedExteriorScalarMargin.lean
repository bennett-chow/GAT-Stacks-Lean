/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorJoiningData
import RicciFlow.VolumeDichotomy.SignedScalarReactionBound

/-! # Strict scalar reaction away from the rank-one locus and in the joining region -/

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

/-- One coefficient works before choosing the lower-trace threshold β, the point or the
ordered frame. This gives a fixed strict reaction gap where b/w ≥ t and a linear-in-b
negative reaction wherever the joining estimate gives b ≥ aδ/2. -/
theorem original_signed_scalar_margin_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ m : ℝ, 0 < m ∧ ∀ β : ℝ, 0 < β → ∃ F : ℝ, 11 ≤ F ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
      v 0 = potentialUnitNormal g f x →
      (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) →
      pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ →
      μ 1 ≤ μ 2 → μ 2 ≤ μ 0 →
      m ≤ metricScalarAt g x / 2 ∧ m ≤ μ 0 ∧
        (β ≤ μ 1 + μ 2 →
          calibrationOperator g f (halfScalarWeight g) x ≤ -m * (μ 1 + μ 2)) := by
  obtain ⟨s,hs,hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨Ft,A,hFt,_,htr⟩ := original_signed_projection_trace_bound_of_zero_avr hn hdim hzero
    κ hcompare hreg hexclude
  obtain ⟨Fs,C,_,_,hreact⟩ := original_signed_scalar_reaction_of_zero_avr hn hdim hzero
    κ hcompare hreg hexclude
  let m := s/12
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨m,hm,?_⟩
  intro β hβ
  obtain ⟨Fc,_,hcone⟩ := original_signed_lower_cone_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol (show 0 < β/2 by positivity)
  obtain ⟨F₁,h₁⟩ := eventually_atTop.1 (eventually_signedBandError_mul_le A
    (show 0 < s/4 by positivity))
  obtain ⟨F₂,h₂⟩ := eventually_atTop.1 (eventually_signedBandError_mul_le C
    (show 0 < m*β/2 by positivity))
  let F := max (max Ft Fs) (max Fc (max F₁ F₂))
  refine ⟨F,hFt.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x hx hS v μ hv hON hd hu hz
  have hFt' : Ft ≤ f x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hFs' : Fs ≤ f x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hFc' : Fc ≤ f x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have he : max F₁ F₂ ≤ f x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have ht := (htr x hFt' hS v hON hv).trans (h₁ _ ((le_max_left _ _).trans he))
  rw [hd,Matrix.trace_diagonal,Fin.sum_univ_three] at ht
  have hw : m ≤ μ 0 := by dsimp only [m]; linarith only [(abs_le.mp ht).2,hfloor x,hu,hz]
  refine ⟨by dsimp only [m]; linarith only [hfloor x,hs],hw,?_⟩
  intro hb
  have h := (hreact x hFs' hS v hON hv μ hd).trans (h₂ _ ((le_max_right _ _).trans he))
  have hlow := (hcone x hFc' hS v μ hv hON hd).1 1
  have hz0 : 0 ≤ μ 2 := by linarith only [hu,hb,hβ]
  have hwb := mul_le_mul_of_nonneg_right hw (hβ.le.trans hb)
  have hβw := mul_le_mul_of_nonneg_left hb (hm.le.trans hw)
  have hβm := mul_le_mul_of_nonneg_left hb hm.le
  nlinarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right hlow.le hz0,
    mul_le_mul_of_nonneg_left hz hβ.le,hwb,hβw,hβm]

end RicciFlow.VolumeDichotomy
