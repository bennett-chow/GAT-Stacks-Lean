/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeClassifiedSlab
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleScale
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeCluster

/-! # Two three-distance tests isolate the full round cylindrical tangent

Assume subsequential compactness into the measured nonflat models of BCDMZ
Proposition 3.1. The exceptional times in the native weak tangent relation
are allowed to move. The two slab observations are continuous in the source
scale and their cluster sets are finite. Each therefore takes the round
tangent's value in the limit on every cofinal sequence. The small and large
tests jointly exclude all remaining alternatives.
-/
open Set Filter Real MeasureTheory Bamler MetricFlow
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u v
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
  (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
  (t : Iio (0 : ℝ)) (p : X) (hμ : Continuous (backwardProbabilityIn e t p))

/-- Every cofinal scale sequence has a genuine pointed tangent subsequence
in a specified class of measured flows. -/
def HasCofinalTangentSubsequences (P : MetricFlowPair.{u} (Iic (0 : ℝ)) → Prop) : Prop :=
  ∀ s : ℕ → Ioi (0 : ℝ), Tendsto (fun n => (s n : ℝ)) atTop atTop →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)),
      P Q ∧ F.IsTangentFlowAlong t (e t p) Q (fun n => reciprocalBlowdownScale (s (σ n)))

/-- Compactness into the four measured alternatives. Different sequences
may select different alternatives and different tangent flows. -/
def HasTriangleSlabCompactness (R₁ R₂ : MeasuredHalfPlaneModel.{v}) : Prop :=
  HasCofinalTangentSubsequences e t p (HasClassifiedTriangleSlab R₁ R₂)

private def positiveScale (z : ℝ) : Ioi (0 : ℝ) :=
  ⟨max z 1, (by norm_num : (0:ℝ) < 1).trans_le (le_max_right ..)⟩

private def physicalProbe (D : ℝ≥0) (s : Ioi (0 : ℝ)) : ℝ :=
  ∫ u in triangleSlab, sliceTripleDistanceProbe
    (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale s))
    (triangleWindowTest D) (roundSlabMultiplier (-1)) u

include hd hμ in
/-- A genuine weak tangent determines the limit of its two-window observation
whenever the limiting normalized slab is integrable. -/
theorem tendsto_windowSlabProbe_of_tangent {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {s : ℕ → Ioi (0 : ℝ)} (hq : F.IsTangentFlowAlong t (e t p) Q
      (fun n => reciprocalBlowdownScale (s n))) (D : ℝ≥0)
    (hi : IntegrableOn (sliceTripleDistanceProbe Q (triangleWindowTest D)
      (roundSlabMultiplier (-1))) triangleSlab) :
    Tendsto (fun n => ∫ u in triangleSlab, sliceTripleDistanceProbe
      (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale (s n)))
      (triangleWindowTest D) (roundSlabMultiplier (-1)) u) atTop (𝓝 (windowSlabProbe Q D)) := by
  let c := roundSlabMultiplier (-1)
  have hc : Continuous c := continuous_roundSlabMultiplier (by norm_num)
  have hbound (u : ℝ) : |c u| ≤ 1 := by
    change |(√(-min u (-1)))⁻¹| ≤ 1
    have hx : 1 ≤ -min u (-1) := by linarith [min_le_right u (-1)]
    have hs : 1 ≤ √(-min u (-1)) := Real.one_le_sqrt.mpr hx
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact (inv_le_one₀ (by linarith)).mpr hs
  apply tendsto_slabTripleDistanceProbe_of_isTangentFlowAlong hq (T := 2) (by norm_num)
    measurableSet_Ioc (fun u hu => ⟨hu.1.le, hu.2.trans (by norm_num)⟩)
    (triangleWindowTest D) (lipschitzWith_triangleWindowTest D) c (M := 1) (by norm_num)
    (fun u _ => hbound u) _ hi
  exact fun n => integrableOn_reciprocal_sliceTripleDistanceProbe e hd t p hμ
    (triangleWindowTest D) c hc (s n) (by norm_num)

include hd hμ in
/-- A countable set of model values for one continuous scale observation fixes
its value at infinity once one cofinal reference sequence is given. -/
theorem window_tendsto_of_countable_model_values
    {P : MetricFlowPair.{u} (Iic (0 : ℝ)) → Prop} (hc : HasCofinalTangentSubsequences e t p P)
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (h₀ : IsRoundShrinkingCylinder Q₀)
    {s₀ : ℕ → Ioi (0 : ℝ)} (hs₀ : Tendsto (fun n => (s₀ n : ℝ)) atTop atTop)
    (hq₀ : F.IsTangentFlowAlong t (e t p) Q₀ (fun n => reciprocalBlowdownScale (s₀ n)))
    (D : ℝ≥0) (V : Set ℝ) (hV : V.Countable)
    (hvalues : ∀ Q, P Q → IntegrableOn (sliceTripleDistanceProbe Q
      (triangleWindowTest D) (roundSlabMultiplier (-1))) triangleSlab ∧ windowSlabProbe Q D ∈ V)
    (s : ℕ → Ioi (0 : ℝ))
    (hs : Tendsto (fun n => (s n : ℝ)) atTop atTop) :
    Tendsto (fun n => ∫ u in triangleSlab, sliceTripleDistanceProbe
      (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale (s n)))
      (triangleWindowTest D) (roundSlabMultiplier (-1)) u) atTop (𝓝 (windowSlabProbe Q₀ D)) := by
  let f := physicalProbe e t p D ∘ positiveScale
  have hpos : Continuous positiveScale := by
    apply Continuous.subtype_mk
    exact continuous_id.max continuous_const
  have hf : Continuous f := (continuous_reciprocal_slabTripleDistanceProbe e hd t p hμ
    (triangleWindowTest D) _ (continuous_roundSlabMultiplier (by norm_num)) (by norm_num)
    (by norm_num : (-1 : ℝ) < 0)).comp hpos
  have hcof (r : ℕ → Ioi (0 : ℝ)) (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop) :
      (fun n => f (r n)) =ᶠ[atTop] physicalProbe e t p D ∘ r := by
    filter_upwards [hr.eventually_ge_atTop 1] with n hn
    exact congrArg (physicalProbe e t p D) (Subtype.ext (max_eq_left hn))
  have hround := tendsto_windowSlabProbe_of_tangent e hd t p hμ hq₀ D (round_windowSlabProbe h₀ D).1
  have hall : Tendsto f atTop (𝓝 (windowSlabProbe Q₀ D)) := by
    apply tendsto_scale_probe_of_subsequential_models hf.continuousOn (D := V)
      hV _ (fun n => (s₀ n : ℝ)) hs₀ (hround.congr' (hcof s₀ hs₀).symm)
    intro r hr
    let z := positiveScale ∘ r
    have hz : Tendsto (fun n => (z n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_max_left (r n) 1) hr
    obtain ⟨σ, hσ, Q, hQ, hq⟩ := hc z hz
    obtain ⟨hi, hval⟩ := hvalues Q hQ
    exact ⟨σ, hσ, _, hval, tendsto_windowSlabProbe_of_tangent e hd t p hμ hq D hi⟩
  exact (hall.comp hs).congr' (hcof s hs)

include hd hμ in
/-- Every scale sequence has the round reference value for each window
whose width is at least the diameter of every normalized proper quotient. -/
theorem classified_window_tendsto
    {R₁ R₂ : MeasuredHalfPlaneModel.{v}} (hc : HasTriangleSlabCompactness e t p R₁ R₂)
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (h₀ : IsRoundShrinkingCylinder Q₀)
    {s₀ : ℕ → Ioi (0 : ℝ)} (hs₀ : Tendsto (fun n => (s₀ n : ℝ)) atTop atTop)
    (hq₀ : F.IsTangentFlowAlong t (e t p) Q₀ (fun n => reciprocalBlowdownScale (s₀ n)))
    (D : ℝ≥0) (hD : π ≤ D) (s : ℕ → Ioi (0 : ℝ))
    (hs : Tendsto (fun n => (s n : ℝ)) atTop atTop) :
    Tendsto (fun n => ∫ u in triangleSlab, sliceTripleDistanceProbe
      (F.rescaledPointedPair t (e t p) (reciprocalBlowdownScale (s n)))
      (triangleWindowTest D) (roundSlabMultiplier (-1)) u) atTop (𝓝 (windowSlabProbe Q₀ D)) := by
  let V : Set ℝ := {windowSlabProbe Q₀ D, 0,
    tripleDistanceProbe (triangleWindowTest D) 1 R₁.probability,
    tripleDistanceProbe (triangleWindowTest D) 1 R₂.probability}
  exact window_tendsto_of_countable_model_values e hd t p hμ hc h₀ hs₀ hq₀ D V (by simp [V])
    (fun _ h => h.window_values h₀ D hD) s hs

include hd hμ in
/-- From one round tangent plus compactness into the measured nonflat
classification, every cofinal sequence admits a round tangent subsequence. -/
theorem round_tangent_subsequence_of_classified_compactness
    {R₁ R₂ : MeasuredHalfPlaneModel.{v}} (hc : HasTriangleSlabCompactness e t p R₁ R₂)
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (h₀ : IsRoundShrinkingCylinder Q₀)
    {s₀ : ℕ → Ioi (0 : ℝ)} (hs₀ : Tendsto (fun n => (s₀ n : ℝ)) atTop atTop)
    (hq₀ : F.IsTangentFlowAlong t (e t p) Q₀ (fun n => reciprocalBlowdownScale (s₀ n)))
    (s : ℕ → Ioi (0 : ℝ)) (hs : Tendsto (fun n => (s n : ℝ)) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)),
      IsRoundShrinkingCylinder Q ∧
      F.IsTangentFlowAlong t (e t p) Q (fun n => reciprocalBlowdownScale (s (σ n))) := by
  obtain ⟨σ, hσ, Q, hQ, hq⟩ := hc s hs
  refine ⟨σ, hσ, Q, ?_, hq⟩
  have hv (D : ℝ≥0) (hD : π ≤ D) : windowSlabProbe Q D = windowSlabProbe Q₀ D :=
    tendsto_nhds_unique
      (tendsto_windowSlabProbe_of_tangent e hd t p hμ hq D (hQ.window_values h₀ D hD).1)
      ((classified_window_tendsto e hd t p hμ hc h₀ hs₀ hq₀ D hD s hs).comp hσ.tendsto_atTop)
  exact hQ.round_of_equal_windows h₀ (hv _ le_rfl)
    (hv _ (show π ≤ 2 * π by linarith [Real.pi_pos]))

end
end BryantBlueprint.SphericalEnd
