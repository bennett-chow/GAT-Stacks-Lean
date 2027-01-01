/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedGlobalLipschitz
import RicciFlow.VolumeDichotomy.SignedGaussianCutoffLimit

/-! # One admissible signed correction for all temperatures and all regularizers -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The local Lipschitz, support and size assertions of the signed-band lemma hold
for one and the same explicit V. For its remaining integral inequality it suffices
to prove the estimates on the actual compact radial tests at positive regularization.
The cutoffs and the correction precede T, the test radius and the regularizer. -/
theorem original_signed_admissible_correction_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0) (hLW : LiWangMomentStatement g f)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hpos : ∀ s, 0 ≤ h s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ (J : ℝ → ℝ) (F : ℝ), ContDiff ℝ ∞ J ∧ 11 ≤ F ∧
        ∀ A : ℝ, 0 ≤ A → A ≤ K*P →
          let V := signedGlobalCorrection g f h J P A α ρ δ F
          RiemannianLocallyLipschitz g (V 0) ∧
          (∀ ε ∈ Icc 0 δ, ∀ x, 0 ≤ V ε x ∧ V ε x ≤ C*ρ) ∧
          (Function.support (V 0) ⊆ {x | metricScalarAt g x ≤ 4}) ∧
          ∀ T ≥ (1:ℝ), ∀ D R : ℝ,
            let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
            let ψ := fun l : ℕ => gaussianRadialSmoothTest f gaussianExhaustionCutoff
              gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
            (∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
              (∫ x, V ε x * calibrationAdjoint g f (ψ l) x ∂μ) ≤ D + R*ε) →
              transposePairing μ (f : M → ℝ) (metricScalarAt g) (V 0) T ≤ D := by
  obtain ⟨M₀,hM₀⟩ := isCompact_Icc.bddAbove_image (α := ℝ)
    (hh.continuous.continuousOn : ContinuousOn h (Icc 0 4))
  let B := max 1 M₀
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨m,hm,hS⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  refine ⟨5*B,by positivity,?_⟩
  filter_upwards [original_signed_global_lipschitz_correction_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol hK α hc₂ hc₃ hh,eventually_gt_atTop (0:ℝ)] with P hP hp
  intro ρ δ
  obtain ⟨J,F,hJ,hF,hsize,hLip⟩ := hP
  refine ⟨J,F,hJ,hF,?_⟩
  intro A hA hAK V
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hz (ε : ℝ) (x : M) (hbad : 4 ≤ metricScalarAt g x ∨ f x ≤ F) : V ε x = 0 :=
    signedGlobalCorrection_eq_zero _ _ _ _ _ _ _ _ _ _ _ x hbad
  have hb (ε : ℝ) (hε : ε ∈ Icc 0 δ) (x : M) : 0 ≤ V ε x ∧ V ε x ≤ 5*B*ρ := by
    by_cases hx : metricScalarAt g x < 4 ∧ F < f x
    · let S := metricScalarAt g x
      have hd := hsize x (by linarith only [hx.2]) (by linarith only [hx.1]) A hA hAK ε hε
      have hbS : h S ≤ B := (hM₀ ⟨S,⟨normalizedGradientRicciSoliton_scalar_nonneg hn x,
        hx.1.le⟩,rfl⟩).trans (le_max_right _ _)
      have hχ : h S*Real.smoothTransition (4-S) ≤ B :=
        (mul_le_of_le_one_right (hpos _) (Real.smoothTransition.le_one _)).trans hbS
      have hχ0 := mul_nonneg (hpos S) (Real.smoothTransition.nonneg (4-S))
      have hcoef := (mul_le_of_le_one_right hχ0 (Real.smoothTransition.le_one (f x-F))).trans hχ
      exact ⟨mul_nonneg (mul_nonneg hχ0 (Real.smoothTransition.nonneg _)) hd.1,
        (mul_le_mul hcoef hd.2 hd.1 hB.le).trans_eq (by ring)⟩
    · have hbad : 4 ≤ metricScalarAt g x ∨ f x ≤ F := by
        by_cases hs : 4 ≤ metricScalarAt g x
        · exact Or.inl hs
        · exact Or.inr (le_of_not_gt fun hf => hx ⟨lt_of_not_ge hs,hf⟩)
      rw [hz ε x hbad]
      exact ⟨le_rfl,by positivity⟩
  refine ⟨hLip A hA hAK,hb,?_,?_⟩
  · intro x hx
    exact le_of_not_gt fun hs => hx (hz 0 x (Or.inl hs.le))
  · intro T hT D R μ ψ hcompact
    exact signedGlobalCorrection_pairing_le_of_compact_estimates hn hLW hdim hm hS hh.continuous
      hJ.continuous P A α ρ F hδ hT (5*B*ρ) D R (fun ε hε x => by
        have h := hb ε ⟨hε.1.le,hε.2⟩ x
        rw [abs_of_nonneg h.1]
        exact h.2) hcompact

end RicciFlow.VolumeDichotomy
