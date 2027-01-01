/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedIntrinsicExteriorExcess

/-! # The actual global scalar correction on the low-curvature band -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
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

/-- The manuscript's scalar cutoff and a fixed inner potential cutoff turn the joined
excess into a globally defined correction. The parameter ε can be zero. -/
def signedGlobalCorrection (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (N A α ρ δ F ε : ℝ) (x : M) : ℝ :=
  let S := metricScalarAt g x
  let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
  (h S * Real.smoothTransition (4-S) * Real.smoothTransition (f x-F)) *
    signedJoinedExcess μ (S/2) N A α ρ δ ε J

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- The correction vanishes outside S<4 and below the potential cutoff. -/
theorem signedGlobalCorrection_eq_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (h J : ℝ → ℝ) (N A α ρ δ F ε : ℝ) (x : M)
    (hx : 4 ≤ metricScalarAt g x ∨ f x ≤ F) :
    signedGlobalCorrection g f h J N A α ρ δ F ε x = 0 := by
  rcases hx with hS | hf
  · simp [signedGlobalCorrection,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hS)]
  · simp [signedGlobalCorrection,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hf)]

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- The actual global corrections converge pointwise to the true curvature weight,
including on the cutoff collars and at repeated horizontal eigenvalues. -/
theorem signedGlobalCorrection_continuous_in_epsilon (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (h : ℝ → ℝ) {J : ℝ → ℝ} (hJ : Continuous J)
    (N A α ρ δ F : ℝ) (x : M) :
    Continuous (fun ε => signedGlobalCorrection g f h J N A α ρ δ F ε x) :=
  continuous_const.mul (signedJoinedExcess_continuous_in_epsilon _ _ _ _ _ _ _ hJ)

/-- The globally defined curvature correction is nonnegative, supported in S<4
and bounded by Cρ. The constant is fixed before N or the regularization. -/
theorem original_signed_global_correction_size_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (h : ℝ → ℝ) (hh : Continuous h) (hpos : ∀ s, 0 ≤ h s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      let ρ := 1/Real.sqrt N
      let δ := 1/(Real.sqrt N)^3
      ∃ (J : ℝ → ℝ) (F : ℝ), ContDiff ℝ ∞ J ∧ 11 ≤ F ∧
        ∀ A : ℝ, 0 ≤ A → A ≤ K*N → ∀ ε ∈ Icc 0 δ,
          let V := signedGlobalCorrection g f h J N A α ρ δ F ε
          (∀ x, 0 ≤ V x ∧ V x ≤ C*ρ) ∧
            Function.support V ⊆ {x | metricScalarAt g x < 4 ∧ F < f x} := by
  obtain ⟨M₀,hM₀⟩ := isCompact_Icc.bddAbove_image (α := ℝ)
    (hh.continuousOn : ContinuousOn h (Icc 0 4))
  let D := max 1 M₀
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨5*D,by positivity,?_⟩
  filter_upwards [original_signed_intrinsic_joined_excess_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude hvol hK α hc₂ hc₃] with N hN
  intro ρ δ
  obtain ⟨J,F,hJ,_,_,_,_,hF,hgeom⟩ := hN
  refine ⟨J,F,hJ,hF,?_⟩
  intro A hA hAK ε hε V
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hzero' (x : M) (hx : 4 ≤ metricScalarAt g x ∨ f x ≤ F) : V x = 0 :=
    signedGlobalCorrection_eq_zero g f h J N A α ρ δ F ε x hx
  constructor
  · intro x
    by_cases hx : metricScalarAt g x < 4 ∧ F < f x
    · let S := metricScalarAt g x
      have hmax : h S ≤ D := (hM₀ ⟨S,⟨normalizedGradientRicciSoliton_scalar_nonneg hn x,
        hx.1.le⟩,rfl⟩).trans (le_max_right _ _)
      have hfilt : h S * Real.smoothTransition (4-S) * Real.smoothTransition (f x-F) ≤ D := by
        apply le_trans (mul_le_of_le_one_right
          (mul_nonneg (hpos _) (Real.smoothTransition.nonneg _))
          (Real.smoothTransition.le_one _))
        exact (mul_le_of_le_one_right (hpos _) (Real.smoothTransition.le_one _)).trans hmax
      have hb := (hgeom x hx.2.le (by linarith only [hx.1]) A hA hAK ε hε).1
      exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (hpos _) (Real.smoothTransition.nonneg _))
        (Real.smoothTransition.nonneg _)) hb.1,
        (mul_le_mul hfilt hb.2 hb.1 hD.le).trans_eq (by ring)⟩
    · have hz : V x = 0 := by
        apply hzero'
        by_cases hs : 4 ≤ metricScalarAt g x
        · exact Or.inl hs
        · exact Or.inr (le_of_not_gt fun hf => hx ⟨lt_of_not_ge hs,hf⟩)
      rw [hz]
      exact ⟨le_rfl,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hD.le) hρ⟩
  · intro x hx
    constructor
    · exact lt_of_not_ge fun hs => hx (hzero' x (Or.inl hs))
    · exact lt_of_not_ge fun hf => hx (hzero' x (Or.inr hf))

end RicciFlow.VolumeDichotomy
