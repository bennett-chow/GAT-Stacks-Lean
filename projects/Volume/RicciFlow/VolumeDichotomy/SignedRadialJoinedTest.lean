/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedActualJoinedTestGerms
import RicciFlow.VolumeDichotomy.SignedExteriorScalarCutoffSupport
import RicciFlow.VolumeDichotomy.SignedJointDivergenceSlope
import RicciFlow.VolumeDichotomy.SignedCompactSlope
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

import RicciFlow.VolumeDichotomy.SignedExteriorSlopeTest
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas

/-! # Compact radial tests with the intrinsic joined slope -/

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

/-- The actual slope of the piecewise join lies in the unit interval,
including on the branch where the excess is extended by zero. -/
theorem signedJoinedSlope_mem_Icc (μ : Fin 3 → ℝ) (a P A α : ℝ) {ρ : ℝ} (δ ε : ℝ)
    {J : ℝ → ℝ} (hρ : 0 < ρ) (hJ : SignedJoiningProfile ρ J) :
    signedJoinedSlope μ a P A α ρ δ ε J ∈ Icc 0 1 := by
  dsimp only [signedJoinedSlope]
  split_ifs
  · have h := signed_ramp_bounds (show 0 < ρ/4 by positivity) hJ.convex
      (hJ.smooth.differentiable (by simp)) hJ.left_zero hJ.right_id
    exact ⟨(h _).1,(h _).2.1⟩
  · exact ⟨le_rfl,zero_le_one⟩

/-- For each actual radial cutoff, the smooth joined multiplier is uniformly
bounded, has the prescribed factorization through the intrinsic argument, and
supports both weak identities on the same atlas. The bound on the multiplier
is exactly the chosen bound for the scalar cutoff profile. -/
theorem original_compact_radial_joined_test_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) :
    ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F₀ : ℝ, 11 ≤ F₀ ∧ ∀ F ≥ F₀+1, ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ A : ℝ, 0 ≤ A → A ≤ K*P → ∀ ε ∈ Ioc 0 δ, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
        (∀ s, 0 ≤ h s) → ∀ H : ℝ, (∀ x, |h (metricScalarAt g x)*
          exteriorScalarCutoffProfile (metricScalarAt g x)| ≤ H) → ∀ l : ℕ,
          let u := exteriorScalarCutoffTest g f h hh F l
          let S := metricScalarAt g
          let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
          let w := fun y => μ y 0
          let b := fun y => μ y 1 + μ y 2
          let q := fun y => (w y-(P+2*w y)*b y+A*(b y)^2/w y+
            α*Real.sqrt ((μ y 2-μ y 1)^2+ε^2))/(S y/2)-(1-ρ)
          let slope := fun y => signedJoinedSlope (μ y) (S y/2) P A α ρ δ ε J
          ∃ m q' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ y, m y = u y*slope y) ∧
            (∀ y, m y ∈ Icc 0 H) ∧ HasCompactSupport (m : M → ℝ) ∧
            ((q' : M → ℝ) =ᶠ[𝓝ˢ (tsupport (m : M → ℝ))] q) ∧
            ((m : M → ℝ) =ᶠ[𝓝ˢ (tsupport (m : M → ℝ))] fun y => u y*deriv J (q' y)) ∧
            (∀ y ∈ tsupport (m : M → ℝ), F ≤ f y ∧ S y ≤ 4 ∧ b y/w y ≤ 3*δ) ∧
            ∀ k : ℝ, Nonempty (SignedJointDivergenceData g f (tsupport (m : M → ℝ)) k) := by
  filter_upwards [original_joined_test_factorization_of_zero_avr hn hdim hzero κ hcompare hreg
    hexclude hvol hK α,eventually_gt_atTop (0:ℝ)] with P he hP
  intro ρ δ
  obtain ⟨F₀,hF₀,hfamily⟩ := he
  refine ⟨F₀,hF₀,?_⟩
  intro F hF J hJ A hA hAK ε hε h hh hpos H hH l u S μ w b q slope
  let ξ := scalarTailExteriorCutoff f l
  obtain ⟨u',m,q',hu,hm,hcomp,hq,hmq,hband,hD⟩ :=
    hfamily F hF J hJ A hA hAK ε hε h hh ξ (scalarTailExteriorCutoff_compactSupport hn hdim l)
  have heu : (u' : M → ℝ) = (u : M → ℝ) := by
    funext x
    exact (congrFun hu x).trans (exteriorScalarCutoffTest_apply g f h hh F l x).symm
  have ht (y : M) : u' y = u y := congrFun heu y
  have hmx (y : M) : m y = u y*slope y := by
    rw [← ht y]
    exact (congrFun hm y).trans (congrArg (· * slope y) (congrFun hu y).symm)
  refine ⟨m,q',hmx,?_,hcomp,?_,?_,?_,?_⟩
  · intro y
    have hρ : 0 < ρ := by dsimp only [ρ]; positivity
    have hs : slope y ∈ Icc 0 1 :=
      signedJoinedSlope_mem_Icc (μ y) (S y/2) P A α δ ε hρ hJ
    have hu₀ := exteriorScalarCutoffTest_nonneg g f h hh F l (fun x => hpos _) y
    have hξη : ξ y*Real.smoothTransition (f y-F) ≤ 1 := by
      exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        gaussianExhaustionCutoff.le_one).trans (Real.smoothTransition.le_one _)
    have hv : u y ≤ H := by
      change (ξ y*Real.smoothTransition (f y-F))*
        (h (S y)*exteriorScalarCutoffProfile (S y)) ≤ H
      refine (mul_le_of_le_one_left ?_ hξη).trans ((le_abs_self _).trans (hH y))
      exact mul_nonneg (hpos _) (Real.smoothTransition.nonneg _)
    rw [hmx]
    exact ⟨mul_nonneg hu₀ hs.1,(mul_le_of_le_one_right hu₀ hs.2).trans hv⟩
  · rwa [hm]
  · rw [hm]
    rw [hm] at hmq
    exact hmq.mono fun y hy => hy.trans (congrArg (· * deriv J (q' y)) (ht y))
  · rwa [hm]
  · rwa [hm]

end RicciFlow.VolumeDichotomy
