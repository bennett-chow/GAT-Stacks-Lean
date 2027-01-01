/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJoinedArgumentGerm
import RicciFlow.VolumeDichotomy.SignedJointDivergenceSlope
import RicciFlow.VolumeDichotomy.SignedCompactSlope
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

import RicciFlow.VolumeDichotomy.SignedExteriorSlopeTest
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas

/-! # Smooth factors on the support of the actual differentiated test -/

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

/-- The true compact slope multiplier factors on a neighborhood of its closed support
as the physical scalar cutoff times the slope of one smooth intrinsic argument.
The same support carries the joint atlas for every value of the Bianchi coefficient. -/
theorem original_joined_test_factorization_of_zero_avr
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
        ∀ A : ℝ, 0 ≤ A → A ≤ K*P → ∀ ε ∈ Ioc 0 δ, ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
        ∀ η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport (η : M → ℝ) →
          let S := metricScalarAt g
          let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
          let L := fun y => η y*h (S y)*Real.smoothTransition (4-S y)*
            Real.smoothTransition (f y-F)
          let M₁ := fun y => L y*signedJoinedSlope (μ y) (S y/2) P A α ρ δ ε J
          let w := fun y => μ y 0
          let b := fun y => μ y 1 + μ y 2
          let q := fun y => (w y - (P + 2 * w y) * b y + A * (b y)^2 / w y +
            α * Real.sqrt ((μ y 2 - μ y 1)^2 + ε^2)) / (S y / 2) - (1 - ρ)
          ∃ u m q' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (u : M → ℝ) = L ∧ (m : M → ℝ) = M₁ ∧
            HasCompactSupport (m : M → ℝ) ∧ ((q' : M → ℝ) =ᶠ[𝓝ˢ (tsupport M₁)] q) ∧
            ((m : M → ℝ) =ᶠ[𝓝ˢ (tsupport M₁)] fun y => u y * deriv J (q' y)) ∧
            (∀ y ∈ tsupport M₁, F ≤ f y ∧ S y ≤ 4 ∧ b y / w y ≤ 3 * δ) ∧
            ∀ k : ℝ, Nonempty (SignedJointDivergenceData g f (tsupport M₁) k) := by
  obtain ⟨a,Fg,ha,hFg,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  filter_upwards [original_compact_joint_divergence_test_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol hK α,eventually_gt_atTop (0:ℝ)] with P htest hp
  intro ρ δ
  obtain ⟨Ft,hFt,hfamily⟩ := htest
  refine ⟨max Fg Ft,hFg.trans (le_max_left _ _),?_⟩
  intro F hF J hJ A hA hAK ε hε h hh η hη S μ L M₁ w b q
  have hFt' : Ft + 1 ≤ F := by linarith only [hF,le_max_right Fg Ft]
  have hFg' : Fg < F := by linarith only [hF,le_max_left Fg Ft]
  obtain ⟨hm,hc,hband,hD⟩ := hfamily F hFt' J hJ A hA hAK ε hε h hh η hη
  have hsub (x : M) (hx : x ∈ tsupport M₁) : x ∈ intrinsicExteriorSimpleTopRegion g f Fg :=
    ⟨hFg'.trans_le (hband x hx).1,(hband x hx).2.1.trans_lt (by norm_num),(hband x hx).2.2.2⟩
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨q',hq,hslope⟩ := exists_signed_joined_argument_near_compact g f hdim hc
    (intrinsicExteriorSimpleTopRegion_isOpen hn hdim hFg) hsub P A α ρ hδ hε.1 J (by
      intro x hx
      obtain ⟨hpot,hS,hw,_⟩ := hfloor x hx.1.le hx.2.1.le
      exact ⟨hpot,ne_of_gt (by linarith only [hS,ha]),ne_of_gt (by linarith only [hw,ha]),
        hx.2.2⟩) (fun x hx => (hband x hx).2.2.1)
  have hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ L :=
    (((η.contMDiff.mul (hh.contMDiff.comp (metricScalar_smooth g))).mul
      (Real.smoothTransition.contDiff.contMDiff.comp
        (contMDiff_const.sub (metricScalar_smooth g)))).mul
      (Real.smoothTransition.contDiff.contMDiff.comp (f.contMDiff.sub contMDiff_const)))
  refine ⟨⟨L,hu⟩,⟨M₁,hm⟩,q',rfl,rfl,hc,hq,?_,fun y hy =>
    ⟨(hband y hy).1,(hband y hy).2.1,(hband y hy).2.2.1⟩,hD⟩
  exact hslope.mono fun y hy => congrArg (fun z : ℝ => L y * z) hy

end RicciFlow.VolumeDichotomy
