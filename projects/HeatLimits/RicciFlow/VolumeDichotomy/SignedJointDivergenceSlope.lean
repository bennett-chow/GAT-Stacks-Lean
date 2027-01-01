/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCompactSlope
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

import RicciFlow.VolumeDichotomy.SignedExteriorSlopeTest
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas

/-! # The actual compact multiplier for the signed dissipation estimate -/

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

/-- Both divergence identities have coherent global test fields on the closed support
of the actual joined slope. The full support lies beyond the chosen inner cutoff F. -/
theorem original_compact_joint_divergence_test_of_zero_avr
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
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ M₁ ∧ HasCompactSupport M₁ ∧
            (∀ y ∈ tsupport M₁, F ≤ f y ∧ S y ≤ 4 ∧
              (μ y 1+μ y 2)/μ y 0 ≤ 3*δ ∧ μ y 2 < μ y 0) ∧
            ∀ k : ℝ, Nonempty (SignedJointDivergenceData g f (tsupport M₁) k) := by
  obtain ⟨m,Fg,hm,hFg,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  filter_upwards [original_compact_joined_slope_on_exterior_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol hK α] with P he
  intro ρ δ
  obtain ⟨F₁,_,h₁⟩ := he
  refine ⟨max Fg F₁,hFg.trans (le_max_left _ _),?_⟩
  intro F hF J hJ A hA hAK ε hε h hh η hη S μ L M₁
  have hF₁ : F₁+1 ≤ F := by linarith only [le_max_right Fg F₁,hF]
  obtain ⟨hc,hs,hsupp⟩ := h₁ F hF₁ J hJ A hA hAK ε hε h hh η hη
  have hpre : Function.support M₁ ⊆ {y : M | F ≤ f y ∧ S y ≤ 4} := by
    intro y hy
    constructor
    · by_contra! hf
      exact hy (by simp [M₁,L,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hf.le)])
    · by_contra! hS
      exact hy (by simp [M₁,L,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hS.le)])
  have hclosed : IsClosed {y : M | F ≤ f y ∧ S y ≤ 4} :=
    (isClosed_le continuous_const f.contMDiff.continuous).inter
      (isClosed_le (metricScalar_smooth g).continuous continuous_const)
  have hcore := closure_minimal hpre hclosed
  have hFgt : Fg < F := by linarith only [hF,le_max_left Fg F₁]
  have hmem (x : M) (hx : x ∈ tsupport M₁) :
      x ∈ intrinsicExteriorSimpleTopRegion g f Fg :=
    ⟨hFgt.trans_le (hcore hx).1,(hcore hx).2.trans_lt (by norm_num),(hsupp hx).2.2.2⟩
  refine ⟨hc,hs,fun x hx => ⟨(hcore hx).1,(hcore hx).2,(hsupp hx).2.2⟩,?_⟩
  intro k
  apply exists_signed_joint_divergence_data g f hdim hs
    (intrinsicExteriorSimpleTopRegion_isOpen hn hdim hFg) (fun x hx => hmem x hx)
    (fun x hx => (hfloor x hx.1.le hx.2.1.le).1) (fun x hx => hx.2.2) _ k
  intro x hx
  have ht := (hfloor x (hmem x hx).1.le (hmem x hx).2.1.le).2.2.1
  linarith only [hm,ht]

end RicciFlow.VolumeDichotomy
