/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasData
import RicciFlow.VolumeDichotomy.SignedAxialGlobalOriginal

import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationOriginalEstimate
import RicciFlow.VolumeDichotomy.SignedJointDivergenceDensity
import RicciFlow.VolumeDichotomy.SignedActiveRatioReaction
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

/-! # Original-shrinker constants for compact signed-ray on a spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open Bundle
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the actual small-ratio exterior the common global residual density has
the full local curvature-cost bound. The coefficient is independent of k and the
joining scale. The only scale constraint is the explicit bound on k times δ. -/
theorem original_joint_residual_density_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ a : ℝ, 0 < a ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) a) :
    ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ {K : Set M} {k : ℝ} (D : SignedJointDivergenceData g f K k)
        (x : M), x ∈ K → F ≤ f x → metricScalarAt g x ≤ 5 → 0 ≤ k → 20*k*δ ≤ 1 →
      let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
      (μ 1+μ 2)/μ 0 ≤ 4*δ → ∃ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
        BianchiActualPrincipalGerm g f x ν n ∧
        let frame := signedDifferentiationFrame g hdim x
        let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (frame i x))
          (metricCov g (fun y => n y) x (frame i x)))
        let v := axialMixedDefectGradient g D.w D.b x
        let Y := Real.sqrt (g.inner x v v)
        let c := μ 2-μ 1
        ∀ m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, 0 ≤ m x → ∀ T : ℝ,
          signedJointResidualDensity D m T x ≤
            (m x*(A*(X^2+(1+k)*X*Y+|D.b x| * X+|D.b x| * Y+(D.b x)^2+c)+
                A*signedBandError (f x))+
              A*Real.sqrt (normGradSqFun g m x)*(X+c*Real.sqrt (normGradSqFun g D.w x)))*
              gaussianWeight (f : M → ℝ) T x := by
  obtain ⟨A,δ₁,hA,hδ₁,hest⟩ := original_joint_axial_mixed_physical_estimate_of_zero_avr hn
    hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨_,δ₂,_,hδ₂,hsmall⟩ := original_signed_active_ratio_reaction_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude hvol
  obtain ⟨a,F₁,ha,hF₁,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  refine ⟨A,min δ₁ (min δ₂ (1/20)),hA,lt_min hδ₁ (lt_min hδ₂ (by norm_num)),?_⟩
  intro δ hd
  obtain ⟨Fa,_,hbound⟩ := hest δ ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  have hδ := hd.2.trans (min_le_right _ _)
  obtain ⟨Fb,_,hb⟩ := hsmall δ ⟨hd.1,hδ.trans (min_le_left _ _)⟩
  refine ⟨max F₁ (max Fa Fb),hF₁.trans (le_max_left _ _),?_⟩
  intro K k D x hx hfx hs hk hkd μ hratio
  obtain ⟨hf₁,hrest⟩ := max_le_iff.mp hfx
  obtain ⟨hfa,hfb⟩ := max_le_iff.mp hrest
  have hw := D.top_eq.self_of_nhdsSet hx
  have htrace := D.trace_eq.self_of_nhdsSet hx
  have hbsmall := (hb x hfb hs hratio).1
  change |μ 1+μ 2| ≤ 20*δ at hbsmall
  rw [← htrace] at hbsmall
  have hdb : |D.b x| ≤ 1 := by linarith only [hbsmall,hδ.trans (min_le_right _ _)]
  have hkdb : k*|D.b x| ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hbsmall hk,hkd]
  obtain ⟨ν,n,hpr,hX,hr,hC,hZ,hm⟩ := hbound K k D x hx hfa hs hk hratio hdb hkdb
  refine ⟨ν,n,hpr,?_⟩
  intro frame X v Y c m hmx T
  have h₀ := (hfloor x hf₁ hs).2.2.1
  have hw₀ : D.w x ≠ 0 := ne_of_gt (by linarith only [h₀,hw,ha])
  obtain ⟨_,e,ho,h0,h1,_,h12,h20⟩ := hpr.self_of_nhds
  have hden : D.w x-D.b x/2 ≠ 0 := ne_of_gt (by linarith only [hw,htrace,h12,h20])
  have hν : g.inner x (ν x) (ν x) = 1 := by rw [← h0,ho]; simp
  have hνn : g.inner x (ν x) (n x) = 0 := by rw [← h0,← h1,ho]; norm_num
  have hu : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hpr] with y hy
    obtain ⟨_,e',ho',_,hn',_⟩ := hy
    rw [← hn',ho']
    simp
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have hid := axial_mixed_global_signed_ray_density_identity g f D.rayRic D.rayFlux ν n
    D.w D.b D.om D.ζ m k T x (smoothOrthoFrameBasis g x) (fun i j => by
      simpa only [smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j)
    hν hu hνn hw₀ hden (D.om_eq.filter_mono (nhds_le_nhdsSet hx))
    (D.coeff_eq.filter_mono (nhds_le_nhdsSet hx)) hX hr.self_of_nhds
  have hz : D.test x = bianchiHorizontalTestField g ν n D.w D.ζ x := hZ.self_of_nhds
  obtain ⟨h₁,h₂⟩ := hm m
  let G := gaussianWeight (f : M → ℝ) T x
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hpay := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) hmx) ((le_abs_self _).trans h₂)) hG
  unfold signedJointResidualDensity
  rw [axial_covDiv_congr_of_germ g hC,hz]
  dsimp only [G] at hpay
  apply le_trans (le_of_eq ?_) hpay
  linear_combination hid

end RicciFlow.VolumeDichotomy
