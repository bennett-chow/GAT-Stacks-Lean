/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedActiveRatioReaction
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor
import RicciFlow.VolumeDichotomy.SignedUniformTopDomain
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrum
import RicciFlow.VolumeDichotomy.SignedScalarReactionBound

/-! # Uniform top projection domain on the intrinsic inner ratio band -/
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

/-- The simple projection domain and a common gap follow from the small ratio on
the band for every principal synchronous frame. Both constants are fixed before
the joining scale, frame, or point. -/
theorem original_inner_ratio_top_domain_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ γ δ₀ : ℝ, 0 < γ ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
        let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
        (μ 1+μ 2)/μ 0 ≤ 4*δ →
          (∀ j : Fin 3, j ≠ 0 → γ ≤ μ 0-μ j) ∧
          ∀ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
            (G : PotentialSynchronousFrameAt g f x (fun i => v i.succ)),
            pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ →
            horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain := by
  obtain ⟨m,Fm,hm,hFm,hfl⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨η,hη,hpatch⟩ := exists_uniform_principal_top_patch (W := 5) hm
  obtain ⟨_,δ₁,_,hδ₁,hact⟩ := original_signed_active_ratio_reaction_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude hvol
  refine ⟨m/2,min δ₁ (η/42),by positivity,lt_min hδ₁ (by positivity),?_⟩
  intro δ hd
  have hsmall := hd.2.trans (min_le_right _ _)
  obtain ⟨Fd,_,hrow⟩ := hact δ ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  refine ⟨max Fm Fd,hFm.trans (le_max_left _ _),?_⟩
  intro x hf hS μ hratio
  obtain ⟨_,_,hw,hcap,_⟩ := hfl x ((le_max_left _ _).trans hf) hS
  obtain ⟨_,h₁,h₂,_⟩ := hrow x ((le_max_right _ _).trans hf) hS hratio
  change 4*m ≤ μ 0 at hw
  change |μ 1| ≤ 21*δ at h₁
  change |μ 2| ≤ 21*δ at h₂
  obtain ⟨hdom,g₁,g₂⟩ := hpatch (μ 0) ⟨by linarith only [hw,hm],hcap⟩ (μ 1) (μ 2)
    (by linarith only [h₁,hsmall,hη]) (by linarith only [h₂,hsmall,hη])
  constructor
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact g₁.le
    · exact g₂.le
  · intro v G hg
    have he : μ = ![μ 0,μ 1,μ 2] := by funext j; fin_cases j <;> rfl
    rw [G.hodge_center,hg,he]
    exact hdom

end RicciFlow.VolumeDichotomy
