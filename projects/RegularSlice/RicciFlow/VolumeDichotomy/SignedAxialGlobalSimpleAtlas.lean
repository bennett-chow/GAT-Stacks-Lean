/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalOriginal
import RicciFlow.VolumeDichotomy.SignedPrincipalLineOverlap

/-! # Original-shrinker constants for compact signed-ray on a spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual ordered simple-top principal frames give the overlap law internally.
The compact global signed-ray bound requires no orientation or projector gluing hypothesis. -/
theorem original_compact_signed_ray_on_simple_principal_atlas {ι : Type*}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C R : ℝ, 11 ≤ F ∧ 0 < C ∧ 0 < R ∧
      ∀ (ν n : ι → SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (b ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (Ω : Set M) (U : ι → Set M),
      IsOpen Ω → (∀ i, IsOpen (U i)) →
      HasCompactSupport (ψ : M → ℝ) → tsupport (ψ : M → ℝ) ⊆ Ω →
      (∀ x ∈ Ω, ∃ i, x ∈ U i) →
      (∀ i x, x ∈ U i → F ≤ f x ∧ metricScalarAt g x ≤ 5) →
      (∀ i x, x ∈ U i → ν i x = potentialUnitNormal g f x) →
      (∀ i x, x ∈ U i → g.inner x (n i x) (ν i x) = 0) →
      (∀ i x, x ∈ U i → ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
        (μ : Fin 3 → ℝ),
        (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
        e 0 = ν i x ∧ e 1 = n i x ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => e i.succ) = Matrix.diagonal μ ∧
        b x = μ 1 + μ 2 ∧ μ 1 ≤ μ 2 ∧ μ 2 < μ 0) →
      ∃ (X : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (r : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
        ∀ T : ℝ, 0 < T →
        (∀ i x, x ∈ tsupport (ψ : M → ℝ) → x ∈ U i →
          axialGlobalRayDensity g f X r b ψ T x = axialRayDensity g f (n i) b ψ T x) ∧
        |∫ x, axialGlobalRayDensity g f X r b ψ T x
          ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)| ≤
          ∫ x, |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
            gaussianWeight (f : M → ℝ) T x
              ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  obtain ⟨F,C,R,hF,hC,hR,hmain⟩ := original_compact_signed_ray_on_principal_atlas
    (ι := ι) hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F,C,R,hF,hC,hR,?_⟩
  intro ν n b ψ Ω U hΩ hU hψ hsupp hcover hext hν hh hprincipal
  apply hmain ν n b ψ Ω U hΩ hU hψ hsupp hcover ?_ hext hν hh ?_
  · intro i j x hi hj
    obtain ⟨e,μ,hON,heν,hen,hd,hb,ho,hgap⟩ := hprincipal i x hi
    obtain ⟨e',μ',hON',heν',hen',hd',hb',ho',hgap'⟩ := hprincipal j x hj
    have he0 : e 0 = potentialUnitNormal g f x := heν.trans (hν i x hi)
    have he0' : e' 0 = potentialUnitNormal g f x := heν'.trans (hν j x hj)
    have hsign := signed_top_vectors_eq_or_neg g x (potentialUnitNormal g f x)
      e e' μ μ' he0 he0' hON hON' hd hd' ho hgap ho' hgap'.le
    rw [hen,hen'] at hsign
    exact (bianchiLineTensor_eq_of_pointwise_sign g (n j) (n i) x hsign).symm
  · intro i x hx
    obtain ⟨e,μ,hON,heν,hen,hd,hb,_⟩ := hprincipal i x hx
    exact ⟨e,μ,hON,heν,hen,hd,hb⟩

end RicciFlow.VolumeDichotomy
