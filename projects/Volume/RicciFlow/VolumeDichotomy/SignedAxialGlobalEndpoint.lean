/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalAtlas
import RicciFlow.VolumeDichotomy.SignedAxialGlobalPrincipalEstimate

/-! # Compact signed-ray on a possibly nonorientable principal line -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine global compact Gaussian signed-ray estimate is constructed from
local principal frames, with only their unoriented line projectors required
to agree. The normal-slot and Gaussian errors use the same local fields.
The global density is the actual local signed-ray density on the test support. -/
theorem exists_compact_principal_signed_ray_bound {ι : Type*}
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (b ψ : C^∞⟮I, M; ℝ⟯) (hψ : HasCompactSupport (ψ : M → ℝ))
    {Ω : Set M} (hΩ : IsOpen Ω) (hsupp : tsupport (ψ : M → ℝ) ⊆ Ω)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x ∈ Ω, ∃ i, x ∈ U i)
    (ν n : ι → SmoothTangentField (I := I) (M := M))
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j →
      bianchiLineTensor g (n i) x = bianchiLineTensor g (n j) x)
    (hν : ∀ i x, x ∈ U i → ν i x = potentialUnitNormal g f x)
    (hh : ∀ i x, x ∈ U i → g.inner x (n i x) (ν i x) = 0)
    (hp : ∀ i x, x ∈ U i → 0 < normGradSqFun g f x)
    {C R : ℝ}
    (hdata : ∀ i x, x ∈ U i → AxialPrincipalErrorDataAt g f (ν i) (n i) b C R x) :
    ∃ (X : SmoothTangentField (I := I) (M := M)) (r : C^∞⟮I, M; ℝ⟯),
      ∀ T : ℝ, 0 < T →
      (∀ i x, x ∈ tsupport (ψ : M → ℝ) → x ∈ U i →
        axialGlobalRayDensity g f X r b ψ T x = axialRayDensity g f (n i) b ψ T x) ∧
      |∫ x, axialGlobalRayDensity g f X r b ψ T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
        ∫ x, |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
          gaussianWeight (f : M → ℝ) T x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hu : ∀ i x, x ∈ U i → g.inner x (n i x) (n i x) = 1 := by
    intro i x hx
    obtain ⟨e,μ,hON,heν,hen,_⟩ := hdata i x hx
    rw [← hen]
    simpa using hON 1 1
  obtain ⟨X,r,hr⟩ := exists_axial_global_data_near_compact g hψ hΩ hsupp
    U hU hcover n hcompat hu
  refine ⟨X,r,fun T hT => ⟨?_,?_⟩⟩
  · intro i x hx hi
    exact axialGlobalRayDensity_eq_local g f X (n i) r b ψ T x
      (hr i x hx hi).1 (hr i x hx hi).2.self_of_nhds
  · apply integral_axialGlobalRayDensity_abs_le_principal_support hn hdim X r b ψ hψ hT
    intro x hx
    have hxK : x ∈ tsupport (ψ : M → ℝ) := subset_tsupport _ hx
    obtain ⟨i,hi⟩ := hcover x (hsupp hxK)
    refine ⟨ν i,n i,hp i x hi,?_,?_,(hr i x hxK hi).1,
      (hr i x hxK hi).2.self_of_nhds,hdata i x hi⟩
    · exact Filter.eventually_of_mem ((hU i).mem_nhds hi) (hν i)
    · exact Filter.eventually_of_mem ((hU i).mem_nhds hi) (hh i)

end RicciFlow.VolumeDichotomy
