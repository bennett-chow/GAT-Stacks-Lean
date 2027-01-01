/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalRicci

/-! # Producing the global invariant axial data from local lines -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Both invariant objects are constructed from the same compatible unit-line
atlas near a compact set. Their local formulas are derived, not assumed. -/
theorem exists_axial_global_data_near_compact {ι : Type*}
    (g : SmoothRiemannianMetric I M) {K Ω : Set M} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x ∈ Ω, ∃ i, x ∈ U i)
    (n : ι → SmoothTangentField (I := I) (M := M))
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j →
      bianchiLineTensor g (n i) x = bianchiLineTensor g (n j) x)
    (hunit : ∀ i x, x ∈ U i → g.inner x (n i x) (n i x) = 1) :
    ∃ (X : SmoothTangentField (I := I) (M := M)) (r : C^∞⟮I, M; ℝ⟯),
      ∀ i x, x ∈ K → x ∈ U i →
        ((fun y => X y) =ᶠ[𝓝 x] fun y => axialYanoFlux g (n i) y) ∧
        ((fun y => r y) =ᶠ[𝓝 x] fun y => ricciTensor g y (n i y) (n i y)) := by
  obtain ⟨P,hP⟩ := exists_axial_global_projector_near_compact g hK hΩ hKΩ
    U hU hcover n hcompat
  obtain ⟨r,hr⟩ := exists_axial_global_ricci_near_compact g hK hΩ hKΩ
    U hU hcover n hcompat hunit
  refine ⟨axialInvariantLineFlux g P,r,fun i x hx hi => ⟨?_,hr i x hx hi⟩⟩
  have hp := (hP i x hx hi).eventually_nhds
  have hu : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, g.inner z (n i z) (n i z) = 1 :=
    (Filter.eventually_of_mem ((hU i).mem_nhds hi) (hunit i)).eventually_nhds
  filter_upwards [hp,hu] with y hyP hyu
  exact axialInvariantLineFlux_eq_of_local_representation g P (n i) y hyP hyu

end RicciFlow.VolumeDichotomy
