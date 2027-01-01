/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalLocalization

/-! # Producing a global projector near a compact rank-one support -/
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

omit [I.Boundaryless] in
/-- A rank-one atlas only near a compact test support produces a global
smooth tensor with the exact local projectors as germs on that support.
There is no orientability or globally defined unit-field hypothesis. -/
theorem exists_axial_global_projector_near_compact {ι : Type*}
    (g : SmoothRiemannianMetric I M) {K Ω : Set M} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x ∈ Ω, ∃ i, x ∈ U i)
    (n : ι → SmoothTangentField (I := I) (M := M))
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j →
      bianchiLineTensor g (n i) x = bianchiLineTensor g (n j) x) :
    ∃ P : Tensor0SField (I := I) (M := M) ∞ 2,
      ∀ i x, x ∈ K → x ∈ U i →
        ∀ᶠ y in 𝓝 x, P y = bianchiLineTensor g (n i) y := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V,hVo,hKV,hVΩ⟩ := hK.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hKΩ)
  obtain ⟨χ,hχone,hχzero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
    hK.isClosed (hKV.trans (hVo.subset_interior_closure)) (n := (⊤ : ℕ∞))
  obtain ⟨P,hP⟩ := exists_axial_localized_line_tensor g Ω U hU hcover n hcompat
    (closure V) isClosed_closure hVΩ χ hχzero
  refine ⟨P,fun i x hx hi => ?_⟩
  have hχ : ∀ᶠ y in 𝓝 x, χ y = 1 := hχone.filter_mono (nhds_le_nhdsSet hx)
  filter_upwards [hχ, (hU i).mem_nhds hi] with y hy hyi
  exact hP i y hyi hy

end RicciFlow.VolumeDichotomy
