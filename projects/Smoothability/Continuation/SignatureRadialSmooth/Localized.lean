import Continuation.SignatureRadialSmooth.SpatialSmooth

/-! One actual smooth cutoff localizes any family of original radial extensions. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- A single original-domain cutoff gives global smooth sections for any family of initial vectors.
The neighborhood is independent of the vectors, so the index type need not be finite. -/
theorem exists_localized_radial_transport_sections
    {ι : Type*} (g : SmoothRiemannianMetric I M) (p : M) (v : ι → TangentSpace I p) :
    ∃ (χ : SmoothBumpFunction I p)
      (W : ι → ContMDiffSection I E ∞ (TangentSpace I : M → Type _)),
      tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain g p ∧
      (∀ i y, W i y = χ y • radialTransportSection g p (v i) y) ∧
      (∀ᶠ y in 𝓝 p, ∀ i, W i y = radialTransportSection g p (v i) y) := by
  let : T2Space M := gauss_t2Space_base I
  obtain ⟨U, ho, hp, hsub, hs⟩ := exists_radialTransportSection_contMDiffOn_neighborhood g p
  obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) (c := p)
    (ho.mem_nhds hp)).ex_mem
  let W : ι → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun i =>
    ⟨fun y => χ y • radialTransportSection g p (v i) y,
      ContMDiffOn.smul_section_of_tsupport χ.contMDiff.contMDiffOn ho hχ (hs (v i))⟩
  refine ⟨χ, W, hχ.trans hsub, fun _ _ => rfl, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy i
  change χ y • radialTransportSection g p (v i) y = _
  have hy' : χ y = 1 := by simpa using hy
  rw [hy', one_smul]

end DifferentialGeometry.Geometry.Riemannian.Variation
