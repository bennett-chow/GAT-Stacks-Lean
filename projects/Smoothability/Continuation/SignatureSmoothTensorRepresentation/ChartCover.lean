import Continuation.SignatureSmoothTensorRepresentation.Synthesis

/-! Local smooth tensor representatives from smoothness of all restricted observations. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace DifferentialGeometry Smoothability TauCeti
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- If each true scalar observation of a completed covariant tensor has smooth values on each
compactly contained chart open, it is represented near every point on all supported tests. -/
theorem exists_local_test_representative_of_all_local_smooth_observations
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : TensorL2 0 k g)
    (hreg : ∀ (a : M) (K : Set M) (hK : IsCompact K)
      (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω V : Opens E)
      (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K), IsCompact (closure (V : Set E)) →
      closure (V : Set E) ⊆ Ω → ∀ Q : Tensor0SField ∞ k (I := I) (M := M),
      ∃ s : E → ℝ, ContDiffOn ℝ ∞ s V ∧
        tensorL2ChartObservation g Q a hK ha Ω hΩ u
          =ᵐ[(Module.finBasis ℝ E).addHaar.restrict V] s)
    (a : M) :
    let T := (SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap.comp
      (smoothCovariantFieldToTensor g k)
    ∃ U : Opens M, a ∈ U ∧ ∃ A : Tensor0SField ∞ k (I := I) (M := M),
      ∀ (B : Tensor0SField ∞ k (I := I) (M := M)) (ψ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
        tsupport (ψ : M → ℝ) ⊆ U →
          inner ℝ u (T (tensor0SFieldSmulByFun ∞ (ψ : M → ℝ) ψ.contMDiff B)) =
          inner ℝ (T A) (T (tensor0SFieldSmulByFun ∞ (ψ : M → ℝ) ψ.contMDiff B)) := by
  let χ := extChartAt (H := H) (M := M) I a
  have ha₀ : χ a ∈ interior χ.target :=
    I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  obtain ⟨K₀, hK₀, hk, ht⟩ := exists_compact_subset isOpen_interior ha₀
  let Ω : Opens E := ⟨interior K₀, isOpen_interior⟩
  have ht' : K₀ ⊆ χ.target := ht.trans interior_subset
  let K := χ.symm '' K₀
  have hK : IsCompact K :=
    hK₀.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) a).mono ht')
  have ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [χ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      χ.map_target (ht' hy)
  have hΩ : (Ω : Set E) ⊆ χ '' K := by
    intro y hy
    have hy₀ : y ∈ K₀ := interior_subset hy
    exact ⟨χ.symm y, ⟨y, hy₀, rfl⟩, χ.right_inv (ht' hy₀)⟩
  obtain ⟨L, hL, hxL, hLΩ⟩ := exists_compact_subset Ω.isOpen hk
  let V : Opens E := ⟨interior L, isOpen_interior⟩
  have hVL : closure (V : Set E) ⊆ L := closure_minimal interior_subset hL.isClosed
  have hV := hL.of_isClosed_subset isClosed_closure hVL
  have hVΩ := hVL.trans hLΩ
  exact exists_local_tensor_representative_of_smooth_observations g u a hK ha Ω V hΩ
    (subset_closure.trans hVΩ) hxL (hreg a K hK ha Ω V hΩ hV hVΩ)

end IndexTheory.Analysis
