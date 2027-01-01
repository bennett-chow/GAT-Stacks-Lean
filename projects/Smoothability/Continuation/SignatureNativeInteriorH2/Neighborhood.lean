import Continuation.SignatureNativeInteriorH2.Resolvent

/-! Every point has a genuine chart neighborhood supporting all local second-order components. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

/-- The same nonempty neighborhood of a point works for every ordered tensor component and
every native L² forcing. Each second-order representative restricts to the actual component. -/
theorem exists_neighborhood_W22_all_rough_components (g : SmoothRiemannianMetric I M) (a : M) :
    let χ := extChartAt I a
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    ∃ Ω V : Opens Eucl[ι], χ a ∈ V ∧ V ≤ Ω ∧
      ∃ (K : Set M) (hK : IsCompact K)
        (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
        (hΩ : (Ω : Set Eucl[ι]) ⊆ χ '' K),
        ∀ (k : ℕ) (σ : Fin k → Fin (Module.finrank ℝ Eucl[ι])) (f : TensorL2 0 k g),
          ∃ z : Wkp μ V 2 2, W1p.value (Wkp.lowerOrder 1 z) =ᵐ[μ.restrict V]
            tensorL2ChartComponent g a hK ha Ω hΩ σ (tensorResolventL2 g 0 k f) := by
  let χ := extChartAt I a
  have ha₀ : χ a ∈ interior χ.target :=
    I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  obtain ⟨K₀, hK₀, hk, ht⟩ := exists_compact_subset isOpen_interior ha₀
  let Ω : Opens Eucl[ι] := ⟨interior K₀, isOpen_interior⟩
  have ht' : K₀ ⊆ χ.target := ht.trans interior_subset
  let K := χ.symm '' K₀
  have hK : IsCompact K :=
    hK₀.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) a).mono ht')
  have ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [χ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      χ.map_target (ht' hy)
  have hΩ : (Ω : Set Eucl[ι]) ⊆ χ '' K := by
    intro y hy
    have hy₀ : y ∈ K₀ := interior_subset hy
    exact ⟨χ.symm y, ⟨y, hy₀, rfl⟩, χ.right_inv (ht' hy₀)⟩
  obtain ⟨L, hL, hxL, hLΩ⟩ := exists_compact_subset Ω.isOpen hk
  let U : Opens Eucl[ι] := ⟨interior L, isOpen_interior⟩
  obtain ⟨C, hC, hxC, hCU⟩ := exists_compact_subset U.isOpen hxL
  let V : Opens Eucl[ι] := ⟨interior C, isOpen_interior⟩
  have hVC : closure (V : Set Eucl[ι]) ⊆ C := closure_minimal interior_subset hC.isClosed
  have hVU := hVC.trans hCU
  have hV : IsCompact (closure (V : Set Eucl[ι])) := hC.of_isClosed_subset isClosed_closure hVC
  refine ⟨Ω, V, hxC, fun _ hy => hLΩ (interior_subset (hCU (interior_subset hy))),
    K, hK, ha, hΩ, fun k σ f => ?_⟩
  exact exists_W22_rough_resolvent_component g σ f a hK ha Ω U V hΩ hL interior_subset hLΩ hV hVU

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
