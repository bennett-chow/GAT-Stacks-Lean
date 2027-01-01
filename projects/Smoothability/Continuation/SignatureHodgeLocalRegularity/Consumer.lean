import Continuation.SignatureHodgeLocalRegularity.All

/-! For harmonic modes all Sobolev orders hold on the very same open set. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory IndexTheory.Analysis DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral TauCeti
open scoped Manifold ContDiff
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianTwoFormL2 g).domain)
    (hu : hodgeLaplacianTwoFormL2 g u = 0) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet) (Ω : Opens Eucl[ι])
    (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt I a) '' K)
    (V : Opens Eucl[ι]) (hV : IsCompact (closure (V : Set Eucl[ι])))
    (hVΩ : closure (V : Set Eucl[ι]) ⊆ Ω)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    ∀ m, ∃ z : Wkp μ V 2 m, Wkp.value m z =ᵐ[μ.restrict V]
      tensorL2ChartObservation g B a hK ha Ω hΩ v := by
  exact exists_Wkp_hodgeMode_observation g u 0 (by simpa only [zero_smul] using hu)
    a hK ha Ω hΩ V hV hVΩ B
