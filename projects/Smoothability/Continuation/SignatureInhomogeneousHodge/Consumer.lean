import Continuation.SignatureInhomogeneousHodge.All

/-! The genuine Green response to a difference of geometric sources. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
open IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 2) (B : Tensor0SField ∞ 2 (I := I) (M := M)) (a : M)
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
    (Ω V : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt (H := H) (M := M) I a) '' K)
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVΩ : closure (V : Set Eucl[ι]) ⊆ Ω) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let R := twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 (α - β))
    ∃ h : Eucl[ι] → ℝ, ContDiffOn ℝ ∞ h V ∧
      (tensorL2ChartObservation g B a hK ha Ω hΩ R : Eucl[ι] → ℝ) =ᵐ[μ.restrict V] h := by
  exact exists_smooth_hodgeGreen_observation g (α - β) B a hK ha Ω V hΩ hV hVΩ
