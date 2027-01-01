import Continuation.SignatureSmoothTensorRepresentation.Global
import Continuation.SignatureHodgeLocalRegularity.AllOrders
import Continuation.SignatureHaarSobolev.Smooth

/-! Smooth realization of every original Hodge two-form eigenmode. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace TauCeti DifferentialGeometry Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped ContDiff Manifold
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- Every eigenmode in the native Hodge graph, including harmonic modes, is a smooth
two-form with exactly the original alternating L² class. -/
theorem exists_smoothForm_of_hodgeMode (g : SmoothRiemannianMetric I M)
    (u : (hodgeLaplacianTwoFormL2 g).domain) (rate : ℝ)
    (hu : hodgeLaplacianTwoFormL2 g u = rate • (u : (tensorL2AlternatingProjection g 2).range)) :
    ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α =
      (u : (tensorL2AlternatingProjection g 2).range) := by
  apply exists_smoothForm_of_all_local_smooth_observations
  intro a K hK ha Ω V hΩ hV hVΩ Q
  exact exists_contDiffOn_ae_eq_of_forall_Wkp_finBasisHaar
    (exists_Wkp_hodgeMode_observation g u rate hu a hK ha Ω hΩ V hV hVΩ Q)

end IndexTheory.Analysis
