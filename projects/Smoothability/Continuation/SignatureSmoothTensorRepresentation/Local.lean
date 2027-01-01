import Continuation.SignatureHodgeLocalRegularity.AllOrders
import Continuation.SignatureSmoothTensorRepresentation.ChartCover
import Continuation.SignatureHaarSobolev.Smooth

/-! Locally smooth native tensor representatives for the actual Hodge eigenspaces. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory DifferentialGeometry Smoothability TauCeti
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- Every genuine Hodge mode agrees near each point with a globally smooth ordered tensor
when evaluated on all smooth scalar-tensor tests supported in that neighborhood. -/
theorem exists_hodgeMode_local_test_representative (g : SmoothRiemannianMetric I M)
    (u : (hodgeLaplacianTwoFormL2 g).domain) (rate : ℝ)
    (hu : hodgeLaplacianTwoFormL2 g u = rate • (u : (tensorL2AlternatingProjection g 2).range))
    (a : M) :
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    let T := (SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2)).toLinearMap.comp
      (smoothCovariantFieldToTensor g 2)
    ∃ U : Opens M, a ∈ U ∧ ∃ A : Tensor0SField ∞ 2 (I := I) (M := M),
      ∀ (B : Tensor0SField ∞ 2 (I := I) (M := M)) (ψ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
        tsupport (ψ : M → ℝ) ⊆ U →
          inner ℝ v (T (tensor0SFieldSmulByFun ∞ (ψ : M → ℝ) ψ.contMDiff B)) =
          inner ℝ (T A) (T (tensor0SFieldSmulByFun ∞ (ψ : M → ℝ) ψ.contMDiff B)) := by
  let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
  refine exists_local_test_representative_of_all_local_smooth_observations g v ?_ a
  intro b K hK hb Ω V hΩ hV hVΩ Q
  let O := (tensorL2ChartObservation g Q b hK hb Ω hΩ v : Eucl[ι] → ℝ)
  let P [MeasurableSpace Eucl[ι]] [BorelSpace Eucl[ι]] (μ : Measure Eucl[ι])
      [μ.IsAddHaarMeasure] : Prop :=
    ∃ s : Eucl[ι] → ℝ, ContDiffOn ℝ ∞ s V ∧ O =ᵐ[μ.restrict V] s
  have hP : P (Module.finBasis ℝ Eucl[ι]).addHaar :=
    exists_contDiffOn_ae_eq_of_forall_Wkp_finBasisHaar
      (fun m => exists_Wkp_hodgeMode_observation g u rate hu b hK hb Ω hΩ V hV hVΩ Q m)
  exact (finBasisHaar_borel_iff @P).mpr hP

end IndexTheory.Analysis
