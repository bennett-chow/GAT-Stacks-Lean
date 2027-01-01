import Continuation.SignatureInhomogeneousHodge.Regularity
import Continuation.SignatureHodgeLocalRegularity.AllOrders
import Continuation.SignatureHodgeGreen.Inverse

/-! Interior smoothness of the native Green solution for every original smooth two-form. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- The observation of the actual Green solution of any smooth two-form agrees almost
everywhere with a smooth scalar on every compactly contained chart open. The harmonic
component of the input is removed by the native Green identity. -/
theorem exists_smooth_hodgeGreen_observation (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) (B : Tensor0SField ∞ 2 (I := I) (M := M)) (a : M)
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
    (Ω V : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt (H := H) (M := M) I a) '' K)
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVΩ : closure (V : Set Eucl[ι]) ⊆ Ω) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let R := twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α)
    ∃ h : Eucl[ι] → ℝ, ContDiffOn ℝ ∞ h V ∧
      (tensorL2ChartObservation g B a hK ha Ω hΩ R : Eucl[ι] → ℝ) =ᵐ[μ.restrict V] h := by
  let x := smoothFormToAlternatingL2 g 2 α
  let u : (hodgeLaplacianTwoFormL2 g).domain :=
    ⟨twoFormCurvatureGreen g x, twoFormCurvatureGreen_mem_hodgeLaplacianTwoFormL2_domain g x⟩
  let P := eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹
  have hP : P.starProjection x ∈ (hodgeLaplacianTwoFormL2 g).ker := by
    rw [hodgeLaplacianTwoFormL2_ker]
    exact P.starProjection_apply_mem x
  obtain ⟨v, hv, hzero⟩ := LinearPMap.mem_ker_iff.mp hP
  have hmode : hodgeLaplacianTwoFormL2 g v =
      (0 : ℝ) • (v : (tensorL2AlternatingProjection g 2).range) := by
    rw [zero_smul]
    exact hzero
  let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
    tensorL2ChartObservation g Q a hK ha Ω hΩ
  have he : hodgeLaplacianTwoFormL2 g u = x - (v : (tensorL2AlternatingProjection g 2).range) :=
    (hodgeLaplacianTwoFormL2_twoFormCurvatureGreen g x).trans (congrArg (x - ·) hv)
  apply Smoothability.exists_contDiffOn_ae_eq_of_forall_Wkp_finBasisHaar
  intro m
  apply exists_Wkp_hodgeDomain_observation g u a hK ha Ω hΩ _ V hV hVΩ B m
  intro U hU hUΩ Q n
  obtain ⟨w, hw⟩ := exists_Wkp_smoothCcTensor_chartObservation g Q (smoothFormToTensor g α)
    a hK ha Ω U hΩ hU hUΩ n
  obtain ⟨z, hz⟩ := exists_Wkp_hodgeMode_observation g v 0 hmode a hK ha Ω hΩ U hU hUΩ Q n
  have hw' : Wkp.value n w =ᵐ[(Module.finBasis ℝ Eucl[ι]).addHaar.restrict U] T Q x := by
    simpa only [x, smoothFormToAlternatingL2_coe, T] using hw
  have ht : T Q (hodgeLaplacianTwoFormL2 g u) =
      T Q x - T Q (v : (tensorL2AlternatingProjection g 2).range) := by
    rw [he]
    exact (T Q).map_sub _ _
  let A [MeasurableSpace Eucl[ι]] [BorelSpace Eucl[ι]] (μ : Measure Eucl[ι])
      [μ.IsAddHaarMeasure] : Prop :=
    (T Q (hodgeLaplacianTwoFormL2 g u) : Eucl[ι] → ℝ) =ᵐ[μ.restrict U] fun y =>
      T Q x y - T Q (v : (tensorL2AlternatingProjection g 2).range) y
  have hA : A (Module.finBasis ℝ Eucl[ι]).addHaar :=
    (Smoothability.finBasisHaar_borel_iff @A).mp (by
      let : MeasurableSpace Eucl[ι] := borel Eucl[ι]
      let : BorelSpace Eucl[ι] := ⟨rfl⟩
      change (T Q (hodgeLaplacianTwoFormL2 g u) : Eucl[ι] → ℝ) =ᵐ[_] _
      rw [ht]
      exact ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hUΩ) (Lp.coeFn_sub _ _))
  refine ⟨w - z, ?_⟩
  change Wkp.valueL n (w - z) =ᵐ[_] _
  rw [map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
  filter_upwards [Lp.coeFn_sub (Wkp.value n w) (Wkp.value n z), hw', hz, hA] with y hy hwz hzz hA'
  exact (hy.trans (congrArg₂ (· - ·) hwz hzz)).trans hA'.symm

end IndexTheory.Analysis
