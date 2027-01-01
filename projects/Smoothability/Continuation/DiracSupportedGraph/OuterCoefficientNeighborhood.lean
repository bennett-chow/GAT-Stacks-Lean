import Continuation.DiracWeakCutoff.CoefficientAgreement
import Continuation.DiracNegativeFirstJetImage.NegativeCoefficients
import Mathlib.Topology.NhdsSet

/-! A common reconstruction neighborhood also retains the actual outer cutoff. -/
noncomputable section
namespace IndexTheory.Index.Spin4.ChartCoefficientExtension4
open Bundle Filter Set DifferentialGeometry
open ChartCoefficients4 Smoothability.CoefficientExtension
open scoped Manifold ContDiff Topology NNReal

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "CoeffIndex" => Option (Fin (Module.finrank ℝ E4))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- A cutoff equal to one near the original support remains one near its
exact coordinate image under the genuine inverse chart. -/
theorem eventually_chartInverse_outer_one (c : M) (χ η : M → ℝ)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hη : ∀ᶠ x in 𝓝ˢ (tsupport χ), η x = 1) :
    ∀ᶠ y in 𝓝ˢ ((fun x => toEuclidean (extChartAt I c x)) '' tsupport χ),
      η (chartInverse (I := I) c y) = 1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  rintro y ⟨x, hx, rfl⟩
  have hxs : x ∈ (extChartAt I c).source := by
    simpa only [extChartAt_source] using hc hx
  have hi : ContinuousAt (chartInverse (I := I) c)
      (toEuclidean (extChartAt I c x)) := by
    unfold chartInverse
    apply ContinuousAt.comp
    · simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        (continuousAt_extChartAt_symm' hxs)
    · exact toEuclidean.symm.continuous.continuousAt
  have ht : Tendsto (chartInverse (I := I) c)
      (𝓝 (toEuclidean (extChartAt I c x))) (𝓝 x) := by
    simpa only [chartInverse, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I c).left_inv hxs] using hi.tendsto
  exact ht.eventually (eventually_nhdsSet_iff_forall.mp hη x hx)

/-- A single open set retains both existing coefficient families and their derivatives,
and the actual outer cutoff is one there. No extension or cutoff is replaced. -/
theorem exists_open_extendedCoefficients_and_outer_agree (c d : M)
    (χ η : M → ℝ) (hc : tsupport χ ⊆ (chartAt H c).source)
    (hη : ∀ᶠ x in 𝓝ˢ (tsupport χ), η x = 1)
    {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) c d)
    (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport χ ⊆ K) :
    ∃ Ω : Set EuStd, IsOpen Ω ∧
      (fun x => toEuclidean (extChartAt I c x)) '' tsupport χ ⊆ Ω ∧
      Ω ⊆ chartCoefficientDomain (C := C) c d ∧
      (∀ x ∈ Ω, η (chartInverse (I := I) c x) = 1) ∧
      (∀ x ∈ Ω, ∀ k : CoeffIndex,
        extendedPositiveCoefficient A g q c d hK hKΩ k x =
            positiveCoefficientField A g q c d k x ∧
          fderiv ℝ (extendedPositiveCoefficient A g q c d hK hKΩ k) x =
            fderiv ℝ (positiveCoefficientField A g q c d k) x) ∧
      (∀ x ∈ Ω, ∀ k : CoeffIndex,
        extendedNegativeCoefficient A g q c d hK hKΩ k x =
            negativeCoefficientField A g q c d k x ∧
          fderiv ℝ (extendedNegativeCoefficient A g q c d hK hKΩ k) x =
            fderiv ℝ (negativeCoefficientField A g q c d k) x) := by
  obtain ⟨O, hO, hKO, hOd, hp, hn⟩ :=
    exists_open_extendedCoefficients_agree A g q c d hK hKΩ
  obtain ⟨N, hN, hχN, hηN⟩ := eventually_nhdsSet_iff_exists.mp
    (eventually_chartInverse_outer_one (I := I) c χ η hc hη)
  exact ⟨O ∩ N, hO.inter hN, subset_inter (hχK.trans hKO) hχN,
    inter_subset_left.trans hOd, fun x hx => hηN x hx.2,
    fun x hx => hp x hx.1, fun x hx => hn x hx.1⟩

end IndexTheory.Index.Spin4.ChartCoefficientExtension4
