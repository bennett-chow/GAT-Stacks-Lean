import Continuation.SpinCCompatibility.Donor.NativeSmoothTestOperators

/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/

noncomputable section
namespace IndexTheory.Index.Spin4.WeakDirac4
open Bundle MeasureTheory Filter Set
open DifferentialGeometry
open scoped Manifold ContDiff Topology
open scoped IndexTheory.Index.ComplexSmoothSections

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

theorem bundleDiracPlus_eq_zero_of_eventually_zero
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hs : ∀ᶠ y in 𝓝 x, s y = 0) : bundleDiracPlus A g q s x = 0 := by
  have hc := A.positiveCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    s.mdifferentiableAt
    (0 : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber).mdifferentiableAt
    Filter.univ_mem hs
  have hz : A.positiveCovariantDerivative s x = 0 := by
    change A.positiveCovariantDerivative s x = A.positiveCovariantDerivative 0 x at hc
    rw [A.positiveCovariantDerivative.zero] at hc
    exact hc
  rw [bundleDiracPlus_selectedFormula, hz]
  change (∑ j : Fin 4, chiralSymbolPlus (EuclideanSpace.single j 1) (0 : positiveSpinors)) =
    (0 : negativeSpinors)
  simp only [map_zero, Finset.sum_const_zero]

theorem bundleDiracMinus_eq_zero_of_eventually_zero
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hs : ∀ᶠ y in 𝓝 x, s y = 0) : bundleDiracMinus A g q s x = 0 := by
  have hc := A.negativeCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    s.mdifferentiableAt
    (0 : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber).mdifferentiableAt
    Filter.univ_mem hs
  have hz : A.negativeCovariantDerivative s x = 0 := by
    change A.negativeCovariantDerivative s x = A.negativeCovariantDerivative 0 x at hc
    rw [A.negativeCovariantDerivative.zero] at hc
    exact hc
  rw [bundleDiracMinus_selectedFormula, hz]
  change (∑ j : Fin 4, chiralSymbolMinus (EuclideanSpace.single j 1) (0 : negativeSpinors)) =
    (0 : positiveSpinors)
  simp only [map_zero, Finset.sum_const_zero]

theorem bundleDiracPlus_eq_zero_of_notMem_tsupport
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hx : x ∉ tsupport (fun y => ‖s y‖)) : bundleDiracPlus A g q s x = 0 := by
  apply bundleDiracPlus_eq_zero_of_eventually_zero A g q s
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  exact norm_eq_zero.mp hy

theorem bundleDiracMinus_eq_zero_of_notMem_tsupport
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hx : x ∉ tsupport (fun y => ‖s y‖)) : bundleDiracMinus A g q s x = 0 := by
  apply bundleDiracMinus_eq_zero_of_eventually_zero A g q s
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  exact norm_eq_zero.mp hy

theorem tsupport_bundleDiracPlus_subset
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    tsupport (fun y => ‖bundleDiracPlus A g q s y‖) ⊆ tsupport (fun y => ‖s y‖) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  change ‖bundleDiracPlus A g q s x‖ = 0
  rw [bundleDiracPlus_eq_zero_of_notMem_tsupport A g q s h, norm_zero]

theorem tsupport_bundleDiracMinus_subset
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    tsupport (fun y => ‖bundleDiracMinus A g q s y‖) ⊆ tsupport (fun y => ‖s y‖) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  change ‖bundleDiracMinus A g q s x‖ = 0
  rw [bundleDiracMinus_eq_zero_of_notMem_tsupport A g q s h, norm_zero]

end IndexTheory.Index.Spin4.WeakDirac4
end
