import Continuation.SpinCCompatibility.Donor.SpinCConnectionDescent
import Continuation.SpinCCompatibility.Donor.NativeDiracCoframe

/-! Selected native SpinC declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/



namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix ComplexConjugate
open TwoFormRepresentation4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

theorem bundleDiracPlus_localFormula [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q)
    {s : ∀ x, C.positiveCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) :
    (C.negativeCore.localTriv i ⟨x, bundleDiracPlus A g q s x⟩).2 =
      ∑ a : Fin 4, chiralSymbolPlus (EuclideanSpace.single a 1)
        (mvfderiv I (coreChartCoordinates C.positiveRealCore i s) x
          (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
        A.positiveForm i x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
          (coreChartCoordinates C.positiveRealCore i s x)) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  rw [bundleDiracPlus_coframe A g q s x (q i x)]
  let v : Fin 4 → negativeSpinors := fun a =>
    C.bundleCliffordPlus q x ((q i x).symm (EuclideanSpace.single a 1))
      (A.positiveCovariantDerivative s x ((q i x).symm (EuclideanSpace.single a 1)))
  change C.negativeCore.coordChange (C.indexAt x) i x (∑ a : Fin 4, v a) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hc := C.bundleCliffordPlus_localTriv q hq i x hx
    ((q i x).symm (EuclideanSpace.single a 1))
    (A.positiveCovariantDerivative s x ((q i x).symm (EuclideanSpace.single a 1)))
  rw [(q i x).apply_symm_apply] at hc
  exact hc.trans (congrArg (chiralSymbolPlus (EuclideanSpace.single a 1))
    (A.positiveCovariantDerivative_localFormula hs i hx
      ((q i x).symm (EuclideanSpace.single a 1))))

theorem bundleDiracMinus_localFormula [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q)
    {s : ∀ x, C.negativeCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) :
    (C.positiveCore.localTriv i ⟨x, bundleDiracMinus A g q s x⟩).2 =
      ∑ a : Fin 4, chiralSymbolMinus (EuclideanSpace.single a 1)
        (mvfderiv I (coreChartCoordinates C.negativeRealCore i s) x
          (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
        A.negativeForm i x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
          (coreChartCoordinates C.negativeRealCore i s x)) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  rw [bundleDiracMinus_coframe A g q s x (q i x)]
  let v : Fin 4 → positiveSpinors := fun a =>
    C.bundleCliffordMinus q x ((q i x).symm (EuclideanSpace.single a 1))
      (A.negativeCovariantDerivative s x ((q i x).symm (EuclideanSpace.single a 1)))
  change C.positiveCore.coordChange (C.indexAt x) i x (∑ a : Fin 4, v a) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hc := C.bundleCliffordMinus_localTriv q hq i x hx
    ((q i x).symm (EuclideanSpace.single a 1))
    (A.negativeCovariantDerivative s x ((q i x).symm (EuclideanSpace.single a 1)))
  rw [(q i x).apply_symm_apply] at hc
  exact hc.trans (congrArg (chiralSymbolMinus (EuclideanSpace.single a 1))
    (A.negativeCovariantDerivative_localFormula hs i hx
      ((q i x).symm (EuclideanSpace.single a 1))))

end
end IndexTheory.Index.Spin4
