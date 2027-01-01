import IndexTheory.Index.SpinCDefect4
import IndexTheory.Index.SpinCBundleSymbol4

/-! Actual moving-frame consumers of explicitly corrected spin-c overlap lifts.
The cover, metric, and coframes are supplied and unchanged. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.SpinCDefectGeometry4
open SpinCDefect4

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (L : OverlapLifts I M ι) (correction : L.Correction)
  (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- Exact actual tangent-transition matching for the supplied raw lifts and
supplied metric coframes, before the spin-c triple defect is corrected. -/
def RawMatchesMetricCoframes : Prop :=
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  ∀ i j, ∀ x ∈ L.baseSet i ∩ L.baseSet j,
    spinCTangentIsometry (L.transition i j x) = (q i x).symm.trans (q j x)

/-- Explicit central correction preserves precisely the same metric coframes. -/
theorem corrected_matchesMetricCoframes_iff :
    MatchesMetricCoframes (C := L.corrected correction) g q ↔ RawMatchesMetricCoframes L g q := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  change (∀ i j, ∀ x ∈ L.baseSet i ∩ L.baseSet j,
    spinCTangentIsometry ((L.corrected correction).transition i j x) =
      (q i x).symm.trans (q j x)) ↔ _
  simp only [L.corrected_tangent correction]
  rfl

/-- Positive Clifford multiplication in every actual corrected bundle chart;
only raw tangent matching is supplied, not a Clifford descent hypothesis. -/
theorem corrected_bundleSymbolPlus_localTriv
    (hraw : RawMatchesMetricCoframes L g q)
    (i : ι) (x : M) (hx : x ∈ L.baseSet i)
    (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : (L.corrected correction).positiveCore.Fiber x) :
    ((L.corrected correction).negativeCore.localTriv i
      ⟨x, bundleSymbolPlus (C := L.corrected correction) g q x b ψ⟩).2 =
      chiralSymbolPlus ((q i x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
        ((L.corrected correction).positiveCore.localTriv i ⟨x, ψ⟩).2 :=
  bundleSymbolPlus_localTriv g q
    ((corrected_matchesMetricCoframes_iff L correction g q).mpr hraw) i x hx b ψ

/-- Negative Clifford multiplication uses exactly the same corrected cocycle,
metric, coframes, covector, and original dependent bundle fibers. -/
theorem corrected_bundleSymbolMinus_localTriv
    (hraw : RawMatchesMetricCoframes L g q)
    (i : ι) (x : M) (hx : x ∈ L.baseSet i)
    (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : (L.corrected correction).negativeCore.Fiber x) :
    ((L.corrected correction).positiveCore.localTriv i
      ⟨x, bundleSymbolMinus (C := L.corrected correction) g q x b ψ⟩).2 =
      chiralSymbolMinus ((q i x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
        ((L.corrected correction).negativeCore.localTriv i ⟨x, ψ⟩).2 :=
  bundleSymbolMinus_localTriv g q
    ((corrected_matchesMetricCoframes_iff L correction g q).mpr hraw) i x hx b ψ

end IndexTheory.Index.Spin4.SpinCDefectGeometry4
