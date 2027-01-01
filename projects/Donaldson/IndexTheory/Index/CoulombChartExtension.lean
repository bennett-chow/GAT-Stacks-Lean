import IndexTheory.Index.ActualCoulombZeroChart4
import IndexTheory.Index.ActualCoulombCoefficientRegularity4
import IndexTheory.Index.SpinorChartCoefficientExtension4
import IndexTheory.Index.CoulombCutoffSupport4
import Mathlib.Tactic.Linter

/-!
# P3: the Coulomb operator in a chart, with compactly supported smooth coefficients

Codex's `zero_chart_operator_formula` writes the fixed-frame value of `(δ, d⁺)(ρ α)` at a chart
point as `firstOrder (principalCoefficient) (zerothCoefficient θ)` applied to the chart vector of
`ρ α` in the spin-frame cover `spinMetricCover C q hq`. The coefficients are smooth only on the
chart coefficient domain. Here they are extended (`CoefficientExtension.compactExtension`) from a
compact set `K` of that domain to smooth compactly supported fields, and the identity becomes a
global identity of functions on `ℝ⁴` for every cutoff supported over `K`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombChartExtension
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4 ActualCoulombZeroChart4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4 Spin4.ChartCoefficients4
  FirstOrderGraphMollification CoefficientExtension CoulombCutoffSupport4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4
open CovectorChartZeroExtension4 HermitianSectionChartL2 DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

/-- The extended principal coefficients. -/
def extPrincipal (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : Fin (Module.finrank ℝ R4)) :
    EuStd → R4 →L[ℝ] (ℝ × C6) :=
  compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ (principalCoefficient C g q a b k)

/-- The extended zeroth-order coefficient. -/
def extZeroth (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M)) : EuStd → R4 →L[ℝ] (ℝ × C6) :=
  compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ
    (zerothCoefficient C g q hm hq Q a b θ)

include hq in
omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
theorem extPrincipal_contDiff (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : Fin (Module.finrank ℝ R4)) :
    ContDiff ℝ ∞ (extPrincipal C g q a b hK hKΩ k) :=
  contDiff_compactExtension hK _ hKΩ (principalCoefficient_contDiffOn C g q hq a b k)

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
theorem extPrincipal_hasCompactSupport (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : Fin (Module.finrank ℝ R4)) :
    HasCompactSupport (extPrincipal C g q a b hK hKΩ k) :=
  hasCompactSupport_compactExtension hK _ hKΩ _

omit [CompactSpace M] in
theorem extZeroth_contDiff (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M)) :
    ContDiff ℝ ∞ (extZeroth C g q hm hq Q a b hK hKΩ θ) :=
  contDiff_compactExtension hK _ hKΩ (zerothCoefficient_contDiffOn C g q hm hq Q a b θ)

omit [T2Space M] [CompactSpace M] in
theorem extZeroth_hasCompactSupport (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M)) :
    HasCompactSupport (extZeroth C g q hm hq Q a b hK hKΩ θ) :=
  hasCompactSupport_compactExtension hK _ hKΩ _

omit [T2Space M] in
/-- **P3.** The fixed-frame value of `(δ, d⁺)(ρ α)`, pulled back to the chart, is the extended
first-order chart expression of the spin-frame chart vector of `ρ α`, at every point. -/
theorem extended_zero_chart_formula (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hρ : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1)
    {K : Set EuStd} (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b)
    (hρK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport (ρ : M → ℝ) ⊆ K)
    (hηK : ∀ y ∈ K, η (chartInverse (I := I) a y) = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    let θ := cutoffFrameForm (spinMetricCover C q hq) b η hη
    pushed I a (fixedValue C g q hm hq Q (C.indexAt b) (ρ • α)) =
      firstOrder (extPrincipal C g q a b hK hKΩ) (extZeroth C g q hm hq Q a b hK hKΩ θ)
        (fun k => EuclideanSpace.single k 1)
        (chartZeroVector (spinMetricCover C q hq) a b ρ hρ α) := by
  intro θ
  funext y
  by_cases hy : y ∈ K
  · have hyD := hKΩ hy
    have ht : y ∈ chartTargetEuclid (I := I) a := by
      refine ⟨toEuclidean.symm y, ((mem_chartCoefficientDomain (C := C) a b y).mp hyD).1, ?_⟩
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    rw [pushed_apply_of_mem I a _ ht]
    have hf := zero_chart_operator_formula C g q hm hq Q a b ρ η hρ hη hone α y hyD (hηK y hy)
    change fixedValue C g q hm hq Q (C.indexAt b) (ρ • α) (chartInverse (I := I) a y) = _
    rw [hf]
    have hP : ∀ k, extPrincipal C g q a b hK hKΩ k y = principalCoefficient C g q a b k y :=
      fun k => (compactExtension_eventuallyEq hK _ hKΩ _).self_of_nhdsSet hy
    have hZ : extZeroth C g q hm hq Q a b hK hKΩ θ y = zerothCoefficient C g q hm hq Q a b θ y :=
      (compactExtension_eventuallyEq hK _ hKΩ _).self_of_nhdsSet hy
    simp only [firstOrder, hP, hZ]
    rfl
  · have hnot : y ∉ tsupport (chartZeroVector (spinMetricCover C q hq) a b ρ hρ α) :=
      fun h => hy (hρK ((chartZeroVector_regular (spinMetricCover C q hq) a b ρ hρa hρ α).2.2 h))
    have hz := image_eq_zero_of_notMem_tsupport hnot
    have hd := fderiv_of_notMem_tsupport ℝ hnot
    have hR : firstOrder (extPrincipal C g q a b hK hKΩ) (extZeroth C g q hm hq Q a b hK hKΩ θ)
        (fun k => EuclideanSpace.single k 1)
        (chartZeroVector (spinMetricCover C q hq) a b ρ hρ α) y = 0 := by
      simp only [firstOrder, hd, hz, zero_apply, map_zero,
        Finset.sum_const_zero, add_zero]
    rw [hR]
    by_cases ht : y ∈ chartTargetEuclid (I := I) a
    · rw [pushed_apply_of_mem I a _ ht]
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      apply hy
      have hx' := fixed_cutoff_tsupport C g q hm hq Q (C.indexAt b) ρ α hx
      refine hρK ⟨_, hx', ?_⟩
      obtain ⟨z, hz, hzy⟩ := ht
      rw [← hzy, ContinuousLinearEquiv.symm_apply_apply] at *
      simp only [(extChartAt I a).right_inv hz]
    · exact pushed_apply_of_notMem I a _ ht

end IndexTheory.Index.CoulombChartExtension
#lint- only unusedArguments simpNF checkType synTaut
