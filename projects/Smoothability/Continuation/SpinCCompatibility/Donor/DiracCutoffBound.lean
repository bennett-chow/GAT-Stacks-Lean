import Continuation.SpinCCompatibility.Donor.DiracInverseChart
import Continuation.SpinCCompatibility.Donor.NativeDiracSupport
import Continuation.SpinCCompatibility.Analysis.ReverseChartNorm
import Continuation.SpinCCompatibility.Donor.NativeSmoothTestOperators
import Continuation.SpinCCompatibility.Donor.SectionL2Norm
import Continuation.SpinCCompatibility.GraphReverseEnergy
/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.Spin4.DiracChartEstimate4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
open scoped IndexTheory.Index.ComplexSmoothSections

section ChartDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual zero-extended H1 coordinate has the ordinary inverse-chart
derivative composed with the fixed Euclidean identification. -/
theorem fderiv_pushed_apply (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) {u : M → F}
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u ((extChartAt I a).symm z))
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    fderiv ℝ (pushed I a u) (toEuclidean z) v =
      fderiv ℝ (u ∘ (extChartAt I a).symm) z (toEuclidean.symm v) := by
  have hi := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (u ∘ (extChartAt I a).symm) z :=
    (hu.comp z hi).differentiableAt
  have ht : toEuclidean z ∈ chartTargetEuclid (I := I) a := ⟨z, hz, rfl⟩
  have heq : pushed I a u =ᶠ[𝓝 (toEuclidean z)]
      (u ∘ (extChartAt I a).symm) ∘ toEuclidean.symm := by
    filter_upwards [(chartTargetEuclid_isOpen (I := I) a).mem_nhds ht] with y hy
    exact pushed_apply_of_mem I a u hy
  rw [heq.fderiv_eq]
  have hd' : HasFDerivAt (u ∘ (extChartAt I a).symm)
      (fderiv ℝ (u ∘ (extChartAt I a).symm) z) (toEuclidean.symm (toEuclidean z)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hd.hasFDerivAt
  have hc := hd'.comp (toEuclidean z) toEuclidean.symm.hasFDerivAt
  simpa only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using congrArg (fun L => L v) hc.fderiv

/-- Genuine manifold directional derivatives are the exact H1 chart
derivatives on the transported tangent vector. No support or global smoothness
assumption is needed for this local identity. -/
theorem mvfderiv_inverseChart_eq_fderiv_pushed (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) {u : M → F}
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u ((extChartAt I a).symm z))
    (X : ∀ x : M, TangentSpace I x) :
    mvfderiv I u ((extChartAt I a).symm z) (X ((extChartAt I a).symm z)) =
      fderiv ℝ (pushed I a u) (toEuclidean z)
        (toEuclidean (frameChartDirection a X z)) := by
  rw [fderiv_pushed_apply a hz hu, ContinuousLinearEquiv.symm_apply_apply,
    BundleSquareTransport4.fderiv_inverseChart_apply a hz hu,
    mfderiv_inverseChart_frameChartDirection a X hz]

/-- The preceding comparison at any point of the selected base-chart source;
the tangent coordinates are those of its actual tangent trivialization. -/
theorem mvfderiv_eq_fderiv_pushed (a : M) {x : M}
    (hx : x ∈ (chartAt H a).source) {u : M → F}
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u x) (X : ∀ y : M, TangentSpace I y) :
    mvfderiv I u x (X x) =
      fderiv ℝ (pushed I a u) (toEuclidean (extChartAt I a x))
        (toEuclidean (chartESectionRepr (I := I) a X x)) := by
  have hxs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hx
  have h := mvfderiv_inverseChart_eq_fderiv_pushed a ((extChartAt I a).map_source hxs)
    (by simpa only [(extChartAt I a).left_inv hxs] using hu) X
  have hc : (extChartAt I a).symm (extChartAt I a x) = x := (extChartAt I a).left_inv hxs
  rw [hc] at h
  simpa only [frameChartDirection, hc] using h

end ChartDerivative
section ChiralCutoffs
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem positiveCoordinates_cutoff_eventuallyEq (b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hx : x ∈ C.baseSet (C.indexAt b)) :
    coreChartCoordinates C.positiveRealCore (C.indexAt b) (ρ • s) =ᶠ[𝓝 x]
      cutoffCoordinates I b ρ s := by
  filter_upwards [(C.isOpen_baseSet (C.indexAt b)).mem_nhds hx] with y hy
  exact (cutoffCoordinates_eq_trivialization_cutoff b ρ s hy).symm

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem negativeCoordinates_cutoff_eventuallyEq (b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hx : x ∈ C.baseSet (C.indexAt b)) :
    coreChartCoordinates C.negativeRealCore (C.indexAt b) (ρ • s) =ᶠ[𝓝 x]
      cutoffCoordinates I b ρ s := by
  filter_upwards [(C.isOpen_baseSet (C.indexAt b)).mem_nhds hx] with y hy
  exact (cutoffCoordinates_eq_trivialization_cutoff b ρ s hy).symm

variable {C} (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)

include hmatch in
/-- The actual positive Dirac operator on a cutoff section uses precisely
the zero-extended coordinate function whose partials enter the H1 graph. -/
theorem bundleDiracPlus_cutoff_chartFormula (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    (C.negativeCore.localTriv (C.indexAt b) ⟨x, bundleDiracPlus A g q
      (ρ • s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x⟩).2 =
      ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
        (fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
          (toEuclidean (chartESectionRepr (I := I) a
            (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1)) x)) +
          A.positiveForm (C.indexAt b) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))
            (cutoffCoordinates I b ρ s x)) := by
  have he := positiveCoordinates_cutoff_eventuallyEq C b ρ s hxb
  have hd : mvfderiv I (coreChartCoordinates C.positiveRealCore (C.indexAt b) (ρ • s)) x =
      mvfderiv I (cutoffCoordinates I b ρ s) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    rw [he.self_of_nhds]
    rfl
  rw [bundleDiracPlus_localFormula A g q hmatch (ρ • s).mdifferentiableAt
    (C.indexAt b) hxb, hd, he.self_of_nhds]
  apply Finset.sum_congr rfl
  intro r _
  rw [mvfderiv_eq_fderiv_pushed a hxa
    ((contMDiff_cutoffCoordinates I b ρ.contMDiff hb s).mdifferentiable (by simp) x)
    (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))]
  rfl

include hmatch in
/-- The actual negative Dirac operator on a cutoff section uses precisely
the zero-extended coordinate function whose partials enter the H1 graph. -/
theorem bundleDiracMinus_cutoff_chartFormula (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    (C.positiveCore.localTriv (C.indexAt b) ⟨x, bundleDiracMinus A g q
      (ρ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x⟩).2 =
      ∑ r : Fin 4, chiralSymbolMinus (EuclideanSpace.single r 1)
        (fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
          (toEuclidean (chartESectionRepr (I := I) a
            (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1)) x)) +
          A.negativeForm (C.indexAt b) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))
            (cutoffCoordinates I b ρ s x)) := by
  have he := negativeCoordinates_cutoff_eventuallyEq C b ρ s hxb
  have hd : mvfderiv I (coreChartCoordinates C.negativeRealCore (C.indexAt b) (ρ • s)) x =
      mvfderiv I (cutoffCoordinates I b ρ s) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    rw [he.self_of_nhds]
    rfl
  rw [bundleDiracMinus_localFormula A g q hmatch (ρ • s).mdifferentiableAt
    (C.indexAt b) hxb, hd, he.self_of_nhds]
  apply Finset.sum_congr rfl
  intro r _
  rw [mvfderiv_eq_fderiv_pushed a hxa
    ((contMDiff_cutoffCoordinates I b ρ.contMDiff hb s).mdifferentiable (by simp) x)
    (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))]
  rfl

/-- The coefficient bound is computed from the actual coordinate frame and
the actual positive connection, with fixed Clifford operator norms. -/
def positiveChartCoefficientBound (a b : M) (x : M) : ℝ :=
  ∑ r : Fin 4,
    ‖(chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ‖ *
      (‖toEuclidean (chartESectionRepr (I := I) a
        (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1)) x)‖ +
        ‖A.positiveForm (C.indexAt b) x
          (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖)

omit [I.Boundaryless] in
theorem positiveChartCoefficientBound_nonneg (a b : M) (x : M) :
    0 ≤ positiveChartCoefficientBound A g q a b x := by
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))

omit [I.Boundaryless] in
theorem continuousOn_positiveChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ContinuousOn (positiveChartCoefficientBound A g q a b) K := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply tendsto_finsetSum
  intro r _
  apply continuousAt_const.mul
  apply ContinuousAt.add
  · apply ContinuousAt.norm
    have hbase : x ∈ (trivializationAt E4 (TangentSpace I) a).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using ha hx
    have hX := ((R.frame_smooth (C.indexAt b) r).contMDiffAt
      ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx)))
    have hc := (contMDiffAt_section_iff_chartE I a _ hbase).mp hX
    exact toEuclidean.continuous.continuousAt.comp hc.continuousAt
  · exact (((R.positiveForm_smooth (C.indexAt b) r).contMDiffAt
      ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx))).continuousAt).norm

omit [I.Boundaryless] in
theorem exists_positiveChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (hK : IsCompact K) (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, positiveChartCoefficientBound A g q a b x ≤ B := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuousOn_positiveChartCoefficientBound A g q R a b ha hb)
  exact ⟨max B 0, le_max_right _ _, fun x hx =>
    (hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

include hmatch in
/-- Pointwise estimate for the ACTUAL cutoff Dirac output, using the exact
H1 coordinate function and its actual ordinary coordinate partials. -/
theorem norm_bundleDiracPlus_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    ‖bundleDiracPlus A g q
      (ρ • s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x‖ ≤
      positiveChartCoefficientBound A g q a b x *
        (‖cutoffCoordinates I b ρ s x‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
              (EuclideanSpace.single k 1)‖) := by
  rw [← HermitianSectionLocalL2.norm_trivializationAt (F := negativeSpinors) b x hxb
    (bundleDiracPlus A g q
      (ρ • s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x)]
  change ‖(C.negativeCore.localTriv (C.indexAt b) ⟨x, bundleDiracPlus A g q
    (ρ • s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x⟩).2‖ ≤ _
  rw [bundleDiracPlus_cutoff_chartFormula A g q hmatch a b ρ hb s hxa hxb]
  exact norm_firstOrder_sum_le
    (fun r => (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars
      ℝ)
    (fun r => toEuclidean (chartESectionRepr (I := I) a
      (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) x))
    (fun r => A.positiveForm (C.indexAt b) x
      (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)))
    (fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x)))
    (cutoffCoordinates I b ρ s x)

/-- The coefficient bound is computed from the actual coordinate frame and
the actual negative connection, with fixed Clifford operator norms. -/
def negativeChartCoefficientBound (a b : M) (x : M) : ℝ :=
  ∑ r : Fin 4,
    ‖(chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ‖ *
      (‖toEuclidean (chartESectionRepr (I := I) a
        (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1)) x)‖ +
        ‖A.negativeForm (C.indexAt b) x
          (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖)

omit [I.Boundaryless] in
theorem negativeChartCoefficientBound_nonneg (a b : M) (x : M) :
    0 ≤ negativeChartCoefficientBound A g q a b x := by
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))

omit [I.Boundaryless] in
theorem continuousOn_negativeChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ContinuousOn (negativeChartCoefficientBound A g q a b) K := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply tendsto_finsetSum
  intro r _
  apply continuousAt_const.mul
  apply ContinuousAt.add
  · apply ContinuousAt.norm
    have hbase : x ∈ (trivializationAt E4 (TangentSpace I) a).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using ha hx
    have hX := ((R.frame_smooth (C.indexAt b) r).contMDiffAt
      ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx)))
    have hc := (contMDiffAt_section_iff_chartE I a _ hbase).mp hX
    exact toEuclidean.continuous.continuousAt.comp hc.continuousAt
  · exact (((R.negativeForm_smooth (C.indexAt b) r).contMDiffAt
      ((C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx))).continuousAt).norm

omit [I.Boundaryless] in
theorem exists_negativeChartCoefficientBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set M} (hK : IsCompact K) (ha : K ⊆ (chartAt H a).source)
    (hb : K ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, negativeChartCoefficientBound A g q a b x ≤ B := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuousOn_negativeChartCoefficientBound A g q R a b ha hb)
  exact ⟨max B 0, le_max_right _ _, fun x hx =>
    (hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

include hmatch in
/-- Pointwise estimate for the ACTUAL cutoff Dirac output, using the exact
H1 coordinate function and its actual ordinary coordinate partials. -/
theorem norm_bundleDiracMinus_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hxa : x ∈ (chartAt H a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    ‖bundleDiracMinus A g q
      (ρ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x‖ ≤
      negativeChartCoefficientBound A g q a b x *
        (‖cutoffCoordinates I b ρ s x‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x))
              (EuclideanSpace.single k 1)‖) := by
  rw [← HermitianSectionLocalL2.norm_trivializationAt (F := positiveSpinors) b x hxb
    (bundleDiracMinus A g q
      (ρ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x)]
  change ‖(C.positiveCore.localTriv (C.indexAt b) ⟨x, bundleDiracMinus A g q
    (ρ • s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x⟩).2‖ ≤ _
  rw [bundleDiracMinus_cutoff_chartFormula A g q hmatch a b ρ hb s hxa hxb]
  exact norm_firstOrder_sum_le
    (fun r => (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars
      ℝ)
    (fun r => toEuclidean (chartESectionRepr (I := I) a
      (fun y => ((q (C.indexAt b) y).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) x))
    (fun r => A.negativeForm (C.indexAt b) x
      (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)))
    (fderiv ℝ (chartCoordinatesLinear I a b ρ s) (toEuclidean (extChartAt I a x)))
    (cutoffCoordinates I b ρ s x)

end ChiralCutoffs

section SectionL2
open MeasureTheory HermitianSectionL2 HermitianSectionChartReconstruction
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
  [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One reverse density constant controls every actual smooth bundle section
supported in the same compact set, through its actual zero-extended coordinates. -/
theorem exists_smooth_norm_le_pushed_sectionCoordinates (g : SmoothRiemannianMetric I M)
    (a b : M) {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source)
    (hKb : K ⊆ (trivializationAt F V b).baseSet) :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) s x‖) ⊆ K →
      ‖s‖ ≤ C * (eLpNorm
        (pushed I a (sectionCoordinates b (toSection I (riemannianVolumeMeasure I M g) s)))
        2 volume).toReal := by
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_le_pushed (F := F) I g a hK hKa
  refine ⟨C, hC, ?_⟩
  intro s hs
  let μ := riemannianVolumeMeasure I M g
  let u := sectionCoordinates b (toSection I μ s)
  have hu : ContMDiff I 𝓘(ℝ, F) ∞ u :=
    contMDiff_sectionCoordinates b (toSection I μ s) (hs.trans hKb)
  have huK : tsupport u ⊆ K := (sectionCoordinates_tsupport b (toSection I μ s)).trans hs
  have hp := pushed_memLp I a hK hKa huK hu
  have hnorm : (fun x => ‖u x‖) = fun x => ‖toSection I μ s x‖ :=
    funext (norm_sectionCoordinates b (toSection I μ s) (hs.trans hKb))
  have hn : eLpNorm u 2 μ = eLpNorm (fun x => ‖toSection I μ s x‖) 2 μ := by
    rw [← eLpNorm_norm u hu.continuous.aestronglyMeasurable, hnorm]
  have h := hbound u hu huK
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hp.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, hn] at ht
  rw [smoothL2_norm_eq_eLpNorm_norm I μ s]
  exact ht

end SectionL2

section LocalDiracL2
open MeasureTheory HermitianSectionL2 DifferentialGeometry.Integral.Measure
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def positiveCutoffSection (ρ : C^∞⟮I, M; ℝ⟯) (s : PositiveSmoothL2 C g) : PositiveSmoothL2 C g :=
  (ρ • toSection I (riemannianVolumeMeasure I M g) s :
    ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)

def negativeCutoffSection (ρ : C^∞⟮I, M; ℝ⟯) (s : NegativeSmoothL2 C g) : NegativeSmoothL2 C g :=
  (ρ • toSection I (riemannianVolumeMeasure I M g) s :
    ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)

/-- A fixed nonnegative constant controls the actual positive Dirac image of
every cutoff section by the exact value and derivative coordinates used in H1. -/
theorem exists_norm_positiveTestOperator_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖WeakDirac4.positiveTestOperator A g q hmatch R (positiveCutoffSection g ρ s)‖ ≤
        B * (‖smoothChartL2 I g a b ρ.contMDiff ha hb s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I a b ρ.contMDiff ha hb (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨B, hB, hbound⟩ := exists_positiveChartCoefficientBound A g q R a b hK ha hb
  obtain ⟨D, hD, hreverse⟩ := exists_smooth_norm_le_pushed_sectionCoordinates
    (F := negativeSpinors) (V := C.negativeCore.Fiber) g a b hK ha hb
  refine ⟨D * B, mul_nonneg hD.le hB, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber := ρ • toSection I μ s
  let d : NegativeSmoothL2 C g := WeakDirac4.positiveTestOperator A g q hmatch R t
  have hds : tsupport (fun x => ‖toSection I μ d x‖) ⊆ tsupport (ρ : M → ℝ) :=
    (WeakDirac4.tsupport_bundleDiracPlus_subset A g q t).trans
      (tsupport_norm_cutoff_section ρ (toSection I μ s))
  let u := sectionCoordinates b (toSection I μ d)
  let v := cutoffCoordinates I b ρ (toSection I μ s)
  let w (k : Fin (Module.finrank ℝ E4)) := fun y =>
    fderiv ℝ (chartCoordinatesLinear I a b ρ (toSection I μ s)) y (EuclideanSpace.single k 1)
  have hu : ContMDiff I 𝓘(ℝ, negativeSpinors) ∞ u :=
    contMDiff_sectionCoordinates b (toSection I μ d) (hds.trans hb)
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) :=
    (sectionCoordinates_tsupport b (toSection I μ d)).trans hds
  have hp := pushed_memLp I a hK ha huK hu
  have hpoint : ∀ y, ‖pushed I a u y‖ ≤ B * (‖pushed I a v y‖ + ∑ k, ‖w k y‖) := by
    apply norm_pushed_le_of_bound a hB huK
    intro x hx
    rw [norm_sectionCoordinates b (toSection I μ d) (hds.trans hb) x]
    exact (norm_bundleDiracPlus_cutoff_le A g q hmatch a b ρ hb
      (toSection I μ s) (ha hx) (hb hx)).trans
        (mul_le_mul_of_nonneg_right (hbound x hx)
          (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
  have hv := chartCoordinates_memLp I a b ρ.contMDiff ha hb (toSection I μ s)
  have hw (k : Fin (Module.finrank ℝ E4)) :=
    chartCoordinates_fderiv_memLp I a b ρ.contMDiff ha hb (toSection I μ s)
      (EuclideanSpace.single k 1)
  have hlocal := toReal_eLpNorm_le_of_norm_le_add_sum hB hp.aestronglyMeasurable hv hw hpoint
  have hglobal := (hreverse d hds).trans (mul_le_mul_of_nonneg_left hlocal hD.le)
  simpa only [smoothChartL2, derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk,
    Lp.norm_toLp, mul_assoc, d, positiveCutoffSection, t, u, v, w, μ] using hglobal

/-- A fixed nonnegative constant controls the actual negative Dirac image of
every cutoff section by the exact value and derivative coordinates used in H1. -/
theorem exists_norm_negativeTestOperator_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖WeakDirac4.negativeTestOperator A g q hmatch R (negativeCutoffSection g ρ s)‖ ≤
        B * (‖smoothChartL2 I g a b ρ.contMDiff ha hb s‖ +
          ∑ k : Fin (Module.finrank ℝ E4),
            ‖derivativeL2Linear I a b ρ.contMDiff ha hb (EuclideanSpace.single k 1)
              (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨B, hB, hbound⟩ := exists_negativeChartCoefficientBound A g q R a b hK ha hb
  obtain ⟨D, hD, hreverse⟩ := exists_smooth_norm_le_pushed_sectionCoordinates
    (F := positiveSpinors) (V := C.positiveCore.Fiber) g a b hK ha hb
  refine ⟨D * B, mul_nonneg hD.le hB, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber := ρ • toSection I μ s
  let d : PositiveSmoothL2 C g := WeakDirac4.negativeTestOperator A g q hmatch R t
  have hds : tsupport (fun x => ‖toSection I μ d x‖) ⊆ tsupport (ρ : M → ℝ) :=
    (WeakDirac4.tsupport_bundleDiracMinus_subset A g q t).trans
      (tsupport_norm_cutoff_section ρ (toSection I μ s))
  let u := sectionCoordinates b (toSection I μ d)
  let v := cutoffCoordinates I b ρ (toSection I μ s)
  let w (k : Fin (Module.finrank ℝ E4)) := fun y =>
    fderiv ℝ (chartCoordinatesLinear I a b ρ (toSection I μ s)) y (EuclideanSpace.single k 1)
  have hu : ContMDiff I 𝓘(ℝ, positiveSpinors) ∞ u :=
    contMDiff_sectionCoordinates b (toSection I μ d) (hds.trans hb)
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) :=
    (sectionCoordinates_tsupport b (toSection I μ d)).trans hds
  have hp := pushed_memLp I a hK ha huK hu
  have hpoint : ∀ y, ‖pushed I a u y‖ ≤ B * (‖pushed I a v y‖ + ∑ k, ‖w k y‖) := by
    apply norm_pushed_le_of_bound a hB huK
    intro x hx
    rw [norm_sectionCoordinates b (toSection I μ d) (hds.trans hb) x]
    exact (norm_bundleDiracMinus_cutoff_le A g q hmatch a b ρ hb
      (toSection I μ s) (ha hx) (hb hx)).trans
        (mul_le_mul_of_nonneg_right (hbound x hx)
          (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
  have hv := chartCoordinates_memLp I a b ρ.contMDiff ha hb (toSection I μ s)
  have hw (k : Fin (Module.finrank ℝ E4)) :=
    chartCoordinates_fderiv_memLp I a b ρ.contMDiff ha hb (toSection I μ s)
      (EuclideanSpace.single k 1)
  have hlocal := toReal_eLpNorm_le_of_norm_le_add_sum hB hp.aestronglyMeasurable hv hw hpoint
  have hglobal := (hreverse d hds).trans (mul_le_mul_of_nonneg_left hlocal hD.le)
  simpa only [smoothChartL2, derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk,
    Lp.norm_toLp, mul_assoc, d, negativeCutoffSection, t, u, v, w, μ] using hglobal


end LocalDiracL2
end IndexTheory.Index.Spin4.DiracChartEstimate4
