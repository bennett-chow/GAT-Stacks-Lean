import IndexTheory.Index.SpinCBundleSymbol4
import IndexTheory.Index.SpinorCovariantIntegration4

/-!
# Actual Clifford pairing currents

The original spinor fibers and genuine matching coframes define a complex
cotangent pairing. Its real and imaginary metric duals are actual smooth
tangent sections, proved from fixed local frame formulas. Both chiral Clifford
pairing laws follow from the actual fiber representation's skew adjointness.

The construction has no formal-adjoint or Green-identity hypothesis. Current
divergence and integration remain separate downstream proofs.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.Spin4.CliffordCurrent4
local notation "E4" => EuclideanSpace ℝ (Fin 4)

theorem chiralSymbolPlus_inner (v : E4) (s : positiveSpinors) (t : negativeSpinors) :
    inner ℂ (chiralSymbolPlus v s) t = -inner ℂ s (chiralSymbolMinus v t) := by
  change inner ℂ (fiberSymbol v (s : SpinorFiber)) (t : SpinorFiber) =
    -inner ℂ (s : SpinorFiber) (fiberSymbol v (t : SpinorFiber))
  rw [← (fiberSymbol v).adjoint_inner_right, fiberSymbol_adjoint]
  simp only [LinearMap.neg_apply, inner_neg_right]

theorem chiralSymbolMinus_inner (v : E4) (s : negativeSpinors) (t : positiveSpinors) :
    inner ℂ (chiralSymbolMinus v s) t = -inner ℂ s (chiralSymbolPlus v t) := by
  change inner ℂ (fiberSymbol v (s : SpinorFiber)) (t : SpinorFiber) =
    -inner ℂ (s : SpinorFiber) (fiberSymbol v (t : SpinorFiber))
  rw [← (fiberSymbol v).adjoint_inner_right, fiberSymbol_adjoint]
  simp only [LinearMap.neg_apply, inner_neg_right]

section Bundle
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ y : M, MetricTangentCoframe g y)

def pairingCovector (x : M) (s : C.positiveCore.Fiber x) (t : C.negativeCore.Fiber x) :
    TangentSpace I x →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp
    (((innerSL ℂ (show negativeSpinors from t)).restrictScalars ℝ).comp
      (((positiveSpinorEvaluation (show positiveSpinors from s)).toContinuousLinearMap).comp
        ((q (C.indexAt x) x).toContinuousLinearEquiv g).toContinuousLinearMap))

theorem pairingCovector_apply (x : M) (s : C.positiveCore.Fiber x)
    (t : C.negativeCore.Fiber x) (Y : TangentSpace I x) :
    pairingCovector C g q x s t Y =
      inner ℂ (chiralSymbolPlus ((q (C.indexAt x) x).toContinuousLinearEquiv g Y)
        (show positiveSpinors from s)) (show negativeSpinors from t) := by
  change star (inner ℂ (show negativeSpinors from t)
    (chiralSymbolPlus ((q (C.indexAt x) x).toContinuousLinearEquiv g Y)
      (show positiveSpinors from s))) = _
  exact inner_conj_symm _ _

theorem pairingCovector_eq_bundleCliffordPlus (x : M) (s : C.positiveCore.Fiber x)
    (t : C.negativeCore.Fiber x) (Y : TangentSpace I x) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    pairingCovector C g q x s t Y = inner ℂ (C.bundleCliffordPlus q x Y s) t :=
  pairingCovector_apply C g q x s t Y

theorem bundleCliffordPlus_inner (x : M) (s : C.positiveCore.Fiber x)
    (t : C.negativeCore.Fiber x) (Y : TangentSpace I x) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    inner ℂ (C.bundleCliffordPlus q x Y s) t =
      -inner ℂ s (C.bundleCliffordMinus q x Y t) :=
  chiralSymbolPlus_inner _ _ _

theorem bundleCliffordMinus_inner (x : M) (s : C.negativeCore.Fiber x)
    (t : C.positiveCore.Fiber x) (Y : TangentSpace I x) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    inner ℂ (C.bundleCliffordMinus q x Y s) t =
      -inner ℂ s (C.bundleCliffordPlus q x Y t) :=
  chiralSymbolMinus_inner _ _ _

theorem pairingCovector_localTriv (hq : MatchesMetricCoframes (C := C) g q)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) (s : C.positiveCore.Fiber x)
    (t : C.negativeCore.Fiber x) (Y : TangentSpace I x) :
    pairingCovector C g q x s t Y =
      inner ℂ (chiralSymbolPlus ((q i x).toContinuousLinearEquiv g Y)
        (C.positiveCore.localTriv i ⟨x, s⟩).2) (C.negativeCore.localTriv i ⟨x, t⟩).2 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  rw [pairingCovector_eq_bundleCliffordPlus]
  rw [← C.negativeLocalTriv_inner i x (C.bundleCliffordPlus q x Y s) t,
    C.bundleCliffordPlus_localTriv q hq i x hx]
  rfl

def pairingCurrent (L : ℂ →L[ℝ] ℝ) (s : ∀ x, C.positiveCore.Fiber x)
    (t : ∀ x, C.negativeCore.Fiber x) (x : M) : TangentSpace I x :=
  metricCovectorSharp g x (L.comp (pairingCovector C g q x (s x) (t x)))

theorem pairingCurrent_inner (L : ℂ →L[ℝ] ℝ) (s : ∀ x, C.positiveCore.Fiber x)
    (t : ∀ x, C.negativeCore.Fiber x) (x : M) (Y : TangentSpace I x) :
    g.inner x (pairingCurrent C g q L s t x) Y =
      L (pairingCovector C g q x (s x) (t x) Y) :=
  metricCovectorSharp_inner g x _ Y

theorem pairingCurrent_coframe (hq : MatchesMetricCoframes (C := C) g q)
    (L : ℂ →L[ℝ] ℝ) (s : ∀ x, C.positiveCore.Fiber x)
    (t : ∀ x, C.negativeCore.Fiber x) (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    (a : Fin 4) :
    (q i x).toContinuousLinearEquiv g (pairingCurrent C g q L s t x) a =
      L (inner ℂ (chiralSymbolPlus (EuclideanSpace.single a 1)
        (C.positiveCore.localTriv i ⟨x, s x⟩).2)
          (C.negativeCore.localTriv i ⟨x, t x⟩).2) := by
  rw [pairingCurrent, metricCovectorSharp_coframe]
  change L (pairingCovector C g q x (s x) (t x) _) = _
  rw [pairingCovector_localTriv C g q hq i hx,
    ContinuousLinearEquiv.apply_symm_apply]

theorem pairingCurrent_localFormula (hq : MatchesMetricCoframes (C := C) g q)
    (L : ℂ →L[ℝ] ℝ) (s : ∀ x, C.positiveCore.Fiber x)
    (t : ∀ x, C.negativeCore.Fiber x) (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    pairingCurrent C g q L s t x = ∑ a : Fin 4,
      L (inner ℂ (chiralSymbolPlus (EuclideanSpace.single a 1)
        (C.positiveCore.localTriv i ⟨x, s x⟩).2)
          (C.negativeCore.localTriv i ⟨x, t x⟩).2) •
      ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1) := by
  have h := congrArg ((q i x).toContinuousLinearEquiv g).symm
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
      ((q i x).toContinuousLinearEquiv g (pairingCurrent C g q L s t x)))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, pairingCurrent_coframe C g q hq L s t i hx] using h.symm

omit [IsManifold I ∞ M] in
private theorem contMDiffAt_pairingCoordinate
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) (a : Fin 4) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y =>
      inner ℂ (chiralSymbolPlus (EuclideanSpace.single a 1)
        (C.positiveCore.localTriv i ⟨y, s y⟩).2)
          (C.negativeCore.localTriv i ⟨y, t y⟩).2) x := by
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hs := ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mp
    s.contMDiff.contMDiffAt
  have ht := ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hx).mp
    t.contMDiff.contMDiffAt
  have hc := (((chiralSymbolPlus (EuclideanSpace.single a 1)).toContinuousLinearMap.restrictScalars ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hs
  exact (contDiff_inner (𝕜 := ℂ) (n := ∞)).contMDiff.contMDiffAt.comp x
    (hc.prodMk_space ht)

variable (hq : MatchesMetricCoframes (C := C) g q)
  (hframe : ∀ i, ∀ a : Fin 4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)⟩ :
      TangentBundle I M)) (C.baseSet i))

include hq hframe in
theorem contMDiff_pairingCurrent (L : ℂ →L[ℝ] ℝ)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    ContMDiff I I.tangent ∞
      (fun y => (⟨y, pairingCurrent C g q L s t y⟩ : TangentBundle I M)) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hnhds := (C.isOpen_baseSet i).mem_nhds hx
  have hsum : ContMDiffAt I I.tangent ∞ (fun y =>
      (⟨y, ∑ a : Fin 4,
        L (inner ℂ (chiralSymbolPlus (EuclideanSpace.single a 1)
          (C.positiveCore.localTriv i ⟨y, s y⟩).2)
            (C.negativeCore.localTriv i ⟨y, t y⟩).2) •
        ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)⟩ :
          TangentBundle I M)) x := by
    apply ContMDiffAt.sum_section
    intro a _
    exact (L.contMDiff.contMDiffAt.comp x (contMDiffAt_pairingCoordinate C s t i hx a)).smul_section ((hframe i a).contMDiffAt hnhds)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hnhds] with y hy
  congr 1
  exact pairingCurrent_localFormula C g q hq L s t i hy

include hq hframe in
set_option backward.isDefEq.respectTransparency false in
theorem contMDiff_pairingCovector
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, pairingCovector C g q y (s y) (t y)⟩ :
        TotalSpace (E4 →L[ℝ] ℂ)
          (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hnhds := (C.isOpen_baseSet i).mem_nhds hx
  apply BundleConnectionSmooth4.Helpers.contMDiffAt_cotangent_of_metricFrame g (q i)
  · intro a
    exact (hframe i a).contMDiffAt hnhds
  · intro a
    apply (contMDiffAt_pairingCoordinate C s t i hx a).congr_of_eventuallyEq
    filter_upwards [hnhds] with y hy
    rw [pairingCovector_localTriv C g q hq i hy, ContinuousLinearEquiv.apply_symm_apply]

/-- The actual metric-dual current as a smooth tangent section. Choosing
`Complex.reCLM` and `Complex.imCLM` gives its two real currents. -/
def pairingCurrentSection (L : ℂ →L[ℝ] ℝ)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    ContMDiffSection I E4 ∞ (TangentSpace I : M → Type _) :=
  ⟨pairingCurrent C g q L s t, contMDiff_pairingCurrent C g q hq hframe L s t⟩

theorem pairingCurrentSection_inner (L : ℂ →L[ℝ] ℝ)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (x : M) (Y : TangentSpace I x) :
    g.inner x (pairingCurrentSection C g q hq hframe L s t x) Y =
      L (pairingCovector C g q x (s x) (t x) Y) :=
  pairingCurrent_inner C g q L s t x Y

/-- Smoothness in the actual cotangent Hom bundle, on the original base. -/
def pairingCovectorSection
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    ContMDiffSection I (E4 →L[ℝ] ℂ) ∞
      (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y) :=
  ⟨fun y => pairingCovector C g q y (s y) (t y),
    contMDiff_pairingCovector C g q hq hframe s t⟩

end Bundle
end IndexTheory.Index.Spin4.CliffordCurrent4
