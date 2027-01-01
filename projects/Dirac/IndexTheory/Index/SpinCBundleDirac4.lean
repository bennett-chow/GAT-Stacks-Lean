import IndexTheory.Index.SpinCBundleConnection4
import IndexTheory.Index.LocalMetricFrame
import IndexTheory.Index.ComplexSmoothSections

/-!
# Actual chiral Dirac contraction on the spin-c cocycle bundles

The connections and Clifford maps below have the same actual dependent
bundle fibers. Orthonormal contraction is proved independent of the chosen
coframe. The tangent connection is supplied geometric data; identifying it
with Levi–Civita remains a separate obligation for the Dirac square formula.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Orthonormal contraction for the actual positive chiral symbol. -/
theorem chiralContractionPlus_orthonormal
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] positiveSpinors) :
    (∑ a, chiralSymbolPlus (b a) (L (b a))) =
      ∑ a, chiralSymbolPlus (EuclideanSpace.single a 1) (L (EuclideanSpace.single a 1)) := by
  apply Subtype.ext
  have h := clifford_contraction_orthonormal b ((positiveSpinors.subtypeL.restrictScalars ℝ).comp L)
  change (∑ a, (symbol (b a)).toEuclideanLin (L (b a) : SpinorFiber)) =
    ∑ a, (clifford a).toEuclideanLin (L (EuclideanSpace.single a 1) : SpinorFiber) at h
  simp only [Submodule.coe_sum]
  change (∑ a, fiberSymbol (b a) (L (b a) : SpinorFiber)) =
    ∑ a, fiberSymbol (EuclideanSpace.single a 1) (L (EuclideanSpace.single a 1) : SpinorFiber)
  simpa only [fiberSymbol_eq, ← representation_symbol, representation_basis] using h

/-- The corresponding contraction identity on negative spinors. -/
theorem chiralContractionMinus_orthonormal
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] negativeSpinors) :
    (∑ a, chiralSymbolMinus (b a) (L (b a))) =
      ∑ a, chiralSymbolMinus (EuclideanSpace.single a 1) (L (EuclideanSpace.single a 1)) := by
  apply Subtype.ext
  have h := clifford_contraction_orthonormal b ((negativeSpinors.subtypeL.restrictScalars ℝ).comp L)
  change (∑ a, (symbol (b a)).toEuclideanLin (L (b a) : SpinorFiber)) =
    ∑ a, (clifford a).toEuclideanLin (L (EuclideanSpace.single a 1) : SpinorFiber) at h
  simp only [Submodule.coe_sum]
  change (∑ a, fiberSymbol (b a) (L (b a) : SpinorFiber)) =
    ∑ a, fiberSymbol (EuclideanSpace.single a 1) (L (EuclideanSpace.single a 1) : SpinorFiber)
  simpa only [fiberSymbol_eq, ← representation_symbol, representation_basis] using h

/-- Replacing one orthonormal coframe by another leaves the positive
Clifford contraction unchanged. -/
theorem chiralContractionPlus_coframe
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (q p : T ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (L : T →L[ℝ] positiveSpinors) :
    (∑ a, chiralSymbolPlus (q (p.symm (EuclideanSpace.single a 1)))
      (L (p.symm (EuclideanSpace.single a 1)))) =
    ∑ a, chiralSymbolPlus (EuclideanSpace.single a 1) (L (q.symm (EuclideanSpace.single a 1))) := by
  simpa only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,
    LinearIsometryEquiv.trans_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply] using
    chiralContractionPlus_orthonormal
      ((EuclideanSpace.basisFun (Fin 4) ℝ).map (p.symm.trans q))
      (L.comp q.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The negative contraction is equally independent of its orthonormal coframe. -/
theorem chiralContractionMinus_coframe
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (q p : T ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (L : T →L[ℝ] negativeSpinors) :
    (∑ a, chiralSymbolMinus (q (p.symm (EuclideanSpace.single a 1)))
      (L (p.symm (EuclideanSpace.single a 1)))) =
    ∑ a, chiralSymbolMinus (EuclideanSpace.single a 1) (L (q.symm (EuclideanSpace.single a 1))) := by
  simpa only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,
    LinearIsometryEquiv.trans_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply] using
    chiralContractionMinus_orthonormal
      ((EuclideanSpace.basisFun (Fin 4) ℝ).map (p.symm.trans q))
      (L.comp q.symm.toContinuousLinearEquiv.toContinuousLinearMap)

section Manifold
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- Exact compatibility of the genuine spin-c cocycle with actual coframes
orthonormal for the supplied Riemannian metric. -/
def MatchesMetricCoframes : Prop :=
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  C.MatchesCoframes q

/-- Global positive chiral Dirac contraction on the actual section carrier.
The coframe is selected only to write the finite contraction. -/
def bundleDiracPlus (s : ∀ x, C.positiveCore.Fiber x) (x : M) : C.negativeCore.Fiber x :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  ∑ a : Fin 4, C.bundleCliffordPlus q x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1))
    (A.positiveCovariantDerivative s x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))

/-- The opposite chiral Dirac contraction uses the same metric, coframes,
cocycle, and connection data. -/
def bundleDiracMinus (s : ∀ x, C.negativeCore.Fiber x) (x : M) : C.positiveCore.Fiber x :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  ∑ a : Fin 4, C.bundleCliffordMinus q x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1))
    (A.negativeCovariantDerivative s x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))

/-- The global positive Dirac contraction can be computed in any actual
orthonormal coframe at the point. -/
theorem bundleDiracPlus_coframe (s : ∀ x, C.positiveCore.Fiber x) (x : M)
    (p : MetricTangentCoframe g x) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleDiracPlus A g q s x =
      ∑ a : Fin 4, C.bundleCliffordPlus q x (p.symm (EuclideanSpace.single a 1))
        (A.positiveCovariantDerivative s x (p.symm (EuclideanSpace.single a 1))) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  change (∑ a : Fin 4, chiralSymbolPlus
    (q (C.indexAt x) x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))
      (A.positiveCovariantDerivative s x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))) =
    ∑ a : Fin 4, chiralSymbolPlus (q (C.indexAt x) x (p.symm (EuclideanSpace.single a 1)))
      (A.positiveCovariantDerivative s x (p.symm (EuclideanSpace.single a 1)))
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact (chiralContractionPlus_coframe (q (C.indexAt x) x) p
    (show TangentSpace I x →L[ℝ] positiveSpinors from A.positiveCovariantDerivative s x)).symm

/-- Every actual positive bundle chart gives the expected moving-frame
Dirac expression; connection and Clifford covariance are proved inputs. -/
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

/-- The global negative Dirac contraction can be computed in any actual
orthonormal coframe at the point. -/
theorem bundleDiracMinus_coframe (s : ∀ x, C.negativeCore.Fiber x) (x : M)
    (p : MetricTangentCoframe g x) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleDiracMinus A g q s x =
      ∑ a : Fin 4, C.bundleCliffordMinus q x (p.symm (EuclideanSpace.single a 1))
        (A.negativeCovariantDerivative s x (p.symm (EuclideanSpace.single a 1))) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  change (∑ a : Fin 4, chiralSymbolMinus
    (q (C.indexAt x) x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))
      (A.negativeCovariantDerivative s x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))) =
    ∑ a : Fin 4, chiralSymbolMinus (q (C.indexAt x) x (p.symm (EuclideanSpace.single a 1)))
      (A.negativeCovariantDerivative s x (p.symm (EuclideanSpace.single a 1)))
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact (chiralContractionMinus_coframe (q (C.indexAt x) x) p
    (show TangentSpace I x →L[ℝ] negativeSpinors from A.negativeCovariantDerivative s x)).symm

/-- Every actual negative bundle chart gives the expected moving-frame
Dirac expression; connection and Clifford covariance are proved inputs. -/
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

/-- The selected actual coframe gives the standard finite chiral contraction. -/
theorem bundleDiracPlus_selectedFormula (s : ∀ x, C.positiveCore.Fiber x) (x : M) :
    bundleDiracPlus A g q s x = ∑ a : Fin 4,
      chiralSymbolPlus (EuclideanSpace.single a 1)
        (A.positiveCovariantDerivative s x
          (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) := by
  simp only [bundleDiracPlus, SpinCCocycle4.bundleCliffordPlus,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Additivity on actual sections differentiable at the evaluation point. -/
theorem bundleDiracPlus_add
    {s t : ∀ x, C.positiveCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, t y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x) :
    bundleDiracPlus A g q (s + t) x =
      bundleDiracPlus A g q s x + bundleDiracPlus A g q t x := by
  rw [bundleDiracPlus_selectedFormula, bundleDiracPlus_selectedFormula,
    bundleDiracPlus_selectedFormula,
    A.positiveCovariantDerivative.isCovariantDerivativeOnUniv.add hs ht]
  let e : Fin 4 → TangentSpace I x := fun a =>
    ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  let Ls : TangentSpace I x →L[ℝ] positiveSpinors := A.positiveCovariantDerivative s x
  let Lt : TangentSpace I x →L[ℝ] positiveSpinors := A.positiveCovariantDerivative t x
  change (∑ a, chiralSymbolPlus (EuclideanSpace.single a 1) (Ls (e a) + Lt (e a))) =
    (∑ a, chiralSymbolPlus (EuclideanSpace.single a 1) (Ls (e a))) +
      ∑ a, chiralSymbolPlus (EuclideanSpace.single a 1) (Lt (e a))
  simp only [map_add, Finset.sum_add_distrib]

/-- The actual first-order complex scalar product rule; its correction is
precisely contraction of the differentiated scalar with the Clifford symbol. -/
theorem bundleDiracPlus_complex_leibniz
    {s : ∀ x, C.positiveCore.Fiber x} {f : M → ℂ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) :
    bundleDiracPlus A g q (f • s) x = f x • bundleDiracPlus A g q s x +
      ∑ a : Fin 4, (show C.negativeCore.Fiber x from
        chiralSymbolPlus (EuclideanSpace.single a 1)
          (mvfderiv I f x
            (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) •
              (show positiveSpinors from s x))) := by
  rw [bundleDiracPlus_selectedFormula, bundleDiracPlus_selectedFormula]
  simp only [A.positiveCovariantDerivative_complex_leibniz hs hf]
  let e : Fin 4 → TangentSpace I x := fun a =>
    ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  let Ls : TangentSpace I x →L[ℝ] positiveSpinors := A.positiveCovariantDerivative s x
  let v : positiveSpinors := s x
  change (∑ a, chiralSymbolPlus (EuclideanSpace.single a 1)
      (f x • Ls (e a) + mvfderiv I f x (e a) • v)) =
    f x • (∑ a, chiralSymbolPlus (EuclideanSpace.single a 1) (Ls (e a))) +
      ∑ a, chiralSymbolPlus (EuclideanSpace.single a 1) (mvfderiv I f x (e a) • v)
  simp only [map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- Complex-linear global positive Dirac map on the exact existing real-base
smooth-section carrier. Its target is actual dependent sections; output
smoothness requires a separate coefficient-regularity theorem. -/
def bundleDiracPlusLinear :
    ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber →ₗ[ℂ] (∀ x, C.negativeCore.Fiber x) where
  toFun s := bundleDiracPlus A g q s
  map_add' s t := by
    funext x
    exact bundleDiracPlus_add A g q s.mdifferentiableAt t.mdifferentiableAt
  map_smul' z s := by
    funext x
    have hfun : (⇑(z • s) : ∀ y, C.positiveCore.Fiber y) = (fun _ : M => z) • ⇑s := by
      funext y
      exact ComplexSmoothSections.complex_smul_apply z s y
    change bundleDiracPlus A g q (⇑(z • s)) x =
      z • bundleDiracPlus A g q (⇑s) x
    rw [hfun]
    have h := bundleDiracPlus_complex_leibniz A g q (x := x) s.mdifferentiableAt
      (mdifferentiableAt_const (c := z))
    simp only [mvfderiv_const, zero_apply] at h
    let v : positiveSpinors := s x
    change (show negativeSpinors from bundleDiracPlus A g q ((fun _ : M => z) • ⇑s) x) =
      z • (show negativeSpinors from bundleDiracPlus A g q s x) +
        ∑ a : Fin 4, chiralSymbolPlus (EuclideanSpace.single a 1) ((0 : ℂ) • v) at h
    simp only [zero_smul, map_zero, Finset.sum_const_zero, add_zero] at h
    exact h

/-- Evaluation of the bundled linear operator is the actual contraction. -/
theorem bundleDiracPlusLinear_apply
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    bundleDiracPlusLinear A g q s x = bundleDiracPlus A g q s x := rfl

/-- The selected actual coframe gives the standard finite chiral contraction. -/
theorem bundleDiracMinus_selectedFormula (s : ∀ x, C.negativeCore.Fiber x) (x : M) :
    bundleDiracMinus A g q s x = ∑ a : Fin 4,
      chiralSymbolMinus (EuclideanSpace.single a 1)
        (A.negativeCovariantDerivative s x
          (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) := by
  simp only [bundleDiracMinus, SpinCCocycle4.bundleCliffordMinus,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Additivity on actual sections differentiable at the evaluation point. -/
theorem bundleDiracMinus_add
    {s t : ∀ x, C.negativeCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, t y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x) :
    bundleDiracMinus A g q (s + t) x =
      bundleDiracMinus A g q s x + bundleDiracMinus A g q t x := by
  rw [bundleDiracMinus_selectedFormula, bundleDiracMinus_selectedFormula,
    bundleDiracMinus_selectedFormula,
    A.negativeCovariantDerivative.isCovariantDerivativeOnUniv.add hs ht]
  let e : Fin 4 → TangentSpace I x := fun a =>
    ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  let Ls : TangentSpace I x →L[ℝ] negativeSpinors := A.negativeCovariantDerivative s x
  let Lt : TangentSpace I x →L[ℝ] negativeSpinors := A.negativeCovariantDerivative t x
  change (∑ a, chiralSymbolMinus (EuclideanSpace.single a 1) (Ls (e a) + Lt (e a))) =
    (∑ a, chiralSymbolMinus (EuclideanSpace.single a 1) (Ls (e a))) +
      ∑ a, chiralSymbolMinus (EuclideanSpace.single a 1) (Lt (e a))
  simp only [map_add, Finset.sum_add_distrib]

/-- The actual first-order complex scalar product rule; its correction is
precisely contraction of the differentiated scalar with the Clifford symbol. -/
theorem bundleDiracMinus_complex_leibniz
    {s : ∀ x, C.negativeCore.Fiber x} {f : M → ℂ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) :
    bundleDiracMinus A g q (f • s) x = f x • bundleDiracMinus A g q s x +
      ∑ a : Fin 4, (show C.positiveCore.Fiber x from
        chiralSymbolMinus (EuclideanSpace.single a 1)
          (mvfderiv I f x
            (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) •
              (show negativeSpinors from s x))) := by
  rw [bundleDiracMinus_selectedFormula, bundleDiracMinus_selectedFormula]
  simp only [A.negativeCovariantDerivative_complex_leibniz hs hf]
  let e : Fin 4 → TangentSpace I x := fun a =>
    ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  let Ls : TangentSpace I x →L[ℝ] negativeSpinors := A.negativeCovariantDerivative s x
  let v : negativeSpinors := s x
  change (∑ a, chiralSymbolMinus (EuclideanSpace.single a 1)
      (f x • Ls (e a) + mvfderiv I f x (e a) • v)) =
    f x • (∑ a, chiralSymbolMinus (EuclideanSpace.single a 1) (Ls (e a))) +
      ∑ a, chiralSymbolMinus (EuclideanSpace.single a 1) (mvfderiv I f x (e a) • v)
  simp only [map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- Complex-linear global negative Dirac map on the exact existing real-base
smooth-section carrier. Its target is actual dependent sections; output
smoothness requires a separate coefficient-regularity theorem. -/
def bundleDiracMinusLinear :
    ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber →ₗ[ℂ] (∀ x, C.positiveCore.Fiber x) where
  toFun s := bundleDiracMinus A g q s
  map_add' s t := by
    funext x
    exact bundleDiracMinus_add A g q s.mdifferentiableAt t.mdifferentiableAt
  map_smul' z s := by
    funext x
    have hfun : (⇑(z • s) : ∀ y, C.negativeCore.Fiber y) = (fun _ : M => z) • ⇑s := by
      funext y
      exact ComplexSmoothSections.complex_smul_apply z s y
    change bundleDiracMinus A g q (⇑(z • s)) x =
      z • bundleDiracMinus A g q (⇑s) x
    rw [hfun]
    have h := bundleDiracMinus_complex_leibniz A g q (x := x) s.mdifferentiableAt
      (mdifferentiableAt_const (c := z))
    simp only [mvfderiv_const, zero_apply] at h
    let v : negativeSpinors := s x
    change (show positiveSpinors from bundleDiracMinus A g q ((fun _ : M => z) • ⇑s) x) =
      z • (show positiveSpinors from bundleDiracMinus A g q s x) +
        ∑ a : Fin 4, chiralSymbolMinus (EuclideanSpace.single a 1) ((0 : ℂ) • v) at h
    simp only [zero_smul, map_zero, Finset.sum_const_zero, add_zero] at h
    exact h

/-- Evaluation of the bundled linear operator is the actual contraction. -/
theorem bundleDiracMinusLinear_apply
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    bundleDiracMinusLinear A g q s x = bundleDiracMinus A g q s x := rfl

end Manifold
end
end IndexTheory.Index.Spin4
