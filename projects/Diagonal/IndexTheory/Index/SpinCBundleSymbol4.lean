import IndexTheory.Index.SpinCBundleVariation4

/-!
# Principal symbol and ellipticity of the actual chiral bundle Dirac maps

The real differential commutator is Clifford multiplication by the metric
dual of the covector. This is derived from the original operator's scalar
Leibniz rule. The symbol acts on the same cocycle bundle fibers and is
invertible for every nonzero real covector. The Fourier convention is
separately declared to be `i` times this commutator symbol.

These are smooth-operator and fiber-algebra statements, not a weak elliptic
regularity theorem or a general differential-operator/index-theorem record.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A nonzero actual covector has nonzero dual for the supplied metric. -/
theorem metricCovectorSharp_ne_zero
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M)
    {b : TangentSpace I x →L[ℝ] ℝ} (hb : b ≠ 0) :
    metricCovectorSharp g x b ≠ 0 := by
  intro hz
  apply hb
  ext X
  have h := metricCovectorSharp_inner g x b X
  rw [hz] at h
  simpa using h.symm

end Metric

section Bundle
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- Covector symbol on the actual positive and negative bundle fibers,
with the real differential commutator convention. -/
def bundleSymbolPlus (x : M) (b : TangentSpace I x →L[ℝ] ℝ) :
    C.positiveCore.Fiber x →L[ℂ] C.negativeCore.Fiber x :=
  (chiralSymbolPlus ((q (C.indexAt x) x).toContinuousLinearEquiv g
    (metricCovectorSharp g x b))).toContinuousLinearMap

/-- Opposite chiral symbol, with the same covector and convention. -/
def bundleSymbolMinus (x : M) (b : TangentSpace I x →L[ℝ] ℝ) :
    C.negativeCore.Fiber x →L[ℂ] C.positiveCore.Fiber x :=
  (chiralSymbolMinus ((q (C.indexAt x) x).toContinuousLinearEquiv g
    (metricCovectorSharp g x b))).toContinuousLinearMap

/-- The covector symbol is the already constructed bundle Clifford map. -/
theorem bundleSymbolPlus_eq_clifford (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : C.positiveCore.Fiber x) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleSymbolPlus (C := C) g q x b ψ =
      C.bundleCliffordPlus q x (metricCovectorSharp g x b) ψ := rfl

/-- The opposite symbol uses the same actual metric dual. -/
theorem bundleSymbolMinus_eq_clifford (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : C.negativeCore.Fiber x) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleSymbolMinus (C := C) g q x b ψ =
      C.bundleCliffordMinus q x (metricCovectorSharp g x b) ψ := rfl

/-- Genuine cocycle covariance identifies the covector symbol in every
compatible original bundle chart. -/
theorem bundleSymbolPlus_localTriv (hq : MatchesMetricCoframes (C := C) g q)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (b : TangentSpace I x →L[ℝ] ℝ) (ψ : C.positiveCore.Fiber x) :
    (C.negativeCore.localTriv i ⟨x, bundleSymbolPlus (C := C) g q x b ψ⟩).2 =
      chiralSymbolPlus ((q i x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
        (C.positiveCore.localTriv i ⟨x, ψ⟩).2 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact C.bundleCliffordPlus_localTriv q hq i x hx (metricCovectorSharp g x b) ψ

/-- Negative-chirality covariance on the same original charts. -/
theorem bundleSymbolMinus_localTriv (hq : MatchesMetricCoframes (C := C) g q)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (b : TangentSpace I x →L[ℝ] ℝ) (ψ : C.negativeCore.Fiber x) :
    (C.positiveCore.localTriv i ⟨x, bundleSymbolMinus (C := C) g q x b ψ⟩).2 =
      chiralSymbolMinus ((q i x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
        (C.negativeCore.localTriv i ⟨x, ψ⟩).2 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact C.bundleCliffordMinus_localTriv q hq i x hx (metricCovectorSharp g x b) ψ

/-- Positive ellipticity as an actual continuous complex-linear equivalence
of the original fibers, not an abstract invertibility predicate. -/
def bundleSymbolPlusEquiv (x : M) (b : TangentSpace I x →L[ℝ] ℝ) (hb : b ≠ 0) :
    C.positiveCore.Fiber x ≃L[ℂ] C.negativeCore.Fiber x :=
  (chiralSymbolEquiv ((q (C.indexAt x) x).toContinuousLinearEquiv g
    (metricCovectorSharp g x b))
      ((q (C.indexAt x) x).toContinuousLinearEquiv g |>.map_ne_zero_iff.mpr
        (metricCovectorSharp_ne_zero g x hb))).toContinuousLinearEquiv

/-- The ellipticity equivalence has the actual symbol as its forward map. -/
theorem bundleSymbolPlusEquiv_apply (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (hb : b ≠ 0) (ψ : C.positiveCore.Fiber x) :
    bundleSymbolPlusEquiv (C := C) g q x b hb ψ = bundleSymbolPlus (C := C) g q x b ψ := rfl

/-- The inverse is precisely the opposite Clifford symbol divided by
minus the squared metric covector length. -/
theorem bundleSymbolPlusEquiv_symm_apply (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (hb : b ≠ 0) (ψ : C.negativeCore.Fiber x) :
    (bundleSymbolPlusEquiv (C := C) g q x b hb).symm ψ =
      (-(‖(q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x b)‖ ^ 2)⁻¹ : ℝ) •
        bundleSymbolMinus (C := C) g q x b ψ := rfl

private theorem chiralSymbolMinus_bijective (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
    Function.Bijective (chiralSymbolMinus v) := by
  have hc : (-(‖v‖ ^ 2)⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)))
  have he := (chiralSymbolEquiv v hv).symm.bijective
  constructor
  · intro a b hab
    apply he.injective
    change (-(‖v‖ ^ 2)⁻¹ : ℝ) • chiralSymbolMinus v a =
      (-(‖v‖ ^ 2)⁻¹ : ℝ) • chiralSymbolMinus v b
    rw [hab]
  · intro ψ
    obtain ⟨φ, hφ⟩ := he.surjective ((-(‖v‖ ^ 2)⁻¹ : ℝ) • ψ)
    exact ⟨φ, (smul_right_injective _ hc) hφ⟩

/-- Opposite ellipticity on the original fibers. -/
def bundleSymbolMinusEquiv (x : M) (b : TangentSpace I x →L[ℝ] ℝ) (hb : b ≠ 0) :
    C.negativeCore.Fiber x ≃L[ℂ] C.positiveCore.Fiber x :=
  (LinearEquiv.ofBijective (chiralSymbolMinus
    ((q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x b)))
      (chiralSymbolMinus_bijective _
        ((q (C.indexAt x) x).toContinuousLinearEquiv g |>.map_ne_zero_iff.mpr
          (metricCovectorSharp_ne_zero g x hb)))).toContinuousLinearEquiv

/-- The opposite equivalence also has exactly the original symbol as its map. -/
theorem bundleSymbolMinusEquiv_apply (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (hb : b ≠ 0) (ψ : C.negativeCore.Fiber x) :
    bundleSymbolMinusEquiv (C := C) g q x b hb ψ = bundleSymbolMinus (C := C) g q x b ψ := rfl

/-- The squared covector length is the intrinsic pairing with its metric
sharp, in any actual orthonormal coframe. -/
theorem metricCovectorSharp_norm_sq (x : M) (p : MetricTangentCoframe g x)
    (b : TangentSpace I x →L[ℝ] ℝ) :
    ‖p.toContinuousLinearEquiv g (metricCovectorSharp g x b)‖ ^ 2 =
      b (metricCovectorSharp g x b) := by
  rw [← real_inner_self_eq_norm_sq]
  rw [← p.inner_symm_continuousLinearEquiv g,
    ContinuousLinearEquiv.symm_apply_apply, metricCovectorSharp_inner]

/-- Composition in the real commutator convention has the negative
Riemannian square, on the actual positive fiber. -/
theorem bundleSymbolMinus_apply_plus (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : C.positiveCore.Fiber x) :
    bundleSymbolMinus (C := C) g q x b (bundleSymbolPlus (C := C) g q x b ψ) =
      (-b (metricCovectorSharp g x b)) • ψ := by
  apply Subtype.ext
  change fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
    (fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
      (show SpinorFiber from (show positiveSpinors from ψ))) = _
  rw [fiberSymbol_sq, metricCovectorSharp_norm_sq]
  rfl

/-- The same negative square holds on the actual negative fiber. -/
theorem bundleSymbolPlus_apply_minus (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : C.negativeCore.Fiber x) :
    bundleSymbolPlus (C := C) g q x b (bundleSymbolMinus (C := C) g q x b ψ) =
      (-b (metricCovectorSharp g x b)) • ψ := by
  apply Subtype.ext
  change fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
    (fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
      (show SpinorFiber from (show negativeSpinors from ψ))) = _
  rw [fiberSymbol_sq, metricCovectorSharp_norm_sq]
  rfl

/-- Exact metric norm scaling for the actual positive symbol. -/
theorem norm_bundleSymbolPlus_sq (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : C.positiveCore.Fiber x) :
    ‖bundleSymbolPlus (C := C) g q x b ψ‖ ^ 2 =
      b (metricCovectorSharp g x b) * ‖ψ‖ ^ 2 := by
  change ‖fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
    (show SpinorFiber from (show positiveSpinors from ψ))‖ ^ 2 = _
  rw [norm_fiberSymbol_sq, metricCovectorSharp_norm_sq]
  rfl

/-- Exact metric norm scaling for the opposite symbol. -/
theorem norm_bundleSymbolMinus_sq (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : C.negativeCore.Fiber x) :
    ‖bundleSymbolMinus (C := C) g q x b ψ‖ ^ 2 =
      b (metricCovectorSharp g x b) * ‖ψ‖ ^ 2 := by
  change ‖fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x b))
    (show SpinorFiber from (show negativeSpinors from ψ))‖ ^ 2 = _
  rw [norm_fiberSymbol_sq, metricCovectorSharp_norm_sq]
  rfl

/-- Declared Fourier-symbol convention: `i` times the real commutator
symbol. This definition does not change the actual Dirac operator. -/
def bundleFourierSymbolPlus (x : M) (b : TangentSpace I x →L[ℝ] ℝ) :
    C.positiveCore.Fiber x →L[ℂ] C.negativeCore.Fiber x :=
  Complex.I • bundleSymbolPlus (C := C) g q x b

/-- Opposite Fourier symbol with the identical convention. -/
def bundleFourierSymbolMinus (x : M) (b : TangentSpace I x →L[ℝ] ℝ) :
    C.negativeCore.Fiber x →L[ℂ] C.positiveCore.Fiber x :=
  Complex.I • bundleSymbolMinus (C := C) g q x b

/-- In the Fourier convention the composition has positive metric square. -/
theorem bundleFourierSymbolMinus_apply_plus (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : C.positiveCore.Fiber x) :
    bundleFourierSymbolMinus (C := C) g q x b (bundleFourierSymbolPlus (C := C) g q x b ψ) =
      b (metricCovectorSharp g x b) • ψ := by
  simp only [bundleFourierSymbolMinus, bundleFourierSymbolPlus,
    smul_apply, map_smul, ← smul_assoc, smul_eq_mul, Complex.I_mul_I,
    bundleSymbolMinus_apply_plus, neg_smul, one_smul, neg_neg]

/-- The opposite Fourier composition has the same positive metric square. -/
theorem bundleFourierSymbolPlus_apply_minus (x : M) (b : TangentSpace I x →L[ℝ] ℝ)
    (ψ : C.negativeCore.Fiber x) :
    bundleFourierSymbolPlus (C := C) g q x b (bundleFourierSymbolMinus (C := C) g q x b ψ) =
      b (metricCovectorSharp g x b) • ψ := by
  simp only [bundleFourierSymbolMinus, bundleFourierSymbolPlus,
    smul_apply, map_smul, ← smul_assoc, smul_eq_mul, Complex.I_mul_I,
    bundleSymbolPlus_apply_minus, neg_smul, one_smul, neg_neg]

end Bundle

private theorem symbolPlus_sum (v : EuclideanSpace ℝ (Fin 4)) (ψ : positiveSpinors) :
    (∑ j : Fin 4, v j • chiralSymbolPlus (EuclideanSpace.single j 1) ψ) =
      chiralSymbolPlus v ψ := by
  have h := congrArg (positiveSpinorEvaluation ψ)
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
  simpa [positiveSpinorEvaluation, chiralSymbolPlus, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using h

private theorem symbolMinus_sum (v : EuclideanSpace ℝ (Fin 4)) (ψ : negativeSpinors) :
    (∑ j : Fin 4, v j • chiralSymbolMinus (EuclideanSpace.single j 1) ψ) =
      chiralSymbolMinus v ψ := by
  have h := congrArg (negativeSpinorEvaluation ψ)
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
  simpa [negativeSpinorEvaluation, chiralSymbolMinus, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using h

section Commutator
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

omit [IsManifold I ∞ M] in
private theorem mvfderiv_ofReal_apply {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => (f y : ℂ)) x X = (mvfderiv I f x X : ℂ) := by
  have h := (mdifferentiableAt_const (c := Complex.ofRealCLM)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive Dirac commutator with a real scalar has the
covector symbol just constructed, with no extra `i` or determinant `1/2`. -/
theorem bundleDiracPlus_real_commutator
    {s : ∀ x, C.positiveCore.Fiber x} {f : M → ℝ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    bundleDiracPlus A g q ((fun y => (f y : ℂ)) • s) x -
        (f x : ℂ) • bundleDiracPlus A g q s x =
      bundleSymbolPlus (C := C) g q x (mvfderiv I f x) (s x) := by
  have hfc : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x :=
    (mdifferentiableAt_const (c := Complex.ofRealCLM)).clm_apply hf
  rw [bundleDiracPlus_complex_leibniz A g q hs hfc, add_sub_cancel_left]
  let v := (q (C.indexAt x) x).toContinuousLinearEquiv g
    (metricCovectorSharp g x (mvfderiv I f x))
  change (∑ j, chiralSymbolPlus (EuclideanSpace.single j 1)
      (mvfderiv I (fun y => (f y : ℂ)) x
        (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) • s x)) =
    chiralSymbolPlus v (s x)
  rw [← symbolPlus_sum v]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, mvfderiv_ofReal_apply hf,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [show v j = _ from metricCovectorSharp_coframe g x _ (mvfderiv I f x) j]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The opposite actual Dirac operator has the same real commutator
convention on its original section carrier. -/
theorem bundleDiracMinus_real_commutator
    {s : ∀ x, C.negativeCore.Fiber x} {f : M → ℝ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    bundleDiracMinus A g q ((fun y => (f y : ℂ)) • s) x -
        (f x : ℂ) • bundleDiracMinus A g q s x =
      bundleSymbolMinus (C := C) g q x (mvfderiv I f x) (s x) := by
  have hfc : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x :=
    (mdifferentiableAt_const (c := Complex.ofRealCLM)).clm_apply hf
  rw [bundleDiracMinus_complex_leibniz A g q hs hfc, add_sub_cancel_left]
  let v := (q (C.indexAt x) x).toContinuousLinearEquiv g
    (metricCovectorSharp g x (mvfderiv I f x))
  change (∑ j, chiralSymbolMinus (EuclideanSpace.single j 1)
      (mvfderiv I (fun y => (f y : ℂ)) x
        (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) • s x)) =
    chiralSymbolMinus v (s x)
  rw [← symbolMinus_sum v]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, mvfderiv_ofReal_apply hf,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [show v j = _ from metricCovectorSharp_coframe g x _ (mvfderiv I f x) j]
  rfl

/-- The commutator identity for the actual smooth positive Dirac map,
including the genuinely smooth product section on its original carrier. -/
theorem smoothBundleDiracPlus_real_commutator [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    smoothBundleDiracPlus A g q hq R
        (⟨fun y => f y • s y, hf.smul_section s.contMDiff⟩ :
          ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) x -
        f x • smoothBundleDiracPlus A g q hq R s x =
      bundleSymbolPlus (C := C) g q x (mvfderiv I f x) (s x) := by
  have h := bundleDiracPlus_real_commutator A g q s.mdifferentiableAt
    (hf.mdifferentiable (by simp) x)
  have he : (fun y => (f y : ℂ)) • (s : ∀ y, C.positiveCore.Fiber y) =
      fun y => f y • s y := by
    funext y
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (f y) (s y)).symm
  rw [he] at h
  change bundleDiracPlus A g q (fun y => f y • s y) x -
    f x • bundleDiracPlus A g q s x = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact h

/-- The same actual smooth-section commutator for the opposite chirality. -/
theorem smoothBundleDiracMinus_real_commutator [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    smoothBundleDiracMinus A g q hq R
        (⟨fun y => f y • s y, hf.smul_section s.contMDiff⟩ :
          ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) x -
        f x • smoothBundleDiracMinus A g q hq R s x =
      bundleSymbolMinus (C := C) g q x (mvfderiv I f x) (s x) := by
  have h := bundleDiracMinus_real_commutator A g q s.mdifferentiableAt
    (hf.mdifferentiable (by simp) x)
  have he : (fun y => (f y : ℂ)) • (s : ∀ y, C.negativeCore.Fiber y) =
      fun y => f y • s y := by
    funext y
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (f y) (s y)).symm
  rw [he] at h
  change bundleDiracMinus A g q (fun y => f y • s y) x -
    f x • bundleDiracMinus A g q s x = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact h

end Commutator
end
end IndexTheory.Index.Spin4
