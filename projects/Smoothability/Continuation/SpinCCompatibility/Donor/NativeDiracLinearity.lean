import Continuation.SpinCCompatibility.Donor.MvfderivCLM
import Continuation.SpinCCompatibility.Donor.NativeDirac4
import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections

/-! Selected donor NativeDiracLinearity declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix
open scoped IndexTheory.Index.ComplexSmoothSections
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*}

private theorem mvfderiv_clm_comp_apply
    {W Q : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : W →L[ℝ] Q) {f : M → W} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x X = L (mvfderiv I f x X) := by
  have h := (mdifferentiableAt_const (c := L)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h

namespace SpinCConnectionForms4
variable {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

private theorem mvfderiv_complex_smul_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : M → ℂ} {s : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hs : MDifferentiableAt I 𝓘(ℝ, F) s x) (X : TangentSpace I x) :
    mvfderiv I (fun y => f y • s y) x X =
      f x • mvfderiv I s x X + mvfderiv I f x X • s x := by
  let L : ℂ →L[ℝ] (F →L[ℝ] F) := ContinuousLinearMap.lsmul ℝ ℂ
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hLf : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) (fun y => L (f y)) x :=
    (hL.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp x hf
  have h := congrArg (fun D => D X) (hLf.mvfderiv_clm_apply hs)
  change mvfderiv I (fun y => f y • s y) x X =
    f x • mvfderiv I s x X + mvfderiv I (fun y => L (f y)) x X (s x) at h
  rw [mvfderiv_clm_comp_apply L hf X] at h
  exact h

theorem positiveCovariantDerivative_complex_leibniz
    {s : ∀ x, C.positiveCore.Fiber x} {f : M → ℂ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (X : TangentSpace I x) :
    A.positiveCovariantDerivative (f • s) x X =
      f x • A.positiveCovariantDerivative s x X + mvfderiv I f x X • s x := by
  let Z := C.positiveRealCore
  have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
  have hsmul : coreChartCoordinates Z (Z.indexAt x) (f • s) =
      fun y => f y • coreChartCoordinates Z (Z.indexAt x) s y := by
    funext y
    exact (C.positiveCore.coordChange (C.indexAt y) (C.indexAt x) y).map_smul (f y) (s y)
  have hsel : coreChartCoordinates Z (Z.indexAt x) s x = (show positiveSpinors from s x) :=
    coreChartCoordinates_selected Z s x
  change mvfderiv I (coreChartCoordinates Z (Z.indexAt x) (f • s)) x X +
    positiveActionMatrixCLM (A.matrixForm (Z.indexAt x) x X)
      (f x • (show positiveSpinors from s x)) = _
  rw [hsmul, mvfderiv_complex_smul_apply hf hs' X, map_smul, hsel]
  change f x • mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      mvfderiv I f x X • (show positiveSpinors from s x) +
        f x • positiveActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (s x) =
    f x • (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      positiveActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (s x)) +
        mvfderiv I f x X • (show positiveSpinors from s x)
  rw [smul_add]
  abel

theorem negativeCovariantDerivative_complex_leibniz
    {s : ∀ x, C.negativeCore.Fiber x} {f : M → ℂ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (X : TangentSpace I x) :
    A.negativeCovariantDerivative (f • s) x X =
      f x • A.negativeCovariantDerivative s x X + mvfderiv I f x X • s x := by
  let Z := C.negativeRealCore
  have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
  have hsmul : coreChartCoordinates Z (Z.indexAt x) (f • s) =
      fun y => f y • coreChartCoordinates Z (Z.indexAt x) s y := by
    funext y
    exact (C.negativeCore.coordChange (C.indexAt y) (C.indexAt x) y).map_smul (f y) (s y)
  have hsel : coreChartCoordinates Z (Z.indexAt x) s x = (show negativeSpinors from s x) :=
    coreChartCoordinates_selected Z s x
  change mvfderiv I (coreChartCoordinates Z (Z.indexAt x) (f • s)) x X +
    negativeActionMatrixCLM (A.matrixForm (Z.indexAt x) x X)
      (f x • (show negativeSpinors from s x)) = _
  rw [hsmul, mvfderiv_complex_smul_apply hf hs' X, map_smul, hsel]
  change f x • mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      mvfderiv I f x X • (show negativeSpinors from s x) +
        f x • negativeActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (s x) =
    f x • (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      negativeActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (s x)) +
        mvfderiv I f x X • (show negativeSpinors from s x)
  rw [smul_add]
  abel

end SpinCConnectionForms4
end Connection

section Manifold
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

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

def bundleDiracPlusLinear :
    ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber →ₗ[ℂ]
      (∀ x, C.negativeCore.Fiber x) where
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

theorem bundleDiracPlusLinear_apply
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    bundleDiracPlusLinear A g q s x = bundleDiracPlus A g q s x := rfl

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

def bundleDiracMinusLinear :
    ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber →ₗ[ℂ]
      (∀ x, C.positiveCore.Fiber x) where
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

theorem bundleDiracMinusLinear_apply
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    bundleDiracMinusLinear A g q s x = bundleDiracMinus A g q s x := rfl

end Manifold

end
end IndexTheory.Index.Spin4
