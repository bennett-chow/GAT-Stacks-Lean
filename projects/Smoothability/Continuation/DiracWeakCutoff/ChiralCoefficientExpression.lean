import Continuation.DiracWeakCutoff.FirstJetExpression
import Continuation.DiracFirstJetImage.PositiveCoefficients
import Continuation.DiracNegativeFirstJetImage.NegativeCoefficients

/-! Literal finite L2 coefficient expressions for the existing SpinC chart extensions. -/
noncomputable section
namespace IndexTheory.Index.Spin4.CompletedCutoff4
open Bundle MeasureTheory Set DifferentialGeometry
open ChartCoefficients4 ChartCoefficientExtension4 Smoothability.DiracWeakCutoff
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  (c d : M) {K : Set EuStd} (hK : IsCompact K)
  (hKΩ : K ⊆ chartCoefficientDomain (C := C) c d)

/-- The existing positive compact chart coefficients applied to genuine L2 first-jet data. -/
def positiveFirstJetLp (U : Lp positiveSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd)) :
    Lp negativeSpinors 2 (volume : Measure EuStd) :=
  firstJetLp (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedPositiveCoefficient A g q c d hK hKΩ none)
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).2.1 U Uj

/-- Continuity of the exact coefficient expression for arbitrary continuous input families. -/
theorem positiveFirstJetLp_continuous {X : Type*} [TopologicalSpace X]
    (U : X → Lp positiveSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → X → Lp positiveSpinors 2 (volume : Measure EuStd))
    (hU : Continuous U) (hUj : ∀ j, Continuous (Uj j)) :
    Continuous (fun x => positiveFirstJetLp A g q R c d hK hKΩ (U x) (fun j => Uj j x)) :=
  continuous_firstJetLp (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedPositiveCoefficient A g q c d hK hKΩ none)
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).2.1 U Uj hU hUj

include R in
/-- Square integrability of the literal classical expression from its actual first partials. -/
theorem positiveExpression_memLp {f : EuStd → positiveSpinors} (hf : MemLp f 2 volume)
    (hfj : ∀ j, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 volume) :
    MemLp (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
      (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
      (extendedPositiveCoefficient A g q c d hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) f) 2 volume :=
  memLp_firstOrder_of_partials (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedPositiveCoefficient A g q c d hK hKΩ none)
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).2.1 hf hfj

/-- First-jet L2 classes recover the unchanged classical expression exactly. -/
theorem positiveFirstJetLp_toLp {f : EuStd → positiveSpinors} (hf : MemLp f 2 volume)
    (hfj : ∀ j, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 volume) :
    positiveFirstJetLp A g q R c d hK hKΩ (hf.toLp f)
      (fun j => (hfj j).toLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))) =
    (positiveExpression_memLp A g q R c d hK hKΩ hf hfj).toLp
      (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
        (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
        (extendedPositiveCoefficient A g q c d hK hKΩ none)
        (fun j => EuclideanSpace.single j 1) f) :=
  firstJetLp_toLp (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedPositiveCoefficient A g q c d hK hKΩ none)
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).2.1 hf hfj

/-- The existing negative compact chart coefficients applied to genuine L2 first-jet data. -/
def negativeFirstJetLp (U : Lp negativeSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd)) :
    Lp positiveSpinors 2 (volume : Measure EuStd) :=
  firstJetLp (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedNegativeCoefficient A g q c d hK hKΩ none)
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).2.1 U Uj

/-- Continuity of the exact coefficient expression for arbitrary continuous input families. -/
theorem negativeFirstJetLp_continuous {X : Type*} [TopologicalSpace X]
    (U : X → Lp negativeSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → X → Lp negativeSpinors 2 (volume : Measure EuStd))
    (hU : Continuous U) (hUj : ∀ j, Continuous (Uj j)) :
    Continuous (fun x => negativeFirstJetLp A g q R c d hK hKΩ (U x) (fun j => Uj j x)) :=
  continuous_firstJetLp (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedNegativeCoefficient A g q c d hK hKΩ none)
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).2.1 U Uj hU hUj

include R in
/-- Square integrability of the literal classical expression from its actual first partials. -/
theorem negativeExpression_memLp {f : EuStd → negativeSpinors} (hf : MemLp f 2 volume)
    (hfj : ∀ j, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 volume) :
    MemLp (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
      (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
      (extendedNegativeCoefficient A g q c d hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) f) 2 volume :=
  memLp_firstOrder_of_partials (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedNegativeCoefficient A g q c d hK hKΩ none)
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).2.1 hf hfj

/-- First-jet L2 classes recover the unchanged classical expression exactly. -/
theorem negativeFirstJetLp_toLp {f : EuStd → negativeSpinors} (hf : MemLp f 2 volume)
    (hfj : ∀ j, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 volume) :
    negativeFirstJetLp A g q R c d hK hKΩ (hf.toLp f)
      (fun j => (hfj j).toLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))) =
    (negativeExpression_memLp A g q R c d hK hKΩ hf hfj).toLp
      (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
        (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
        (extendedNegativeCoefficient A g q c d hK hKΩ none)
        (fun j => EuclideanSpace.single j 1) f) :=
  firstJetLp_toLp (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedNegativeCoefficient A g q c d hK hKΩ none)
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).2.1 hf hfj

/-- The literal coefficient expression satisfies the original weak equation
for every genuine first-weak-partial family in the positive chiral fiber. -/
theorem positiveFirstJetLp_weakEquation
    (U : Lp positiveSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (hweak : ∀ j, ∀ L : positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ) :
    IndexTheory.Index.FirstOrderGraphMollification.WeakEquation volume
      (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
      (extendedPositiveCoefficient A g q c d hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) U
      (positiveFirstJetLp A g q R c d hK hKΩ U Uj) :=
  firstJetLp_weakEquation (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedPositiveCoefficient A g q c d hK hKΩ none)
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).2.1
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).1)
    U Uj hweak

/-- The literal coefficient expression satisfies the original weak equation
for every genuine first-weak-partial family in the negative chiral fiber. -/
theorem negativeFirstJetLp_weakEquation
    (U : Lp negativeSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (hweak : ∀ j, ∀ L : negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ) :
    IndexTheory.Index.FirstOrderGraphMollification.WeakEquation volume
      (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
      (extendedNegativeCoefficient A g q c d hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) U
      (negativeFirstJetLp A g q R c d hK hKΩ U Uj) :=
  firstJetLp_weakEquation (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).1.continuous)
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedNegativeCoefficient A g q c d hK hKΩ none)
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).1.continuous
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).2.1
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).1)
    U Uj hweak

/-- An exact equality of L2 forcing classes transfers the genuine weak equation. -/
theorem positiveFirstJetLp_weakEquation_of_eq
    (U : Lp positiveSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (F : Lp negativeSpinors 2 (volume : Measure EuStd))
    (hweak : ∀ j, ∀ L : positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : positiveFirstJetLp A g q R c d hK hKΩ U Uj = F) :
    IndexTheory.Index.FirstOrderGraphMollification.WeakEquation volume
      (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
      (extendedPositiveCoefficient A g q c d hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) U F := by
  subst F
  exact positiveFirstJetLp_weakEquation A g q R c d hK hKΩ U Uj hweak

/-- An exact equality of L2 forcing classes transfers the genuine weak equation. -/
theorem negativeFirstJetLp_weakEquation_of_eq
    (U : Lp negativeSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (F : Lp positiveSpinors 2 (volume : Measure EuStd))
    (hweak : ∀ j, ∀ L : negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : negativeFirstJetLp A g q R c d hK hKΩ U Uj = F) :
    IndexTheory.Index.FirstOrderGraphMollification.WeakEquation volume
      (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
      (extendedNegativeCoefficient A g q c d hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) U F := by
  subst F
  exact negativeFirstJetLp_weakEquation A g q R c d hK hKΩ U Uj hweak

end IndexTheory.Index.Spin4.CompletedCutoff4
