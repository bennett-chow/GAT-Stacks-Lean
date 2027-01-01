import Continuation.DiracWeakCutoff.ChiralCoefficientExpression
import Continuation.DiracH1GraphMollifier.H1GraphMollifier
import Continuation.DiracFirstJetImage.PositiveCoefficients
import Continuation.DiracNegativeFirstJetImage.NegativeCoefficients

/-! One-kernel graph limits for the unchanged compact chiral coefficient extensions. -/
noncomputable section
namespace IndexTheory.Index.Spin4.CompletedCutoff4
open Bundle MeasureTheory Set Filter DifferentialGeometry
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

include R in
/-- The same scalar mollifier converges with all first jets of input and
actual operator image for the existing positive chart coefficient extension. -/
theorem positiveFirstJetLp_mollifier_limits
    (U : Lp positiveSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (F : Lp negativeSpinors 2 (volume : Measure EuStd))
    (Fj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (hU : ∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    (hw : FirstOrderGraphMollification.WeakEquation volume
      (fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j))
      (extendedPositiveCoefficient A g q c d hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) U F)
    {κ : EuStd → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκn : ∀ x, 0 ≤ κ x) (hκm : ∫ x, κ x = 1) :
    let a := fun j => extendedPositiveCoefficient A g q c d hK hKΩ (some j)
    let b := extendedPositiveCoefficient A g q c d hK hKΩ none
    let dirs := fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ)
    let v := fun ε => L2ApproximateIdentity.mollify volume κ ε U
    Tendsto (fun ε : ℝ => eLpNorm (v ε - ⇑U) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (v ε) x (dirs j)) - ⇑(Uj j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm
      (FirstOrderGraphMollification.firstOrder a b dirs (v ε) - ⇑F) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (FirstOrderGraphMollification.firstOrder a b dirs (v ε))
        x (dirs j)) - ⇑(Fj j)) 2 volume) (𝓝[>] 0) (𝓝 0)) :=
  H1GraphMollifier.tendsto_h1_graph_mollify U Uj F Fj hU hF
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).1)
    (fun j => (extendedPositiveCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).1
    (extendedPositiveCoefficient_properties A g q R c d hK hKΩ none).2.1
    hw hκ hκc hκn hκm

include R in
/-- The same scalar mollifier converges with all first jets of input and
actual operator image for the existing negative chart coefficient extension. -/
theorem negativeFirstJetLp_mollifier_limits
    (U : Lp negativeSpinors 2 (volume : Measure EuStd))
    (Uj : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (F : Lp positiveSpinors 2 (volume : Measure EuStd))
    (Fj : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (hU : ∀ j (L : negativeSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : positiveSpinors →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    (hw : FirstOrderGraphMollification.WeakEquation volume
      (fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j))
      (extendedNegativeCoefficient A g q c d hK hKΩ none)
      (fun j => EuclideanSpace.single j 1) U F)
    {κ : EuStd → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκn : ∀ x, 0 ≤ κ x) (hκm : ∫ x, κ x = 1) :
    let a := fun j => extendedNegativeCoefficient A g q c d hK hKΩ (some j)
    let b := extendedNegativeCoefficient A g q c d hK hKΩ none
    let dirs := fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ)
    let v := fun ε => L2ApproximateIdentity.mollify volume κ ε U
    Tendsto (fun ε : ℝ => eLpNorm (v ε - ⇑U) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (v ε) x (dirs j)) - ⇑(Uj j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm
      (FirstOrderGraphMollification.firstOrder a b dirs (v ε) - ⇑F) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (FirstOrderGraphMollification.firstOrder a b dirs (v ε))
        x (dirs j)) - ⇑(Fj j)) 2 volume) (𝓝[>] 0) (𝓝 0)) :=
  H1GraphMollifier.tendsto_h1_graph_mollify U Uj F Fj hU hF
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).1)
    (fun j => (extendedNegativeCoefficient_properties A g q R c d hK hKΩ (some j)).2.1)
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).1
    (extendedNegativeCoefficient_properties A g q R c d hK hKΩ none).2.1
    hw hκ hκc hκn hκm

end IndexTheory.Index.Spin4.CompletedCutoff4
