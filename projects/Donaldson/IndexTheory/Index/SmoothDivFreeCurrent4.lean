import IndexTheory.Index.RoughH1GaugeCommutator4
import IndexTheory.Index.SmoothRealCovectorPoisson4
import IndexTheory.Index.RealCurrentSeparation4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothDivFreeCurrent4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
open IndexTheory.Index.SpinorVariationH3Bound4
open HermitianSectionH1 Spin4.H1Dirac4 Spin4.BundleDiracComposition4
variable {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
open HermitianScalarMultiplier WeakLocalization4 ZeroOrderH1Four WeakDirac4
open IndexTheory.Index.RoughVariationScalarCommutation4

variable [ConnectedSpace M]
open DifferentialGeometry.Integral.DivergenceTheorem
open SmoothRealCovectorSharp4 SmoothRealCovectorPoisson4 RoughH1GaugeCommutator4
open HermitianSectionLocalL2 DifferentialGeometry.Analysis.Sobolev.Chart
open Spin4.RealCurrentVanishing4 Spin4.RealCurrentSeparation4
private local instance : MeasurableSpace R4 := borel R4
private local instance : BorelSpace R4 := ⟨rfl⟩

private theorem real_annihilation_of_decomposition {S T : Type*} [Add S]
    (L : S → ℝ) (D : T → S) (P : S → Prop) (N : T → Prop)
    (hadd : ∀ a b, L (a+b) = L a + L b)
    (hdec : ∀ s, ∃ a t, s = a+D t ∧ N t ∧ P a)
    (hP : ∀ a, P a → L a = 0) (hD : ∀ t, L (D t) = 0) : ∀ s, L s = 0 := by
  intro s
  obtain ⟨a,t,hs,_,ha⟩ := hdec s
  rw [hs,hadd,hP a ha,hD t,zero_add]

/-- Genuine smooth div-free real annihilation and SAME actual opposite kernels
imply real annihilation of every original smooth covector. -/
theorem positive_all_smooth_real_pairing_zero
    (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) (hv : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      (∀ x, divergenceG g (sharpSection Q γ) x = 0) →
        (inner ℂ (positiveVariationL2 g q hm hq γ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)).re = 0) :
    ∀ γ : SmoothRealOneForm (I := I) (M := M), (inner ℂ (positiveVariationL2 g q hm hq γ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)).re = 0 := by
  apply real_annihilation_of_decomposition
    (fun γ => (inner ℂ (positiveVariationL2 g q hm hq γ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)).re)
    (fun χ : C^∞⟮I, M; ℝ⟯ => cutoffDifferential χ.contMDiff)
    (fun γ => ∀ x, divergenceG g (sharpSection Q γ) x = 0)
    (fun χ => (∫ x, χ x ∂riemannianVolumeMeasure I M g) = 0)
  · intro γ δ
    simp only [positiveVariationL2_add,add_apply,inner_add_left,Complex.add_re]
  · exact exists_smooth_divergence_decomposition Q
  · exact hann
  · intro χ
    exact congrArg Complex.re (positive_exact_gauge_pairing_zero Q ρ a b ha hb q hm hq η c d hc hd χ.contMDiff β u v hu hv)

/-- Genuine smooth div-free real annihilation and SAME actual opposite kernels
imply real annihilation of every original smooth covector. -/
theorem negative_all_smooth_real_pairing_zero
    (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) (hv : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      (∀ x, divergenceG g (sharpSection Q γ) x = 0) →
        (inner ℂ (negativeVariationL2 g q hm hq γ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v)).re = 0) :
    ∀ γ : SmoothRealOneForm (I := I) (M := M), (inner ℂ (negativeVariationL2 g q hm hq γ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v)).re = 0 := by
  apply real_annihilation_of_decomposition
    (fun γ => (inner ℂ (negativeVariationL2 g q hm hq γ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v)).re)
    (fun χ : C^∞⟮I, M; ℝ⟯ => cutoffDifferential χ.contMDiff)
    (fun γ => ∀ x, divergenceG g (sharpSection Q γ) x = 0)
    (fun χ => (∫ x, χ x ∂riemannianVolumeMeasure I M g) = 0)
  · intro γ δ
    simp only [negativeVariationL2_add,add_apply,inner_add_left,Complex.add_re]
  · exact exists_smooth_divergence_decomposition Q
  · exact hann
  · intro χ
    exact congrArg Complex.re (negative_exact_gauge_pairing_zero Q ρ a b ha hb q hm hq η c d hc hd χ.contMDiff β u v hu hv)

/-- Actual four normalized real currents, with the same i/2 and independent frames. -/
abbrev positive_normalized_current_ae_zero
    (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) (hv : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      (∀ x, divergenceG g (sharpSection Q γ) x = 0) →
        (inner ℂ (positiveVariationL2 g q hm hq γ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)).re = 0) (x₀ y₀ p₀ : M) :=
  Spin4.RealCurrentVanishing4.positive_normalized_current_ae_zero g q hm hq Q x₀ y₀ p₀
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)
    (fun γ _ => positive_all_smooth_real_pairing_zero Q ρ a b ha hb q hm hq η c d hc hd β u v hu hv hann γ)

/-- Actual local opposite representative zero on the nonzero-input subset;
no UCP or global vanishing conclusion. -/
theorem positive_opposite_zero_on_nonzero_input
    (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) (v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) (hv : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      (∀ x, divergenceG g (sharpSection Q γ) x = 0) →
        (inner ℂ (positiveVariationL2 g q hm hq γ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)).re = 0) (x₀ y₀ p₀ : M) :
    ∀ᵐ z ∂modelHaar (E := R4), z ∈ modelOverlap (C := C) g Q x₀ y₀ p₀ →
      localL2 I (riemannianVolumeMeasure I M g) y₀ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) ((extChartAt I x₀).symm z) ≠ 0 →
        localL2 I (riemannianVolumeMeasure I M g) y₀ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v) ((extChartAt I x₀).symm z) = 0 :=
  Spin4.RealCurrentSeparation4.positive_opposite_zero_on_nonzero_input g q hm hq Q x₀ y₀ p₀
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)
    (fun γ _ => positive_all_smooth_real_pairing_zero Q ρ a b ha hb q hm hq η c d hc hd β u v hu hv hann γ)

/-- Actual four normalized real currents, with the same i/2 and independent frames. -/
abbrev negative_normalized_current_ae_zero
    (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) (hv : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      (∀ x, divergenceG g (sharpSection Q γ) x = 0) →
        (inner ℂ (negativeVariationL2 g q hm hq γ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v)).re = 0) (x₀ y₀ p₀ : M) :=
  Spin4.RealCurrentVanishing4.negative_normalized_current_ae_zero g q hm hq Q x₀ y₀ p₀
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v)
    (fun γ _ => negative_all_smooth_real_pairing_zero Q ρ a b ha hb q hm hq η c d hc hd β u v hu hv hann γ)

/-- Actual local opposite representative zero on the nonzero-input subset;
no UCP or global vanishing conclusion. -/
theorem negative_opposite_zero_on_nonzero_input
    (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) (v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u = 0) (hv : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v = 0)
    (hann : ∀ γ : SmoothRealOneForm (I := I) (M := M),
      (∀ x, divergenceG g (sharpSection Q γ) x = 0) →
        (inner ℂ (negativeVariationL2 g q hm hq γ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u)) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v)).re = 0) (x₀ y₀ p₀ : M) :
    ∀ᵐ z ∂modelHaar (E := R4), z ∈ modelOverlap (C := C) g Q x₀ y₀ p₀ →
      localL2 I (riemannianVolumeMeasure I M g) y₀ (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) ((extChartAt I x₀).symm z) ≠ 0 →
        localL2 I (riemannianVolumeMeasure I M g) y₀ (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v) ((extChartAt I x₀).symm z) = 0 :=
  Spin4.RealCurrentSeparation4.negative_opposite_zero_on_nonzero_input g q hm hq Q x₀ y₀ p₀
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u) (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v)
    (fun γ _ => negative_all_smooth_real_pairing_zero Q ρ a b ha hb q hm hq η c d hc hd β u v hu hv hann γ)

end IndexTheory.Index.SmoothDivFreeCurrent4
