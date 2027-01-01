import IndexTheory.Integration.MetricFormL2Pairing
import IndexTheory.Index.FullExteriorFrame4
import IndexTheory.Index.OneFormPairingBridge
import Mathlib.Tactic.Linter

/-!
# L6: Ayush's exterior L² pairing of two-forms is Codex's C6 pairing of their imaginary images

For real smooth two-forms θ, ψ on a compact Riemannian 4-manifold with a spin-c cocycle `C` and
matching coframes `q`:
`metricFormL2Inner g θ ψ = Re ⟪emb (fromComplexForm (i θ)), emb (fromComplexForm (i ψ))⟫`,
where `i θ = mapRealTwoForm (Complex.I • Complex.ofRealCLM) θ` (as in Codex's `imaginaryExterior`)
and `emb` is Codex's smooth L² embedding into the C6 two-form bundle `complexCore C`.

Pointwise, Codex's fibre is `C6` with the Euclidean inner product, and `fiberEquiv` takes the six
increasing-pair coordinates in the coframe `q (C.indexAt x) x`. Ayush's degree-two inner product
in the same orthonormal basis is half the sum over ordered pairs
(`factorial_mul_metricExteriorInnerAt`), which antisymmetry folds onto the six increasing pairs.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.TwoFormPairingBridge
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricComplexTwoForm4 SmoothDPlus4 FullExteriorFrame4
open Spin4 Spin4.VariationWeitzenbock4 OneFormPairingBridge TwoFormRepresentation4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

private theorem twoForm_swap' (α : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    α ![v, u] = -α ![u, v] := by
  have h := α.toAlternatingMap.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
  have he : (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, u] := by
    ext i
    fin_cases i <;> rfl
  exact he ▸ h

private theorem twoForm_self (α : V [⋀^Fin 2]→L[ℝ] ℝ) (v : V) : α ![v, v] = 0 :=
  α.toAlternatingMap.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)

/-- The sum over ordered frame pairs of a product of two-forms is twice the sum over the six
increasing pairs. -/
theorem sum_ordered_pairs_eq_two_mul (α β : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) :
    (∑ j : Fin 2 → Fin 4, α (fun i => e (j i)) * β (fun i => e (j i))) =
      2 * ∑ p : Fin 6, α ![e (pairFirst p), e (pairSecond p)] *
        β ![e (pairFirst p), e (pairSecond p)] := by
  have hfun : ∀ j : Fin 2 → Fin 4, (fun i => e (j i)) = ![e (j 0), e (j 1)] := by
    intro j
    funext i
    fin_cases i <;> rfl
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _
    (fun ab => α ![e ab.1, e ab.2] * β ![e ab.1, e ab.2]) (fun j => by rw [hfun]; rfl),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, pairFirst, pairSecond, twoForm_self,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul]
  rw [twoForm_swap' α (e 0) (e 1), twoForm_swap' β (e 0) (e 1),
    twoForm_swap' α (e 0) (e 2), twoForm_swap' β (e 0) (e 2),
    twoForm_swap' α (e 0) (e 3), twoForm_swap' β (e 0) (e 3),
    twoForm_swap' α (e 1) (e 2), twoForm_swap' β (e 1) (e 2),
    twoForm_swap' α (e 1) (e 3), twoForm_swap' β (e 1) (e 3),
    twoForm_swap' α (e 2) (e 3), twoForm_swap' β (e 2) (e 3)]
  ring

end Algebra

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- The imaginary complexification `i θ` of a real alternating form. -/
abbrev imaginaryOf {x : M} (θ : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).compContinuousAlternatingMap θ

/-- Pointwise L6: Ayush's degree-two exterior inner product is the real part of Codex's fibre
inner product of the imaginary images. -/
theorem metricExteriorInnerAt_two_eq (x : M) (θ ψ : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x θ ψ =
      (inner ℂ (fiberEquiv C g q x (imaginaryOf θ)) (fiberEquiv C g q x (imaginaryOf ψ))).re := by
  let p := q (C.indexAt x) x
  have h := factorial_mul_metricExteriorInnerAt g x (coframeBasis x p)
    (coframeBasis_orthonormal x p) θ ψ
  rw [sum_ordered_pairs_eq_two_mul θ ψ (fun i => coframeBasis x p i)] at h
  simp only [Nat.factorial_two, Nat.cast_ofNat] at h
  have hl : metricExteriorInnerAt g x θ ψ = ∑ r : Fin 6,
      θ ![coframeBasis x p (pairFirst r), coframeBasis x p (pairSecond r)] *
        ψ ![coframeBasis x p (pairFirst r), coframeBasis x p (pairSecond r)] := by
    linarith
  rw [hl]
  change _ = (inner ℂ (tangentCoordinatesEquiv g x p (imaginaryOf θ))
    (tangentCoordinatesEquiv g x p (imaginaryOf ψ))).re
  rw [tangentCoordinatesEquiv_apply, tangentCoordinatesEquiv_apply, PiLp.inner_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [coframeBasis_apply]
  change _ = (inner ℂ (Complex.I * (θ _ : ℂ)) (Complex.I * (ψ _ : ℂ))).re
  simp [Complex.mul_re, Complex.mul_im, mul_comm]

variable [T2Space M] [CompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The C6 section `fromComplexForm (i θ)` of a real smooth two-form. -/
abbrev imaginarySection (θ : DifferentialForm I M 2) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber :=
  fromComplexForm C g q hm hq (mapRealTwoForm (Complex.I • Complex.ofRealCLM) θ)

/-- **L6.** Ayush's exterior L² pairing of real smooth two-forms is the real part of Codex's
L² pairing of their imaginary C6 sections. -/
theorem metricFormL2Inner_two_eq (θ ψ : DifferentialForm I M 2) :
    metricFormL2Inner g θ ψ =
      (inner ℂ (HermitianSectionL2.smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I
          (riemannianVolumeMeasure I M g)
          (imaginarySection C g q hm hq θ))
        (HermitianSectionL2.smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I
          (riemannianVolumeMeasure I M g)
          (imaginarySection C g q hm hq ψ))).re := by
  let s : HermitianSectionL2.SmoothL2 (F := C6) (V := (complexCore C).Fiber) I
      (riemannianVolumeMeasure I M g) := imaginarySection C g q hm hq θ
  let t : HermitianSectionL2.SmoothL2 (F := C6) (V := (complexCore C).Fiber) I
      (riemannianVolumeMeasure I M g) := imaginarySection C g q hm hq ψ
  calc metricFormL2Inner g θ ψ
      = (∫ x, inner ℂ (imaginarySection C g q hm hq θ x) (imaginarySection C g q hm hq ψ x)
          ∂riemannianVolumeMeasure I M g).re := by
        unfold metricFormL2Inner
        exact (integral_congr_ae (Filter.Eventually.of_forall fun x =>
          metricExteriorInnerAt_two_eq C g q x (θ x) (ψ x))).trans
          (integral_re (HermitianSectionL2.integrable_inner I (riemannianVolumeMeasure I M g) s t))
    _ = (inner ℂ s t).re := rfl
    _ = _ := congrArg Complex.re
        ((HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g)).inner_map_map s t).symm

end IndexTheory.Index.TwoFormPairingBridge
#lint- only unusedArguments simpNF checkType synTaut
