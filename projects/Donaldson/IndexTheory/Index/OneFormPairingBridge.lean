import IndexTheory.Integration.MetricFormL2Pairing
import IndexTheory.Index.CodifferentialPairing
import DifferentialGeometry.Tensor.Exterior.Cotangent
import Mathlib.Tactic.Linter

/-!
# L5: Codex's real L² pairing of one-forms is Ayush's exterior L² pairing

For smooth real one-forms α, β on a compact Riemannian 4-manifold:
`⟪realSmoothEmbedding Q α, realSmoothEmbedding Q β⟫ = metricFormL2Inner g α' β'`,
where `α' = DifferentialForm.ofCotangent α` (the DG one-form, as in Codex's `realExterior`).

Pointwise, Ayush's degree-one exterior inner product is evaluated in the orthonormal basis of a metric
coframe (`factorial_mul_metricExteriorInnerAt`), and Codex's `β (α♯)` is expanded in the same
coframe (`metricCovectorSharp_eq_sum`). The integrals then agree by `real_L2_pairing`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.OneFormPairingBridge
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent SmoothRealCovectorSharp4 MetricCotangentL2Real
open Spin4 Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M}

/-- The basis of a tangent space given by a metric coframe. -/
def coframeBasis (x : M) (p : MetricTangentCoframe g x) :
    Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (p.toContinuousLinearEquiv g).symm.toLinearEquiv

theorem coframeBasis_apply (x : M) (p : MetricTangentCoframe g x) (i : Fin 4) :
    coframeBasis x p i = (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1) := by
  simp [coframeBasis]

/-- The coframe basis is orthonormal for the metric. -/
theorem coframeBasis_orthonormal (x : M) (p : MetricTangentCoframe g x) (i j : Fin 4) :
    g.inner x (coframeBasis x p i) (coframeBasis x p j) = if i = j then 1 else 0 := by
  rw [coframeBasis_apply, coframeBasis_apply, MetricTangentCoframe.inner_symm_continuousLinearEquiv,
    EuclideanSpace.inner_single_left]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Pointwise L5: Ayush's degree-one exterior inner product of two covectors is `b (a♯)`. -/
theorem metricExteriorInnerAt_ofSubsingleton (x : M) (p : MetricTangentCoframe g x)
    (a b : TangentSpace I x →L[ℝ] ℝ) :
    metricExteriorInnerAt g x
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) a)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) b) =
      b (metricCovectorSharp g x a) := by
  have h := factorial_mul_metricExteriorInnerAt g x (coframeBasis x p)
    (coframeBasis_orthonormal x p)
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) a)
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) b)
  rw [Nat.factorial_one, Nat.cast_one, one_mul] at h
  have hs : (∑ j : Fin 1 → Fin 4,
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) a)
        (fun i => coframeBasis x p (j i)) *
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) b)
        (fun i => coframeBasis x p (j i))) =
      ∑ i : Fin 4, a (coframeBasis x p i) * b (coframeBasis x p i) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ (fun _ => rfl)
  rw [h, hs, metricCovectorSharp_eq_sum x a p, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coframeBasis_apply, map_smul, smul_eq_mul]

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **L5.** Codex's real L² pairing of smooth one-forms is Ayush's exterior L² pairing of the
corresponding DG one-forms. -/
theorem inner_realSmoothEmbedding_eq_metricFormL2Inner {κ : Type*}
    (Q : MetricCoframeCover g κ) (α β : SmoothRealOneForm (I := I) (M := M)) :
    inner ℝ (realSmoothEmbedding Q α) (realSmoothEmbedding Q β) =
      metricFormL2Inner g (DifferentialForm.ofCotangent (fun x => α x) α.contMDiff)
        (DifferentialForm.ofCotangent (fun x => β x) β.contMDiff) := by
  rw [CodifferentialPairing.real_L2_pairing Q α β]
  unfold metricFormL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact (metricExteriorInnerAt_ofSubsingleton x (Q.coframe (Q.indexAt x) x) (α x) (β x)).symm

end IndexTheory.Index.OneFormPairingBridge
#lint- only unusedArguments simpNF checkType synTaut
