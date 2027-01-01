/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz
import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-!
# Tensor-field calculus for the commutator `[Δ, ∇]`

Field-level identities for the Levi-Civita derivative `covStep` of one metric `g`, new slots
first. They are the statements of the pinned package's Thurston-chapter calculus
(`GC.Geometry.covStep_product`, `GC.Geometry.covStep_metricTrace`,
`GC.Geometry.lapField_covStep`), which are not part of the built dependency closure; the
proofs are the same.

* `covStep_domDomCongr_frontExtend`: `∇` commutes with slot permutations.
* `covStep_product`: the Leibniz rule for tensor products.
* `covStep_metricTrace`: `∇` commutes with the metric trace of the first two slots.
* `ricciSwapField`, `lapField`, `lapCommField`: `∇²A - (∇²A with the derivative slots swapped)`,
  the rough Laplacian `tr₀₁ ∇²A`, and the commutator field.
* `lapField_covStep`: `Δ(∇A) = ∇(ΔA) + lapCommField A`.
-/

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow
open Set
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.ThirdCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

/-- `∇` commutes with slot permutations. -/
theorem covStep_domDomCongr_frontExtend (g : SmoothRiemannianMetric I M) {s s' : ℕ}
    (e : Fin s ≃ Fin s') (Z : TF s) :
    covStep g s' (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e Z) =
      Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (frontExtendEquiv e) (covStep g s Z) := by
  refine DFunLike.ext _ _ fun x => ?_
  rw [covStep_apply, Tensor0SField.domDomCongr_apply, covStep_apply,
    totalNabla0SFun_domDomCongr]

omit [T2Space M] in
/-- Slot permutations preserve the norm. -/
theorem normSq0S_domDomCongr' (g : SmoothRiemannianMetric I M) (x : M) {s s' : ℕ}
    (e : Fin s ≃ Fin s')
    (A : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s x) :
    normSq0S g x s' (A.domDomCongr e) = normSq0S g x s A := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  exact normSq0S_domDomCongr g x b (metricInverseInBasis_of_orthonormal g b hb) e A

omit [T2Space M] in
/-- The norm of a tensor product is the product of the norms. -/
theorem normSq0S_product' (g : SmoothRiemannianMetric I M) (x : M) {s q : ℕ} (A : TF s)
    (B : TF q) :
    normSq0S g x (s + q) (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x) =
      normSq0S g x s (A x) * normSq0S g x q (B x) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  exact normSq0S_product g x b (metricInverseInBasis_of_orthonormal g b hb) A B

/-- **The Leibniz rule** for the tensor product of two fields. -/
theorem covStep_product (g : SmoothRiemannianMetric I M) {s q : ℕ} (A : TF s) (B : TF q) :
    covStep g (s + q) (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B) =
      Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (leibnizLeftEquiv s q)
          (tensor0SFieldProduct (∞ : WithTop ℕ∞) (covStep g s A) B) +
        Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (leibnizRightEquiv s q)
          (tensor0SFieldProduct (∞ : WithTop ℕ∞) A (covStep g q B)) :=
  totalNabla0SRealizes_unique (iterCov_realizes g (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B) 0)
    (nabla0S_product_realizes _ A B _ _ (iterCov_realizes g A 0) (iterCov_realizes g B 0))

/-- The slot shuffle moving the new derivative slot behind the two traced slots. -/
def traceShiftEquiv (s : ℕ) : Fin (s + 2 + 1) ≃ Fin (s + 1 + 2) :=
  (Equiv.swap (0 : Fin (s + 2 + 1)) (Fin.succ 0)).trans
    (Equiv.swap (Fin.succ (0 : Fin (s + 2))) (Fin.succ (Fin.succ (0 : Fin (s + 1)))))

theorem traceShiftEquiv_comp {α : Type*} {s : ℕ} (X Y Z : α) (tail : Fin s → α) :
    (Fin.cons Y (Fin.cons Z (Fin.cons X tail)) : Fin (s + 1 + 2) → α) ∘ traceShiftEquiv s =
      Fin.cons X (Fin.cons Y (Fin.cons Z tail)) := by
  have h01 : (0 : Fin (s + 2 + 1)) ≠ Fin.succ 0 := (Fin.succ_ne_zero _).symm
  have h02 : (0 : Fin (s + 2 + 1)) ≠ Fin.succ (Fin.succ (0 : Fin (s + 1))) :=
    (Fin.succ_ne_zero _).symm
  have h12 : (Fin.succ (0 : Fin (s + 2)) : Fin (s + 2 + 1)) ≠
      Fin.succ (Fin.succ (0 : Fin (s + 1))) := fun h =>
    Fin.succ_ne_zero (0 : Fin (s + 1)) (Fin.succ_injective _ h).symm
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i) i
  · simp only [Function.comp_apply, traceShiftEquiv, Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_left]
    rfl
  · simp only [Function.comp_apply, traceShiftEquiv, Equiv.trans_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h01 h02]
    rfl
  · simp only [Function.comp_apply, traceShiftEquiv, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right]
    rfl
  · have h0 : (i.succ.succ.succ : Fin (s + 2 + 1)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (i.succ.succ.succ : Fin (s + 2 + 1)) ≠ Fin.succ 0 := fun h =>
      Fin.succ_ne_zero _ (Fin.succ_injective _ h)
    have h2 : (i.succ.succ.succ : Fin (s + 2 + 1)) ≠ Fin.succ (Fin.succ (0 : Fin (s + 1))) :=
      fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h))
    simp only [Function.comp_apply, traceShiftEquiv, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rfl

/-- `∇` commutes with the metric trace of the first two slots. -/
theorem covStep_metricTrace (g : SmoothRiemannianMetric I M) {s : ℕ} (C : TF (s + 2)) :
    covStep g s (metricTraceFirstTwoField g C) =
      metricTraceFirstTwoField g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (traceShiftEquiv s)
        (covStep g (s + 2) C)) := by
  classical
  refine DFunLike.ext _ _ fun x => tensor0SSpace_ext (s + 1) x fun v => ?_
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  rw [← Fin.cons_self_tail v, covStep_apply,
    nabla_metricTraceFirstTwo0S _ g (leviCivitaConnectionOfMetric_isMetricCompatible g) C b _ hinv,
    metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b _ hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply, covStep_apply]
  congr 2
  have h := traceShiftEquiv_comp (v 0) (b i) (b j) (Fin.tail v)
  simp only [metricTraceInput]
  exact (congrFun h ·) |> funext |>.symm ▸ rfl

/-- The transposition of the first two slots. -/
def swap01 (n : ℕ) : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (Fin.succ 0)

theorem cons_comp_swap01 {α : Type*} {n : ℕ} (a b : α) (r : Fin n → α) :
    (Fin.cons a (Fin.cons b r) : Fin (n + 2) → α) ∘ swap01 n = Fin.cons b (Fin.cons a r) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp [swap01]
  · simp [swap01]
  · have h0 : (i.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (i.succ.succ : Fin (n + 2)) ≠ Fin.succ 0 := fun h =>
      Fin.succ_ne_zero _ (Fin.succ_injective _ h)
    simp only [Function.comp_apply, swap01, Equiv.swap_apply_of_ne_of_ne h0 h1]
    rfl

theorem cons_comp_frontExtend_swap01 {α : Type*} {n : ℕ} (a b c : α) (r : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c r)) : Fin (n + 2 + 1) → α) ∘
        frontExtendEquiv (swap01 n) = Fin.cons a (Fin.cons c (Fin.cons b r)) := by
  funext i
  rw [Function.comp_apply, cons_apply_frontExtendEquiv, cons_comp_swap01]

omit [T2Space M] in
/-- The metric trace of the first two slots in a basis. -/
theorem metricTraceFirstTwoField_apply_basis (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : TF (s + 2)) (x : M) {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (b : Module.Basis Idx ℝ (TangentSpace I x)) (gInv : Idx → Idx → ℝ)
    (hinv : MetricInverseInBasis (I := I) g x b gInv) (tail : Fin s → TangentSpace I x) :
    metricTraceFirstTwoField g A x tail =
      ∑ i, ∑ j, gInv i j * A x (Fin.cons (b i) (Fin.cons (b j) tail)) := by
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b gInv hinv]
  rfl

/-- `∇²A - (∇²A with the two derivative slots swapped)`. -/
def ricciSwapField (g : SmoothRiemannianMetric I M) (k : ℕ) (A : TF k) : TF (k + 2) :=
  iterCov g k A 2 - Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (swap01 k) (iterCov g k A 2)

/-- The rough Laplacian `tr₀₁ ∇²A` as a field. -/
def lapField (g : SmoothRiemannianMetric I M) (k : ℕ) (A : TF k) : TF k :=
  metricTraceFirstTwoField g (iterCov g k A 2)

/-- The commutator field `Δ(∇A) - ∇(ΔA)`. -/
def lapCommField (g : SmoothRiemannianMetric I M) (k : ℕ) (A : TF k) : TF (k + 1) :=
  metricTraceFirstTwoField g (covStep g (k + 2) (ricciSwapField g k A)) +
    metricTraceFirstTwoField g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      (frontExtendEquiv (swap01 k)) (ricciSwapField g (k + 1) (covStep g k A)))

theorem ricciSwapField_apply (g : SmoothRiemannianMetric I M) {k : ℕ} (A : TF k) (x : M)
    (X Y : TangentSpace I x) (r : Fin k → TangentSpace I x) :
    ricciSwapField g k A x (Fin.cons X (Fin.cons Y r)) =
      iterCov g k A 2 x (Fin.cons X (Fin.cons Y r)) -
        iterCov g k A 2 x (Fin.cons Y (Fin.cons X r)) := by
  rw [ricciSwapField, ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  congr 1
  exact congrArg _ (cons_comp_swap01 X Y r)

theorem covStep_ricciSwapField_apply (g : SmoothRiemannianMetric I M) {k : ℕ} (A : TF k)
    (x : M) (W X Y : TangentSpace I x) (r : Fin k → TangentSpace I x) :
    covStep g (k + 2) (ricciSwapField g k A) x (Fin.cons W (Fin.cons X (Fin.cons Y r))) =
      iterCov g k A 3 x (Fin.cons W (Fin.cons X (Fin.cons Y r))) -
        iterCov g k A 3 x (Fin.cons W (Fin.cons Y (Fin.cons X r))) := by
  rw [ricciSwapField, covStep_sub, covStep_domDomCongr_frontExtend, ContMDiffSection.coe_sub,
    Pi.sub_apply, Tensor0SSpace.sub_apply, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply]
  congr 1
  exact congrArg _ (cons_comp_frontExtend_swap01 W X Y r)

/-- **The commutator of the rough Laplacian with `∇`**: `Δ(∇A) = ∇(ΔA) + lapCommField A`. -/
theorem lapField_covStep (g : SmoothRiemannianMetric I M) {k : ℕ} (A : TF k) :
    lapField g (k + 1) (covStep g k A) = covStep g k (lapField g k A) + lapCommField g k A := by
  classical
  refine DFunLike.ext _ _ fun x => tensor0SSpace_ext (k + 1) x fun v => ?_
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  rw [← Fin.cons_self_tail v]
  set c := v 0
  set r := Fin.tail v
  rw [ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply, lapCommField,
    ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply, lapField, lapField,
    covStep_metricTrace]
  rw [metricTraceFirstTwoField_apply_basis g _ x b _ hinv,
    metricTraceFirstTwoField_apply_basis g _ x b _ hinv,
    metricTraceFirstTwoField_apply_basis g _ x b _ hinv,
    metricTraceFirstTwoField_apply_basis g _ x b _ hinv, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    show (fun a => (Fin.cons (b i) (Fin.cons (b j) (Fin.cons c r)) :
        Fin (k + 1 + 2) → TangentSpace I x) (traceShiftEquiv k a)) =
      Fin.cons c (Fin.cons (b i) (Fin.cons (b j) r)) from traceShiftEquiv_comp c (b i) (b j) r,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    show (fun a => (Fin.cons (b i) (Fin.cons (b j) (Fin.cons c r)) :
        Fin (k + 2 + 1) → TangentSpace I x) (frontExtendEquiv (swap01 k) a)) =
      Fin.cons (b i) (Fin.cons c (Fin.cons (b j) r)) from
        cons_comp_frontExtend_swap01 (b i) (b j) c r, covStep_ricciSwapField_apply]
  have h3 : ricciSwapField g (k + 1) (covStep g k A) x
      (Fin.cons (b i) (Fin.cons c (Fin.cons (b j) r))) =
        iterCov g k A 3 x (Fin.cons (b i) (Fin.cons c (Fin.cons (b j) r))) -
          iterCov g k A 3 x (Fin.cons c (Fin.cons (b i) (Fin.cons (b j) r))) :=
    ricciSwapField_apply g (covStep g k A) x (b i) c (Fin.cons (b j) r)
  have e1 : iterCov g (k + 1) (covStep g k A) 2 = iterCov g k A 3 := rfl
  have e2 : covStep g (k + 2) (iterCov g k A 2) = iterCov g k A 3 := rfl
  rw [h3, e1, e2]
  ring

omit [T2Space M] in
theorem domDomCongr_product_apply {a b n : ℕ} (P : TF a) (A : TF b) (e : Fin (a + b) ≃ Fin n)
    (x : M) (u : Fin n → TangentSpace I x) :
    Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e (tensor0SFieldProduct (∞ : WithTop ℕ∞) P A) x u =
      P x (fun i => u (e (Fin.castAdd b i))) * A x (fun j => u (e (Fin.natAdd a j))) := by
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  rfl

end RicciFlow.Geometry.ThirdCommutator
