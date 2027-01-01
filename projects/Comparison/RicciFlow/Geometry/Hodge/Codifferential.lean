/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Defs
import DifferentialGeometry.Tensor.Alternating.Section
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating
import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

/-!
# The geometric codifferential on smooth differential forms

The operator is minus the metric contraction of the derivative direction with the
first alternating slot. Smoothness uses the existing smooth tensor trace. The
pointwise contraction formula proves that this trace is already alternating; the
normalized alternatization used to bundle it introduces no factorial factor.
-/

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Bundle

namespace DifferentialGeometry.DifferentialForm


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- The actual total covariant derivative of an alternating form, regarded only
as a covariant tensor. Its leading slot is the derivative direction. -/
def covariantTensor (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivativeLocally ∞) {k : ℕ}
    (α : DifferentialForm I M k) : Tensor0SField (I := I) (M := M) ∞ (k + 1) :=
  totalNabla0S k cov (AlternatingSection.toMultilinearSection α)
    (totalNabla0S_regularity k cov hcov (AlternatingSection.toMultilinearSection α))

/-- The tensor realization is the genuine induced alternating connection,
with the derivative direction kept separate from the alternating arguments. -/
theorem covariantTensor_apply_cons
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivativeLocally ∞) {k : ℕ}
    (α : DifferentialForm I M k) (x : M) (X : TangentSpace I x)
    (v : Fin k → TangentSpace I x) :
    covariantTensor cov hcov α x (Fin.cons X v) = cov.alternating k α x X v := by
  obtain ⟨Xs, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  choose Y hY using fun i : Fin k => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v i)
  have hv : (fun i => Y i x) = v := funext hY
  rw [← hX, ← hv]
  change totalNabla0SFun k cov (AlternatingSection.toMultilinearSection α) x _ = _
  calc
    _ = nabla0SFun k cov Xs
        (AlternatingSection.toMultilinearSection (IB := I) (B := M)
          (E := TangentSpace I) α) x (fun i => Y i x) :=
      totalNabla0SFun_apply_section k cov Xs _ x _
    _ = _ := (nabla0SFun_eval_smooth_slots cov Xs Y _ x).trans
      (CovariantDerivative.alternating_apply_of_mdifferentiableAt cov k
        (fun i y => Y i y) α.mdifferentiableAt
        (fun i => (Y i).mdifferentiableAt) (Xs x)).symm


/-- Metric contraction of an actual covariant derivative in any basis with a
certified inverse metric, expressed as a continuous alternating map. -/
theorem metricTrace_covariantTensor_eq
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivativeLocally ∞) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (TangentSpace I x)) (gInv : ι → ι → ℝ)
    (hinv : MetricInverseInBasis g x e gInv) :
    metricTraceFirstTwoField g (covariantTensor cov hcov α) x =
      (∑ i, ∑ j, gInv i j • (cov.alternating (k + 1) α x (e i)).curryLeft (e j)
        ).toContinuousMultilinearMap := by
  apply ContinuousMultilinearMap.ext
  intro v
  have ht := metricTraceFirstTwoField_apply g (covariantTensor cov hcov α) x
  have ht' := congrArg (fun T : Tensor0SSpace k I x => T v) ht
  refine ht'.trans ((metricTraceFirstTwo0STensor_apply g _ v).trans
    ((metricTraceFirstTwo0SAt_eq_sum_basis g e gInv hinv _ v).trans ?_))
  change (∑ i, ∑ j, gInv i j * covariantTensor cov hcov α x
    (Fin.cons (e i) (Fin.cons (e j) v))) = _
  simp only [covariantTensor_apply_cons, ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  rfl

/-- Minus the metric contraction of the actual induced covariant derivative.
For the Levi-Civita connection this is the usual codifferential. -/
def codifferentialOfConnection (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivativeLocally ∞) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) : DifferentialForm I M k :=
  -MultilinearSection.alternatization
    (metricTraceFirstTwoField g (covariantTensor cov hcov α))

/-- Coordinate formula with the inverse metric. No factorial coefficient occurs. -/
theorem codifferentialOfConnection_apply_basis
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivativeLocally ∞) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (TangentSpace I x)) (gInv : ι → ι → ℝ)
    (hinv : MetricInverseInBasis g x e gInv) :
    codifferentialOfConnection g cov hcov α x =
      -(∑ i, ∑ j, gInv i j • (cov.alternating (k + 1) α x (e i)).curryLeft (e j)) := by
  unfold codifferentialOfConnection
  rw [DifferentialForm.neg_apply]
  have h := metricTrace_covariantTensor_eq g cov hcov α e gInv hinv
  exact (neg_one_smul ℝ _).trans (congrArg Neg.neg
    ((congrArg ContinuousMultilinearMap.alternatizationCLM h).trans
      (ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap _)))


/-- In an orthonormal basis, the codifferential is minus the diagonal contraction. -/
theorem codifferentialOfConnection_apply_orthonormal
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivativeLocally ∞) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    codifferentialOfConnection g cov hcov α x =
      -(∑ i, (cov.alternating (k + 1) α x (e i)).curryLeft (e i)) := by
  rw [codifferentialOfConnection_apply_basis g cov hcov α e _
    (metricInverseInBasis_of_orthonormal g e he)]
  simp [identityInvMetric, diagonalInvMetric]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual smooth geometric codifferential, formed from the Levi-Civita
connection of the supplied Riemannian metric. -/
def codifferential (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) : DifferentialForm I M k :=
  codifferentialOfConnection g (leviCivitaConnectionOfMetric g)
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) α

/-- The frame formula for the actual Levi-Civita codifferential. -/
theorem codifferential_apply_orthonormal
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    codifferential g α x =
      -(∑ i, ((leviCivitaConnectionOfMetric g).alternating (k + 1) α x (e i)).curryLeft
        (e i)) :=
  codifferentialOfConnection_apply_orthonormal g _ _ α e he

/-- Linearity of the actual geometric codifferential in the form. -/
theorem codifferential_add (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α β : DifferentialForm I M (k + 1)) :
    codifferential g (α + β) = codifferential g α + codifferential g β := by
  classical
  apply ContMDiffSection.ext
  intro x
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  rw [DifferentialForm.add_apply, codifferential_apply_orthonormal g (α + β) e he,
    codifferential_apply_orthonormal g α e he, codifferential_apply_orthonormal g β e he]
  let D := (leviCivitaConnectionOfMetric g).alternating (k + 1)
  have hadd := D.isCovariantDerivativeOnUniv.add
    α.mdifferentiableAt β.mdifferentiableAt (Set.mem_univ x)
  have hadd' : (leviCivitaConnectionOfMetric g).alternating (k + 1)
      (α + β : DifferentialForm I M (k + 1)) x =
      (leviCivitaConnectionOfMetric g).alternating (k + 1) α x +
        (leviCivitaConnectionOfMetric g).alternating (k + 1) β x := hadd
  rw [hadd']
  simp only [_root_.add_apply, ContinuousAlternatingMap.curryLeft_add,
    Finset.sum_add_distrib, neg_add]

/-- Constant scalar linearity of the actual geometric codifferential. -/
theorem codifferential_smul (g : SmoothRiemannianMetric I M) {k : ℕ}
    (c : ℝ) (α : DifferentialForm I M (k + 1)) :
    codifferential g (c • α) = c • codifferential g α := by
  classical
  apply ContMDiffSection.ext
  intro x
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  rw [DifferentialForm.smul_apply, codifferential_apply_orthonormal g (c • α) e he,
    codifferential_apply_orthonormal g α e he]
  let D := (leviCivitaConnectionOfMetric g).alternating (k + 1)
  have hsmul := D.isCovariantDerivativeOnUniv.smul_const
    c α.mdifferentiableAt (Set.mem_univ x)
  have hsmul' : (leviCivitaConnectionOfMetric g).alternating (k + 1)
      (c • α : DifferentialForm I M (k + 1)) x =
      c • (leviCivitaConnectionOfMetric g).alternating (k + 1) α x := hsmul
  rw [hsmul']
  simp only [_root_.smul_apply, ContinuousAlternatingMap.curryLeft_smul,
    Finset.smul_sum, smul_neg]

/-- The actual codifferential as a linear map between adjacent form degrees. -/
def codifferentialLinear (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M (k + 1) →ₗ[ℝ] DifferentialForm I M k where
  toFun := codifferential g
  map_add' := codifferential_add g
  map_smul' := codifferential_smul g

@[simp]
theorem codifferentialLinear_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) : codifferentialLinear g k α = codifferential g α := rfl

end DifferentialGeometry.DifferentialForm
