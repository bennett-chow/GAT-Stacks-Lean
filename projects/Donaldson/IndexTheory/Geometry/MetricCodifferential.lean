import IndexTheory.Connection.AlternatingCovariantDerivative
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! # The codifferential in every degree

The smooth codifferential is negative contraction of the Levi-Civita derivative.
This construction uses neither orientation nor compactness and also applies in dimension zero.
-/
set_option autoImplicit false

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private def formTraceTensor (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) :
    Tensor0SField (I := I) (M := M) (n := ∞) k :=
  metricTraceFirstTwoField g (metricNabla0S g
    (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α))

private theorem formTraceTensor_alternating (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) (x : M)
    (v : Fin k → TangentSpace I x) (i j : Fin k) (hv : v i = v j) (hij : i ≠ j) :
    formTraceTensor g α x v = 0 := by
  unfold formTraceTensor
  change Tensor0SSpace.eval _ v = 0
  erw [metricTraceFirstTwoField_eq_sum]
  unfold metricTrace0S2InBasis
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  suffices h : metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x
      (metricTraceInput (I := I)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x a)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x b) v) = 0 by
    rw [h, mul_zero]
  change totalNabla0SFun (k + 1) (LeviCivita g) _ x (Fin.cons _ (Fin.cons _ v)) = 0
  rw [totalNabla0SFun_toMultilinearSection_apply]
  apply ContinuousAlternatingMap.map_eq_zero_of_eq _ _ (i := i.succ) (j := j.succ)
  · simpa only [Fin.cons_succ] using hv
  · exact fun h => hij (Fin.succ_inj.mp h)

private def formTraceAt (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) (x : M) :
    TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
  ⟨formTraceTensor g α x, formTraceTensor_alternating g α x⟩

private theorem formTraceAt_eq_alternatization (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) (x : M) :
    formTraceAt g α x = ContinuousMultilinearMap.alternatizationCLM (formTraceTensor g α x) :=
  (ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap
    (formTraceAt g α x)).symm

private def formTrace (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) : DifferentialForm I M k :=
  ⟨formTraceAt g α, by
    have he : formTraceAt g α = fun x =>
        ContinuousMultilinearMap.alternatizationCLM (formTraceTensor g α x) :=
      funext (formTraceAt_eq_alternatization g α)
    rw [he]
    exact (formTraceTensor g α).contMDiff.multilinear_bundle_alternatization⟩

private theorem formTrace_add (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α β : DifferentialForm I M (k + 1)) :
    formTrace g (α + β) = formTrace g α + formTrace g β := by
  have h : AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (α + β) =
      AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α +
      AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) β := rfl
  ext x v
  change formTraceTensor g (α + β) x v = formTraceTensor g α x v + formTraceTensor g β x v
  simp only [formTraceTensor, h]
  erw [metricNabla0S_add, metricTraceFirstTwoField_add]
  rfl

private theorem formTrace_smul (g : SmoothRiemannianMetric I M) {k : ℕ}
    (c : ℝ) (α : DifferentialForm I M (k + 1)) :
    formTrace g (c • α) = c • formTrace g α := by
  have h : AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (c • α) =
      c • AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α := rfl
  ext x v
  change formTraceTensor g (c • α) x v = c • formTraceTensor g α x v
  simp only [formTraceTensor, h]
  erw [metricNabla0S_smul, metricTraceFirstTwoField_smul]
  rfl

/-- The metric codifferential `Ω^(k+1) → Ω^k`, with exterior-power normalization.
It is the negative Levi-Civita trace, without an orientation choice. -/
def metricCodifferential (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M (k + 1) →ₗ[ℝ] DifferentialForm I M k :=
  -{ toFun := formTrace g
     map_add' := formTrace_add g
     map_smul' := fun c α => formTrace_smul g c α }

/-- Intrinsic evaluation of the codifferential by covariant contraction. -/
theorem metricCodifferential_apply (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1)) (x : M) (v : Fin k → TangentSpace I x) :
    metricCodifferential g k α x v =
      -metricTraceFirstTwo0SAt g (totalNabla0SFun (k + 1) (LeviCivita g)
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α) x) v := by
  dsimp only [metricCodifferential, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul]
  change -(formTraceTensor g α x v) = _
  unfold formTraceTensor
  erw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  rfl

/-- In any orthonormal basis, the codifferential contracts the derivative direction
with the first form slot. No orientation condition is imposed on the basis. -/
theorem metricCodifferential_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1)) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin k → TangentSpace I x) :
    metricCodifferential g k α x v =
      -∑ i, (LeviCivita g).alternating (k + 1) (fun y => α y) x (b i) (Fin.cons (b i) v) := by
  rw [metricCodifferential_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hON)]
  congr 1
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  exact totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x (b i) (Fin.cons (b i) v)

/-- Tensor realization of the codifferential is the actual negative contraction
of the covariant derivative. -/
theorem metricCodifferential_toMultilinearSection
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M (k + 1)) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricCodifferential g k α) =
      (-1 : ℝ) • metricTraceFirstTwoField g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) := by
  apply DFunLike.ext
  intro x
  ext v
  change (metricCodifferential g k α x) v = (-1 : ℝ) * (formTraceTensor g α x v)
  dsimp only [metricCodifferential, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul]
  rfl


end IndexTheory
