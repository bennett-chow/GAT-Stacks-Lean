import IndexTheory.Connection.ExteriorDerivativeCovariant
import IndexTheory.Connection.AlternatingCovariantDerivative
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.SlotPermutation
import Mathlib.GroupTheory.Perm.Fin

/-! # Covariant differentiation of the exterior derivative in every degree -/
noncomputable section
set_option autoImplicit false
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.DifferentialForm
open Bundle
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

omit [T2Space M] [BoundarylessManifold I M] in
private theorem tensorField_sum_apply {s : ℕ} {ι : Type*}
    (t : Finset ι) (f : ι → Tensor0SField (I := I) (M := M) (n := ∞) s)
    (x : M) (v : Fin s → TangentSpace I x) :
    (∑ i ∈ t, f i) x v = ∑ i ∈ t, f i x v := by
  let ev : Tensor0SField (I := I) (M := M) (n := ∞) s →ₗ[ℝ] ℝ :=
    { toFun := fun T => T x v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact _root_.map_sum ev f t

/-- Tensor realization of exterior differentiation as the finite alternating
sum of the actual induced covariant derivative. -/
theorem exteriorDerivative_toMultilinearSection {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (exteriorDerivative α) =
      ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) •
        Tensor0SField.domDomCongr ∞ i.cycleRange.symm
          (metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
            (E := (TangentSpace I : M → Type _)) α)) := by
  apply DFunLike.ext
  intro x
  ext v
  change exteriorDerivative α x v = _
  rw [exteriorDerivative_eq_leviCivita g]
  change _ = (∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) •
    Tensor0SField.domDomCongr ∞ i.cycleRange.symm
      (metricNabla0S g (AlternatingSection.toMultilinearSection α))) x v
  rw [tensorField_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℝ) ^ (i : ℕ) * _ = (-1 : ℝ) ^ (i : ℕ) *
    (metricNabla0S g (AlternatingSection.toMultilinearSection α)) x (v ∘ i.cycleRange.symm)
  rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm]
  change _ = (-1 : ℝ) ^ (i : ℕ) *
    totalNabla0SFun k (LeviCivita g) _ x (Fin.cons (v i) (i.removeNth v))
  rw [totalNabla0SFun_toMultilinearSection_apply]

omit [BoundarylessManifold I M] in
private theorem metricNabla_sum {s : ℕ} (g : SmoothRiemannianMetric I M)
    {ι : Type*} (t : Finset ι)
    (f : ι → Tensor0SField (I := I) (M := M) (n := ∞) s) :
    metricNabla0S g (∑ i ∈ t, f i) = ∑ i ∈ t, metricNabla0S g (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := metricNabla0S_smul g 0
      (0 : Tensor0SField (I := I) (M := M) (n := ∞) s)
    simpa only [zero_smul] using h
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, metricNabla0S_add, ih]

/-- Differentiating the all-degree covariant formula preserves the same
alternation of tensor slots. -/
theorem exteriorDerivative_covariantDerivative {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k)
    (x : M) (X : TangentSpace I x) (v : Fin (k + 1) → TangentSpace I x) :
    (LeviCivita g).alternating (k + 1) (fun y => exteriorDerivative α y) x X v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        metricNabla0S g (metricNabla0S g
          (AlternatingSection.toMultilinearSection (IB := I) (F := E)
            (E := (TangentSpace I : M → Type _)) α)) x
          (Fin.cons X (Fin.cons (v i) (i.removeNth v))) := by
  rw [← totalNabla0SFun_toMultilinearSection_apply (LeviCivita g)
    (exteriorDerivative α) x X v]
  change metricNabla0S g (AlternatingSection.toMultilinearSection
    (IB := I) (F := E) (E := (TangentSpace I : M → Type _))
    (exteriorDerivative α)) x (Fin.cons X v) = _
  rw [exteriorDerivative_toMultilinearSection g]
  erw [metricNabla_sum]
  rw [tensorField_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  erw [metricNabla0S_smul]
  change (-1 : ℝ) ^ (i : ℕ) * _ = (-1 : ℝ) ^ (i : ℕ) * _
  congr 1
  change totalNabla0SFun (k + 1) (metricCov g)
    (Tensor0SField.domDomCongr ∞ i.cycleRange.symm
      (metricNabla0S g (AlternatingSection.toMultilinearSection α))) x (Fin.cons X v) = _
  rw [totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  simp only [cons_apply_frontExtendEquiv]
  rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm]
  rfl

end DifferentialGeometry.DifferentialForm
