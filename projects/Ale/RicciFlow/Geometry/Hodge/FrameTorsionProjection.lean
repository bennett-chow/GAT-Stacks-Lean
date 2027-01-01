/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTensorProjectionNorm
import RicciFlow.Geometry.Hodge.FrameTorsionForms
import RicciFlow.Geometry.Connection.TorsionGaugeEstimate

/-! # The actual torsion tensor and its mean projection

The exterior derivatives of the metric coframe reconstruct the actual
connection torsion when the frame is parallel. Thus the genuine scalar
Hilbert projections supply the tensor mean, with sharp ordered norm bounds.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0)

include hframe horth hD

/-- The actual smooth tensor synthesized from d of the metric coframe is
exactly the connection torsion, including in dimension zero. -/
theorem frameTensor_torsionForm (x : M) :
    frameTensor X (frameTorsionForm g X) x = D.torsion x := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (i : ι) : b i = X i x := IsLocalFrameOn.toBasisAt_coe ..
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro j
  change frameTensor X (frameTorsionForm g X) x (b i) (b j) = D.torsion x (b i) (b j)
  rw [hb, hb, frameTensor_apply]
  have hc (a : ι) : frameTorsionForm g X a x ![X i x, X j x] =
      g.inner x (D.torsion x (X i x) (X j x)) (X a x) := by
    have he : (fun z : Fin 2 => X (![i, j] z) x) = ![X i x, X j x] := by
      ext z
      fin_cases z <;> rfl
    simpa only [formCoefficient_apply, he] using
      frameTorsionForm_apply_parallel g X horth D hD a i j x
  simp only [hc]
  exact sum_inner_smul_eq g X hframe horth x _

variable [CompactSpace M]

/-- The genuine tensor mean of the actual torsion has ordered coefficient
norm at most the supremum bound of the original torsion norm. -/
theorem orderedBilinearNorm_torsionMeanProjection_le {t : ℝ}
    (ht : ∀ x, orderedTorsionNorm g D X x ≤ t) (x : M) :
    orderedBilinearNorm (g.inner x) (fun i => X i x)
      (frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x) ≤ t := by
  apply orderedBilinearNorm_frameTensorMeanProjection_le g X hframe horth
  intro y
  rw [frameTensor_torsionForm g D X hframe horth hD]
  exact ht y

/-- The actual torsion minus its genuine tensor mean has ordered norm
at most twice the supplied global torsion bound. -/
theorem orderedBilinearNorm_torsionMeanComplement_le {t : ℝ}
    (ht : ∀ x, orderedTorsionNorm g D X x ≤ t) (x : M) :
    orderedBilinearNorm (g.inner x) (fun i => X i x)
      (D.torsion x - frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x)
        ≤ 2 * t := by
  rw [← frameTensor_torsionForm g D X hframe horth hD]
  apply orderedBilinearNorm_frameTensorMeanComplement_le g X hframe horth
  intro y
  rw [frameTensor_torsionForm g D X hframe horth hD]
  exact ht y

end DifferentialGeometry.Geometry.Hodge.Frame
