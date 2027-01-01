import IndexTheory.Tensor.TopFormSkewContraction
import IndexTheory.Geometry.VolumeCurvatureTensor
import DifferentialGeometry.Geometry.Curvature.MetricPairing

/-! # The unit-normal contraction identity for the actual volume-curvature tensor -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

private theorem fourForm_pair_swap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 4]→L[ℝ] ℝ) (a b c d : V) : A ![a,b,c,d] = A ![c,d,a,b] := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have h := A.map_perm ![a,b,c,d] σ
  have hv : ![a,b,c,d] ∘ σ = ![c,d,a,b] := by
    funext i
    fin_cases i <;> rfl
  change A (![a,b,c,d] ∘ σ) = σ.sign • A ![a,b,c,d] at h
  rw [hv] at h
  have hs : σ.sign = 1 := by
    simp only [σ,map_mul,Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),neg_mul_neg,one_mul]
  rw [hs,one_smul] at h
  exact h.symm

/-- For two vectors tangent to the orthogonal complement of a unit vector,
the actual volume-curvature contraction is minus twice the corresponding
volume of the curvature action on that unit vector. -/
theorem volumeCurvatureTensor_eq_normal_contraction
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (u a b X Y : TangentSpace I x) (hu : g.inner x u u = 1)
    (ha : g.inner x u a = 0) (hb : g.inner x u b = 0) :
    volumeCurvatureTensor g o x ![a,b,X,Y] =
      -2 * metricVolumeFormAt g o x ![u,riemannOp (LeviCivita g) x X Y u,a,b] := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  have h := ContinuousAlternatingMap.sum_skew_contraction_four
    (E := TangentSpace I x) o.dimension_eq (metricVolumeFormAt g o x) (g.inner x)
    e he (riemannOp (LeviCivita g) x X Y) (fun v w => by
      linarith [riemannOp_metric_skew g x X Y v w]) u a b hu ha hb
  rw [volumeCurvatureTensor_apply_orthonormal g o x e he]
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change metricVolumeFormAt g o x ![a,b,e i,e j] *
    metricRm04At g x (vec4 X Y (e j) (e i)) = _
  rw [DifferentialGeometry.PDE.RicciFlow.metricRm04At_inner,
    fourForm_pair_swap]
  rfl

end IndexTheory.AngularForm
