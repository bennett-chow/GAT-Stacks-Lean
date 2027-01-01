import FreeSlots
import IndexTheory.Geometry.VolumeCurvatureNormalContraction
import IndexTheory.Tensor.TopFormTrace

/-! A single frame sum for each trace. We use the metric g throughout,
even when the Banach space model carries a different norm. -/
set_option maxHeartbeats 2800000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
variable {d : ℕ}

section
variable {V : Type*}

theorem fill_left (v : Fin d → V) (l : ℕ) (h : l+1 < d) (z w : V) :
    Function.update (Function.update v ⟨l+1,h⟩ w) ⟨l,by omega⟩ z =
      fillPair v l z w := by
  funext i
  simp [Function.update,Fin.ext_iff,fillPair]

theorem fill_right (v : Fin d → V) (l : ℕ) (h : l+1 < d) (z w : V) :
    Function.update (Function.update v ⟨l,by omega⟩ z) ⟨l+1,h⟩ w =
      fillPair v l z w := by
  rw [Function.update_comm (by simp),fill_left]

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Metric completeness in coordinates. -/
theorem frame_sum (B : V →L[ℝ] V →L[ℝ] ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (L : V →L[ℝ] ℝ) (v : V) : (∑ i, B v (e i) * L (e i)) = L v := by
  have hc (j : ι) : B v (e j) = e.repr v j := by
    have h := congrArg (B.flip (e j)) (e.sum_repr v)
    simpa only [map_sum,map_smul,ContinuousLinearMap.flip_apply,he,smul_eq_mul,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h.symm
  simpa only [hc,map_sum,map_smul,smul_eq_mul] using congrArg L (e.sum_repr v)

theorem contract_pair (A : ContinuousMultilinearMap ℝ (fun _ : Fin d => V) ℝ)
    (B : V →L[ℝ] V →L[ℝ] ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (v : Fin d → V) (l : ℕ) (h : l+1 < d) (w z : V) :
    (∑ i, A (fillPair v l (e i) w) * B z (e i)) = A (fillPair v l z w) := by
  have hh := frame_sum B e he (A.toContinuousLinearMap
    (Function.update v ⟨l+1,h⟩ w) ⟨l,by omega⟩) z
  simpa only [ContinuousMultilinearMap.toContinuousLinearMap_apply,fill_left,mul_comm] using hh
end
variable [NeZero d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem single_trace [I.Boundaryless] (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (s k : ℕ) (h : s+2*k+1 < d) (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : Fin d → TangentSpace I x) :
    pairedVolume g o s (k+1) x v =
      ∑ j, pairedVolume g o s k x (fillPair v (s+2*k)
        (riemannOp (LeviCivita g) x (v ⟨s+2*k,by omega⟩) (v ⟨s+2*k+1,h⟩) (e j)) (e j)) := by
  rw [pairedVolume,dite_eq_left h,insertCurvature_apply g _ h _ x e he]
  apply Finset.sum_congr rfl
  intro j _
  simp only [DifferentialGeometry.PDE.RicciFlow.metricRm04At_inner]
  exact contract_pair (pairedVolume g o s k x) (g.inner x) e he v (s+2*k) h (e j) _
end IndexTheory.EvenRank
