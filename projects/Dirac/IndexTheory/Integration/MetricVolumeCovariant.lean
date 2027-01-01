import IndexTheory.Connection.CovariantTensorCoordinates
import IndexTheory.Integration.MetricVolumeParallel
import DifferentialGeometry.Tensor.Alternating.Section
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Basic
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve

noncomputable section

open Bundle Manifold Module Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [Nontrivial E]

/-- The canonical oriented metric volume is parallel for the actual
Levi–Civita connection, expressed using the canonical tensor derivative. -/
theorem metricVolumeForm_totalNabla_eq_zero {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M) :
    totalNabla0SFun n (LeviCivita g)
      (AlternatingSection.toMultilinearSection (metricVolumeForm g o)) x = 0 := by
  classical
  let T : Tensor0SField (I := I) (M := M) (n := ∞) n :=
    AlternatingSection.toMultilinearSection (metricVolumeForm g o)
  let A : E → E [⋀^Fin n]→L[ℝ] ℝ := fun y =>
    (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace I)
        ℝ (Bundle.Trivial M ℝ)) x
        ⟨(extChartAt I x).symm y, metricVolumeForm g o ((extChartAt I x).symm y)⟩).2
  let L : (E [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  let F := tensor0SModelInChart n x (fun y => T y)
  let z := extChartAt I x x
  have hF : F = L ∘ A := by
    funext y
    apply ContinuousMultilinearMap.ext
    intro v
    change tensor0SModelAt n x ((extChartAt I x).symm y)
      (T ((extChartAt I x).symm y)) v = L (A y) v
    rw [tensor0SModelAt_apply]
    change metricVolumeForm g o ((extChartAt I x).symm y)
      (fun i => (trivializationAt E (TangentSpace I) x).symmL ℝ
        ((extChartAt I x).symm y) (v i)) = A y v
    dsimp only [A]
    rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
    rfl
  have hA : DifferentiableAt ℝ A z :=
    ((DifferentialForm.localRep_contDiffOn (metricVolumeForm g o) x).contDiffAt
      ((isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target x))).differentiableAt (by simp)
  have hdF : fderiv ℝ F z = L.comp (fderiv ℝ A z) := by
    rw [hF]
    exact (L.hasFDerivAt.comp z hA.hasFDerivAt).fderiv
  apply ContinuousMultilinearMap.ext
  intro w
  let X := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x (w 0)
  let slots : Fin n → E := fun i =>
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x (w i.succ)
  have h := tensor0SModelInChart_fderiv_leviCivita g T x X slots
  have hX : tangentConstInChart x X x = w 0 :=
    tangentConstInChart_self_continuousLinearMapAt x (w 0)
  have hslots : (fun i => tangentConstInChart x (slots i) x) = Fin.tail w := by
    funext i
    exact tangentConstInChart_self_continuousLinearMapAt x (w i.succ)
  rw [hX, hslots, Fin.cons_self_tail] at h
  change fderiv ℝ F z X slots = totalNabla0SFun n (LeviCivita g) T x w +
    ∑ i, F z (Function.update slots i (chartChristoffelContraction g x X (slots i) z)) at h
  rw [hdF, hF] at h
  change fderiv ℝ A z X slots = totalNabla0SFun n (LeviCivita g) T x w +
    ∑ i, A z (Function.update slots i (chartChristoffelContraction g x X (slots i) z)) at h
  have hp := metricVolumeForm_localRep_fderiv g o x X slots
  change fderiv ℝ A z X slots =
    ∑ i, A z (Function.update slots i (chartChristoffelContraction g x X (slots i) z)) at hp
  rw [hp] at h
  change totalNabla0SFun n (LeviCivita g) T x w = 0
  linarith

end IndexTheory
