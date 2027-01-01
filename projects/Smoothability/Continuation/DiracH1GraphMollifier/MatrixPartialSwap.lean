import Continuation.DiracH1GraphMollifier.MatrixWeakDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Selected literal donor declarations. Exact fixed Git ranges, hashes,
accepted API reuse and source-only status are recorded in source-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.MatrixPartialSwap
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Two supplied first weak partials of the same actual L2 value satisfy
the mixed matrix-test swap, by integration by parts and symmetry of the
actual smooth matrix test's Hessian. -/
theorem integral_partial_matrix_weak_swap
    (i l : Fin d) (U Gi Gl : Lp V 2 (volume : Measure E))
    (hwi : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Gi x)) (fun x => L (U x)) Set.univ)
    (hwl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Gl x)) (fun x => L (U x)) Set.univ)
    {K : E → V →L[ℝ] W} (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) :
    (∫ x, (fderiv ℝ K x (EuclideanSpace.single l 1)) (Gi x)) =
      ∫ x, (fderiv ℝ K x (EuclideanSpace.single i 1)) (Gl x) := by
  have hdK : ContDiff ℝ ∞ (fderiv ℝ K) := hK.fderiv_right (by simp)
  have heval (x v w : E) :
      fderiv ℝ (fun y => fderiv ℝ K y v) x w = fderiv ℝ (fderiv ℝ K) x w v := by
    let A : (E →L[ℝ] (V →L[ℝ] W)) →L[ℝ] (V →L[ℝ] W) :=
      ContinuousLinearMap.apply ℝ (V →L[ℝ] W) v
    have h := (A.hasFDerivAt.comp x
      (hdK.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun T : E →L[ℝ] (V →L[ℝ] W) => T w) h
  have hswap (x : E) :
      fderiv ℝ (fun y => fderiv ℝ K y (EuclideanSpace.single l 1)) x
          (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y => fderiv ℝ K y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single l 1) := by
    rw [heval, heval]
    exact (hK.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  rw [MatrixWeakDerivative.integral_matrix_weak_partial i U Gi hwi
    (hdK.clm_apply contDiff_const) (hc.fderiv_apply ℝ (EuclideanSpace.single l 1)),
    MatrixWeakDerivative.integral_matrix_weak_partial l U Gl hwl
      (hdK.clm_apply contDiff_const) (hc.fderiv_apply ℝ (EuclideanSpace.single i 1))]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => congrArg (fun T : V →L[ℝ] W => T (U x)) (hswap x)

end IndexTheory.Index.MatrixPartialSwap
