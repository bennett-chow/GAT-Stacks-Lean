import Continuation.SignatureCovariantCommutator.Metric
import Continuation.SignatureScalarHessian.Comparison

/-! Symmetry of the original scalar Hessian from the actual Lie bracket and torsion. -/
noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

variable [BoundarylessManifold I M]

theorem abstractHessian_symm
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v w : TangentSpace I x) :
    abstractHessian (I := I) g f x v w = abstractHessian (I := I) g f x w v := by
  classical
  set V : Π x : M, TangentSpace I x := FiberBundle.extend E v with hV_def
  set W : Π x : M, TangentSpace I x := FiberBundle.extend E w with hW_def
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend ..
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
  have hVx : V x = v := by simp [V]
  have hWx : W x = w := by simp [W]
  have hf_cmd1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) 1
      (inTangentCoordinates I 𝓘(ℝ, ℝ) id f (mfderiv I 𝓘(ℝ, ℝ) f) x) x := by
    have := hf.mfderiv_const (m := 1) (le_refl _)
    simpa using this
  have hθ : MDiffAtCotangent (mvfderiv (I := I) f) x := by
    change MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b
        (mvfderiv (I := I) f b)) x
    rw [mdifferentiableAt_hom_bundle]
    refine ⟨mdifferentiableAt_id, ?_⟩
    have hcoord_mdiff : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] ℝ)
        (inTangentCoordinates I 𝓘(ℝ, ℝ) id f (mfderiv I 𝓘(ℝ, ℝ) f) x) x :=
      hf_cmd1.mdifferentiableAt (by norm_num)
    refine hcoord_mdiff.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      TangentBundle.continuousLinearMapAt_model_space,
      mvfderiv, id_eq]
    rfl
  have hpair_v :=
    cotangentCov_dualPairing (LeviCivita (I := I) g) hθ hW v
  have hpair_w :=
    cotangentCov_dualPairing (LeviCivita (I := I) g) hθ hV w
  have hH_v : abstractHessian (I := I) g f x v w =
      mvfderiv (I := I) (fun b => mvfderiv (I := I) f b (W b)) x v -
        mvfderiv (I := I) f x ((LeviCivita (I := I) g).toFun W x v) := by
    change ((cotangentCov (LeviCivita (I := I) g)).toFun
      (mvfderiv (I := I) f) x v) w = _
    rw [show w = W x from hWx.symm]
    have := hpair_v
    linarith [this]
  have hH_w : abstractHessian (I := I) g f x w v =
      mvfderiv (I := I) (fun b => mvfderiv (I := I) f b (V b)) x w -
        mvfderiv (I := I) f x ((LeviCivita (I := I) g).toFun V x w) := by
    change ((cotangentCov (LeviCivita (I := I) g)).toFun
      (mvfderiv (I := I) f) x w) v = _
    rw [show v = V x from hVx.symm]
    have := hpair_w
    linarith [this]
  rw [hH_v, hH_w]
  have hx_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    (I.isInteriorPoint_iff (x := x)).mp BoundarylessManifold.isInteriorPoint
  have hfound :
      mvfderiv (I := I) f x (VectorField.mlieBracket I V W x) =
        mvfderiv (I := I) (fun b => mvfderiv (I := I) f b (W b)) x (V x) -
          mvfderiv (I := I) (fun b => mvfderiv (I := I) f b (V b)) x (W x) :=
    DifferentialGeometry.Geometry.Connection.mvfderiv_apply_mlieBracket hV hW hf hx_int
  have htor : (LeviCivita (I := I) g).torsion = 0 :=
    LeviCivita_torsion_eq_zero (I := I) g
  have hbr :
      (LeviCivita (I := I) g).toFun W x (V x) -
        (LeviCivita (I := I) g).toFun V x (W x) =
      VectorField.mlieBracket I V W x :=
    (CovariantDerivative.torsion_eq_zero_iff
      (cov := LeviCivita (I := I) g)).mp htor hV hW
  rw [hVx, hWx] at hfound
  rw [hVx, hWx] at hbr
  have hcov_diff :
      mvfderiv (I := I) f x ((LeviCivita (I := I) g).toFun W x v) -
        mvfderiv (I := I) f x ((LeviCivita (I := I) g).toFun V x w) =
      mvfderiv (I := I) f x (VectorField.mlieBracket I V W x) := by
    rw [← map_sub]
    rw [hbr]
  linarith [hfound, hcov_diff]

end Connection
end Geometry
end DifferentialGeometry
