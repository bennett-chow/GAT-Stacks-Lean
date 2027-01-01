/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor
import DifferentialGeometry.Geometry.Connection.Laplacian.Map
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.InverseMetric
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCompatibleTimeDerivative

/-! # Native rough Laplacian of an exact one-form

The positive Ricci slot follows the native gradient commutator.
Reference: Chow–Chow, GSM245, chow-lecture11.tex,
`eq: Laplace d commutator` and `Laplace Nabla Commutator`.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

namespace DifferentialGeometry.Geometry.Operator

private theorem sharp_multilinear_c1
    (g : SmoothRiemannianMetric I M)
    (β : ∀ z, Bundle.continuousMultilinearMap ℝ 1 E (TangentSpace I) z)
    (hβ : ContMDiff I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ)) 1
      (fun z => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) z (β z)))
    (x : M) (X : TangentSpace I x) :
    LeviCivita g (fun z => inverseMetricSharpFib g z (β z)) x X =
      inverseMetricSharpFib g x ((LeviCivita g).multilinear 1 β x X) := by
  have hsharp : ContMDiff I (I.prod 𝓘(ℝ, E)) 1
      (fun z => TotalSpace.mk' E z (inverseMetricSharpFib g z (β z))) :=
    ((inverseMetricSharpField_contMDiff g).of_le (by simp)).clm_bundle_apply hβ
  have hsharpAt := (hsharp x).mdifferentiableAt one_ne_zero
  have hflat : metricFlat g (fun z => inverseMetricSharpFib g z (β z)) =
      (fun z => cotangentToCLM (I := I) (β z)) := by
    funext z
    exact metricFlat_inverseMetricSharpField_eq g β z
  have hcot := metricFlat_mdiff g hsharpAt
  rw [hflat] at hcot
  have hconn : ((LeviCivita g).multilinear 1 β x X : Tensor0SSpace 1 I x) =
      dualToCotangent (I := I)
        ((cotangentCov (LeviCivita g)) (fun z => cotangentToCLM (I := I) (β z)) x X) := by
    apply tensor0SSpace_ext 1 x
    intro v
    have hv : v = fun _ : Fin 1 => v 0 := by
      funext i
      exact congrArg v (Subsingleton.elim _ _)
    rw [hv, dualToCotangent_apply]
    let w := v 0
    obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
    change ((LeviCivita g).multilinear 1 β x X) (fun _ : Fin 1 => w) =
      ((cotangentCov (LeviCivita g)) (fun z => cotangentToCLM (I := I) (β z)) x X) w
    rw [← hY]
    have hm : (LeviCivita g).multilinear 1 β x X (fun _ => Y x) =
        mvfderiv (I := I) (fun z => β z (fun _ => Y z)) x X -
          β x (fun _ => LeviCivita g Y x X) := by
      have hup : Function.update (fun _ : Fin 1 => Y x) 0 (LeviCivita g Y x X) =
          (fun _ : Fin 1 => LeviCivita g Y x X) := by
        funext i
        fin_cases i
        simp
      simpa only [Fin.sum_univ_one, hup] using
        CovariantDerivative.multilinear_apply (LeviCivita g) 1
        (fun _ z => Y z) ((hβ x).mdifferentiableAt one_ne_zero)
        (fun _ => Y.mdifferentiableAt) X
    have hp : mvfderiv (I := I) (fun z => β z (fun _ => Y z)) x X =
        ((cotangentCov (LeviCivita g))
          (fun z => cotangentToCLM (I := I) (β z)) x X) (Y x) +
            β x (fun _ => LeviCivita g Y x X) :=
      cotangentCov_dualPairing (LeviCivita g) hcot Y.mdifferentiableAt X
    exact hm.trans (by rw [hp]; exact add_sub_cancel_right _ _)
  rw [inverseMetricSharpField_covGrad_eq_zero g β hsharpAt X, ← hconn]

/-- The native rough Laplacian of `df` is `d Δf` plus the positive Ricci slot. -/
theorem roughLap0SField_duSec
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    roughLap0SField (I := I) g (duSec (I := I) f hf) x =
      differential1FormFun (I := I) (laplacian (LeviCivita g) g f) x +
        ricciTimeCorrection g (differential1FormFun (I := I) f x) := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have htang : Module.finrank ℝ (TangentSpace I x) = 0 := hdim
    let : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp htang
    have hz (α : Tensor0SSpace 1 I x) : α = 0 := by
      apply tensor0SSpace_ext 1 x
      intro v
      exact α.toMultilinearMap.map_coord_zero 0 (Subsingleton.elim _ _)
    exact (hz _).trans (hz _).symm
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hgrad : (fun z => inverseMetricSharpFib g z ((duSec f hf) z)) =
      (fun z => gradFun g f z) := by
    funext z
    rw [duSec_apply, inverseMetricSharpFib_apply, differential1FormFun,
      cotangentToDualLinear_apply, cotangentToDual_dualToCotangent]
    rfl
  have hmap := CovariantDerivative.rawBundleConnLap_map
    ((LeviCivita g).multilinear 1) (inferInstance) (LeviCivita g)
    (fun z => (inverseMetricSharpFib g z).toLinearMap)
    (sharp_multilinear_c1 g) g (fun z => (duSec f hf) z)
    ((duSec f hf).contMDiff.of_le (by simp)) x
  change rawBundleConnLap g (LeviCivita g)
      (fun z => inverseMetricSharpFib g z ((duSec f hf) z)) x = _ at hmap
  rw [hgrad] at hmap
  have hlap : laplacian (LeviCivita g) g f = ΔG g ⟨f, hf⟩ := by
    funext z
    exact laplacian_levi_eq g hf z
  rw [← rawBundleConnLap_multilinear_eq_roughLap0SField g (duSec f hf) x]
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  have hpaired := congrArg (fun Z : TangentSpace I x => g.inner x Z w) hmap
  have hraw : cotangentToDualLinear (I := I)
      (rawBundleConnLap g ((LeviCivita g).multilinear 1) (fun z => (duSec f hf) z) x :
        Tensor0SSpace 1 I x) w =
      g.inner x (connLaplacianVector g (fun z => gradFun g f z) x) w :=
    (inverseMetricSharpFib_inner g x _ w).symm.trans hpaired.symm
  exact hraw.trans (by
    rw [heartOfBochnerInner_holds g hf x w]
    change _ = differential1FormFun (I := I) (laplacian (LeviCivita g) g f) x
      (fun _ : Fin 1 => w) + ricciTimeCorrection g (differential1FormFun (I := I) f x)
        (fun _ : Fin 1 => w)
    rw [hlap,
      differential1FormFun_apply_eq_inner_gradientFun g, ricciTimeCorrection_apply]
    simp only [Fin.sum_univ_one]
    rw [show Function.update (fun _ : Fin 1 => w) 0 (ricciSharp g x w) =
        (fun _ : Fin 1 => ricciSharp g x w) by funext i; fin_cases i; simp]
    rw [differential1FormFun_apply_eq_inner_gradientFun g, inner_ricciSharp,
      inner_ricciSharp_right]
    change g.inner x (gradFun g (ΔG g ⟨f, hf⟩) x) w +
        ricciTensor g x (gradFun g f x) w =
      g.inner x (gradFun g (ΔG g ⟨f, hf⟩) x) w + ricciTensor g x w (gradFun g f x)
    rw [ricciTensor_symm g x (gradFun g f x) w])

end DifferentialGeometry.Geometry.Operator
