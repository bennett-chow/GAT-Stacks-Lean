/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.VectorDrift

/-! # The weighted Laplacian of a metric pairing of two smooth tangent fields

The proof differentiates the metric pairing twice using the Levi-Civita connection.
The argument follows the bundle-valued product rule in the foundation's
`Geometry.Connection.Laplacian.VectorBundleInner`, retaining the chosen metric `g`.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- The metric pairing as a bundled smooth scalar. -/
def vectorPairing (g : SmoothRiemannianMetric I M) (U V : Vec) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => g.inner x (U x) (V x), contMDiff_g_inner_of_smooth_sections g U V⟩

/-- The diagonal of the covariant second derivative of a vector field. -/
def secondVectorDerivative (g : SmoothRiemannianMetric I M) (Y : (x : M) → TangentSpace I x)
    (U : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  let cov := LeviCivita g
  cov (covApply cov Y U) x (Y x) - cov U x (cov Y x (Y x))

/-- The Hessian of a metric pairing, with both Hessian slots in the same direction. -/
theorem hessian_vectorPairing_diagonal (g : SmoothRiemannianMetric I M) (U V Y : Vec) (x : M) :
    abstractHessian g (vectorPairing g U V) x (Y x) (Y x) =
      g.inner x (secondVectorDerivative g Y U x) (V x) +
      g.inner x (U x) (secondVectorDerivative g Y V x) +
      2 * g.inner x ((LeviCivita g) U x (Y x)) ((LeviCivita g) V x (Y x)) := by
  let cov := LeviCivita g
  let h := vectorPairing g U V
  let d (Z : Vec) : Vec :=
    ⟨covApply cov Y Z, contMDiffOn_univ.mp (covApply_contMDiffOn (cov := LeviCivita g)
      Y.contMDiff Z.contMDiff)⟩
  have hθ : MDiffAtCotangent (mvfderiv I h) x :=
    ((cotangentCov_mvfderiv_smooth h.contMDiff) x).mdifferentiableAt (by simp)
  have hdual := cotangentCov_dualPairing cov hθ Y.mdifferentiableAt (Y x)
  have hfirst : (fun y => mvfderiv I h y (Y y)) =
      fun y => g.inner y (d U y) (V y) + g.inner y (U y) (d V y) := by
    funext y
    exact (LeviCivita_isMetricCompatible g).mvfderiv_inner (Y y)
      U.mdifferentiableAt V.mdifferentiableAt
  have hbase := (LeviCivita_isMetricCompatible g).mvfderiv_inner (cov Y x (Y x))
    U.mdifferentiableAt V.mdifferentiableAt
  have hleft := (LeviCivita_isMetricCompatible g).mvfderiv_inner (Y x)
    (d U).mdifferentiableAt V.mdifferentiableAt
  have hright := (LeviCivita_isMetricCompatible g).mvfderiv_inner (Y x)
    U.mdifferentiableAt (d V).mdifferentiableAt
  have hiso : abstractHessian g h x (Y x) (Y x) =
      mvfderiv I (fun y => mvfderiv I h y (Y y)) x (Y x) -
      mvfderiv I h x (cov Y x (Y x)) := by
    change ((cotangentCov cov) (mvfderiv I h) x (Y x)) (Y x) = _
    linarith only [hdual]
  change abstractHessian g h x (Y x) (Y x) = _
  rw [hiso, hfirst, mvfderiv_fun_add
    (((contMDiff_g_inner_of_smooth_sections g (d U) V) x).mdifferentiableAt (by simp))
    (((contMDiff_g_inner_of_smooth_sections g U (d V)) x).mdifferentiableAt (by simp))]
  simp only [add_apply]
  rw [hleft, hright]
  change _ - mvfderiv I (fun y => g.inner y (U y) (V y)) x (cov Y x (Y x)) = _
  rw [hbase]
  simp only [secondVectorDerivative, map_sub, sub_apply]
  have hd (Z : Vec) : ⇑(d Z) = covApply (LeviCivita g) Y Z := rfl
  simp only [hd, covApply_apply, cov]
  ring

variable [NeZero (Module.finrank ℝ E)]

/-- The cross term when the rough Laplacian acts on an inner product. -/
def vectorDerivativePairing (g : SmoothRiemannianMetric I M) (U V : Vec) (x : M) : ℝ :=
  ∑ i, g.inner x ((LeviCivita g) U x (smoothOrthoFrame g x i x))
    ((LeviCivita g) V x (smoothOrthoFrame g x i x))

/-- Product rule for the drift Laplacian of the actual Riemannian metric pairing. -/
theorem weightedLaplacian_vectorPairing (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (U V : Vec) (x : M) :
    weightedLaplacian g p (vectorPairing g U V) x =
      g.inner x (weightedVectorLaplacian g p U x) (V x) +
      g.inner x (U x) (weightedVectorLaplacian g p V x) +
      2 * vectorDerivativePairing g U V x := by
  classical
  let B (i : Fin (Module.finrank ℝ E)) : Vec :=
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_isSmooth g x i⟩
  have htrace : (∑ i, abstractHessian g (vectorPairing g U V) x
      (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x)) = ΔG g (vectorPairing g U V) x :=
    sum_abstractHessian_smoothOrthoFrame_eq_laplacian g (vectorPairing g U V).contMDiff x
  have hprod : ΔG g (vectorPairing g U V) x =
      g.inner x (connLaplacianVector g U x) (V x) +
      g.inner x (U x) (connLaplacianVector g V x) + 2 * vectorDerivativePairing g U V x := by
    rw [← htrace]
    simp only [connLaplacianVector, localConnLapVector, vectorDerivativePairing, map_sum,
      sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hessian_vectorPairing_diagonal g U V (B i) x
  rw [weightedLaplacian_apply, inner_gradFun_right, hprod,
    show mfderiv I 𝓘(ℝ, ℝ) (vectorPairing g U V) x (gradFun g p x) = _ from
      (LeviCivita_isMetricCompatible g).mvfderiv_inner (gradFun g p x)
        U.mdifferentiableAt V.mdifferentiableAt]
  simp only [weightedVectorLaplacian, map_sub, sub_apply]
  ring

end BryantBlueprint
