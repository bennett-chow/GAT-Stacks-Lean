/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialTraceSquare
import RicciFlow.VolumeDichotomy.SynchronousFrame
import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionSynchronous
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace

/-! # The local divergence calculation in Yano's identity

Compare MSM206, `tex/chapters/chapter34.tex`, equation
`notes_and_commentary:lbl1551`, which integrates the same covariant derivative
commutation. The present identity is pointwise and requires no orientation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
private theorem axial_mvfderiv_sum {ι : Type*} (s : Finset ι) (a : ι → M → ℝ)
    (ha : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i)) (x : M) (V : TangentSpace I x) :
    mvfderiv I (fun y => ∑ i ∈ s, a i y) x V = ∑ i ∈ s, mvfderiv I (a i) x V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hm := congrArg (fun L => L V) (_root_.mvfderiv_add
        ((ha i).mdifferentiableAt (by simp))
        ((ContMDiff.sum (t := s) fun j _ => ha j).mdifferentiableAt (by simp)))
      change mvfderiv I (fun y => a i y + ∑ j ∈ s, a j y) x V = _ at hm
      rw [hm]
      change mvfderiv I (a i) x V + mvfderiv I (fun y => ∑ j ∈ s, a j y) x V = _
      rw [ih]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Divergence is the genuine covariant derivative trace in any orthonormal frame. -/
theorem axial_divergence_eq_frame_trace (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    divergence (metricCov g) (fun y => n y) x =
      ∑ i, g.inner x (metricCov g (fun y => n y) x (e i)) (e i) := by
  exact trace_eq_ortho_sum g x (metricCov g (fun y => n y) x).toLinearMap e hON

omit [SigmaCompactSpace M] in
/-- In a normal orthonormal gauge, differentiating divergence retains only
the covariant derivative of the already differentiated axial field. -/
theorem axial_derivative_divergence_normal_frame (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M)
    (e : Fin (Module.finrank ℝ E) → SmoothTangentField (I := I) (M := M))
    (hON : ∀ᶠ y in 𝓝 x, ∀ i j, g.inner y (e i y) (e j y) = if i = j then 1 else 0)
    (hDe : ∀ i, metricCov g (fun y => e i y) x = 0) (V : TangentSpace I x) :
    mvfderiv I (fun y => divergence (metricCov g) (fun z => n z) y) x V =
      ∑ i, g.inner x
        (metricCov g (fun y => metricCov g (fun z => n z) y (e i y)) x V) (e i x) := by
  let D := fun i => projectedEvolutionFieldDerivative g (e i) n
  let a := fun i y => g.inner y (D i y) (e i y)
  have ha i : ContMDiff I 𝓘(ℝ) ∞ (a i) :=
    DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g (D i) (e i)
  have hlocal : (fun y => divergence (metricCov g) (fun z => n z) y) =ᶠ[𝓝 x]
      (fun y => ∑ i, a i y) := by
    filter_upwards [hON] with y hy
    exact axial_divergence_eq_frame_trace g n y (fun i => e i y) hy
  rw [mvfderiv_eventuallyEq_congr V hlocal, axial_mvfderiv_sum _ a ha]
  apply Finset.sum_congr rfl
  intro i _
  have hc := IsMetricCompatible.mvfderiv_inner (leviCivitaConnectionOfMetric_isMetricCompatible g)
    V (D i).mdifferentiableAt (e i).mdifferentiableAt
  change mvfderiv I (a i) x V = _
  rw [hc]
  change g.inner x (metricCov g (fun y => D i y) x V) (e i x) +
    g.inner x (D i x) (metricCov g (fun y => e i y) x V) = _
  rw [hDe i]
  simp only [_root_.zero_apply, map_zero, add_zero]
  rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The endomorphism trace-square of the genuine derivative is its matrix
trace-square in an orthonormal frame; no symmetry of ∇n is assumed. -/
theorem axial_derivative_trace_square_eq_matrix [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    LinearMap.trace ℝ (TangentSpace I x)
      ((metricCov g (fun y => n y) x).toLinearMap *
        (metricCov g (fun y => n y) x).toLinearMap) =
      Matrix.trace (axialDerivativeMatrix g n x e * axialDerivativeMatrix g n x e) := by
  classical
  let A := metricCov g (fun y => n y) x
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by rw [Fintype.card_fin]; rfl
  rw [trace_eq_ortho_sum g x (A.toLinearMap * A.toLinearMap) e hON]
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro i _
  change g.inner x (A (A (e i))) (e i) = _
  rw [Riemannian.expand_orthonormal g x hcard e hON (A (e i)), Matrix.mul_apply]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change g.inner x (e j) (A (e i)) * g.inner x (A (e j)) (e i) =
    g.inner x (A (e j)) (e i) * g.inner x (A (e i)) (e j)
  rw [g.symm x (e j) (A (e i))]
  ring

omit [SigmaCompactSpace M] in
/-- Yano's pointwise divergence identity in a genuine normal orthonormal
frame. It holds for every smooth field, before imposing unit normalization. -/
theorem axial_yano_identity_normal_frame
    (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M)
    (e : Fin (Module.finrank ℝ E) → SmoothTangentField (I := I) (M := M))
    (hON : ∀ᶠ y in 𝓝 x, ∀ i j, g.inner y (e i y) (e j y) = if i = j then 1 else 0)
    (hDe : ∀ i, metricCov g (fun y => e i y) x = 0) :
    ricciTensor g x (n x) (n x) =
      divergence (metricCov g) (fun y => projectedEvolutionFieldDerivative g n n y) x -
      mvfderiv I (fun y => divergence (metricCov g) (fun z => n z) y) x (n x) -
      LinearMap.trace ℝ (TangentSpace I x)
        ((metricCov g (fun y => n y) x).toLinearMap *
          (metricCov g (fun y => n y) x).toLinearMap) := by
  classical
  let q := projectedEvolutionFieldDerivative g n n
  let A := metricCov g (fun y => n y) x
  have htor0 : (metricCov g).torsion = 0 :=
    funext fun y => leviCivitaConnectionOfMetric_isTorsionFree g y
  have hbr i : VectorField.mlieBracket I (fun y => e i y) (fun y => n y) x =
      A (e i x) := by
    have ht : metricCov g (fun y => n y) x (e i x) -
        metricCov g (fun y => e i y) x (n x) =
          VectorField.mlieBracket I (fun y => e i y) (fun y => n y) x :=
      (CovariantDerivative.torsion_eq_zero_iff (metricCov g)).mp htor0
        (e i).mdifferentiableAt n.mdifferentiableAt
    have hz := congrArg (fun L => L (n x)) (hDe i)
    change A (e i x) - metricCov g (fun y => e i y) x (n x) = _ at ht
    simpa only [hz, _root_.zero_apply, sub_zero] using ht.symm
  have hcurv i :
      g.inner x (riemannOp (LeviCivita g) x (e i x) (n x) (n x)) (e i x) =
      g.inner x (metricCov g (fun y => q y) x (e i x)) (e i x) -
      g.inner x (metricCov g
        (fun y => metricCov g (fun z => n z) y (e i y)) x (n x)) (e i x) -
      g.inner x (A (A (e i x))) (e i x) := by
    rw [riemannOp_apply_smooth (LeviCivita g) (e i).contMDiff n.contMDiff n.contMDiff]
    simp only [riemannSec, hbr, map_sub, sub_apply]
    rfl
  rw [ricciTensor_eq_orthonormal_trace g x (n x) (n x) (fun i => e i x)
    hON.self_of_nhds]
  simp_rw [hcurv]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    axial_divergence_eq_frame_trace g q x (fun i => e i x) hON.self_of_nhds,
    axial_derivative_divergence_normal_frame g n x e hON hDe (n x),
    trace_eq_ortho_sum g x (A.toLinearMap * A.toLinearMap) (fun i => e i x)
      hON.self_of_nhds]
  rfl

omit [SigmaCompactSpace M] in
/-- The local Yano divergence identity, with no frame or gauge assumptions
in its public statement. The derivative endomorphism need not be symmetric. -/
theorem axial_yano_identity [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) :
    ricciTensor g x (n x) (n x) =
      divergence (metricCov g) (fun y => projectedEvolutionFieldDerivative g n n y) x -
      mvfderiv I (fun y => divergence (metricCov g) (fun z => n z) y) x (n x) -
      LinearMap.trace ℝ (TangentSpace I x)
        ((metricCov g (fun y => n y) x).toLinearMap *
          (metricCov g (fun y => n y) x).toLinearMap) := by
  obtain ⟨U, hU, hx, e, hON, _, hDe⟩ := exists_metric_orthonormal_normal_sections g x
    (fun i => smoothOrthoFrame g x i x) (smoothOrthoFrame_orthonormal_at_center g x)
  exact axial_yano_identity_normal_frame g n x e
    (Filter.eventually_of_mem (hU.mem_nhds hx) hON) hDe

end RicciFlow.VolumeDichotomy
