/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Metric
import DifferentialGeometry.Geometry.Operator.MetricComparison
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.FirstJet

/-! # The ambient connection estimate from the first jet of a metric in Euclidean coordinates -/

noncomputable section
open Manifold Bundle Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection MetricKoszul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The genuine continuous bilinear metric coefficients in Euclidean coordinates. -/
def euclideanMetricCoefficients (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ := g.inner x

omit [FiniteDimensional ℝ E] in
theorem contDiff_euclideanMetricCoefficients (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) :
    ContDiff ℝ ∞ (euclideanMetricCoefficients g) := by
  have h := contDiffOn_pullback_metric_coefficients g isOpen_univ
    (contMDiffOn_id : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ id univ)
  have he : pullbackMetricCoefficients g id = euclideanMetricCoefficients g := by
    funext x
    ext v w
    simp only [pullbackMetricCoefficients_apply,mfderiv_id]
    rfl
  exact he ▸ contDiffOn_univ.mp h

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_constantField (v x : E) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y : E => (⟨y,v⟩ : TangentBundle 𝓘(ℝ, E) E)) x := by
  rw [mdifferentiableAt_totalSpace]
  exact ⟨mdifferentiableAt_id,by simpa using
    (mdifferentiableAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (c := v) (x := x))⟩

private theorem norm_leviCivita_constant_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (x v w : E) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (hlow : ∀ u : E, c*‖u‖^2 ≤ g.inner x u u)
    (hjet : ‖fderiv ℝ (euclideanMetricCoefficients g) x‖ ≤ D) :
    ‖((LeviCivita g) (fun _ => w) x v : E)‖ ≤ c⁻¹ * (3/2 * D * ‖v‖ * ‖w‖) := by
  let B := euclideanMetricCoefficients g
  have hd := (contDiff_euclideanMetricCoefficients g).differentiable (by simp) x
  have hq (u : E) : c * ‖u‖ * ‖u‖ ≤ B x u u := by
    change c * ‖u‖ * ‖u‖ ≤ g.inner x u u
    rw [mul_assoc,← sq]
    exact hlow u
  have hco : IsCoercive (B x) := ⟨c,hc,hq⟩
  have h := const_cov_eq_koszul g B (fun _ => by ext; rfl) hd hco v w
  change (LeviCivita g) (fun _ => w) x v = koszulVec hco (fderiv ℝ B x) v w at h
  rw [h]
  apply koszul_vec_norm_le hco hc hq _ hD _ v w
  intro u v' w'
  calc
    _ ≤ ‖fderiv ℝ B x u v'‖ * ‖w'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ B x u‖ * ‖v'‖) * ‖w'‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((‖fderiv ℝ B x‖ * ‖u‖) * ‖v'‖) * ‖w'‖ := by
      gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by gcongr

/-- Pointwise connection difference between the given metric and the flat connection, bounded
by the genuine coordinate metric derivative. This works on any neighborhood of one point. -/
theorem norm_connectionDifference_euclidean_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (x v w : E) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (hlow : ∀ u : E, c*‖u‖^2 ≤ g.inner x u u)
    (hjet : ‖fderiv ℝ (euclideanMetricCoefficients g) x‖ ≤ D) :
    ‖(PDE.DeTurck.connectionDifference g (euclideanMetric (E := E)) x w v : E)‖ ≤
      c⁻¹ * (3/2 * D * ‖v‖ * ‖w‖) := by
  let e := euclideanMetric (E := E)
  have hflat : euclideanMetricCoefficients e = fun _ => innerSL ℝ (E := E) := rfl
  have hzero := norm_leviCivita_constant_le e x v w (c := 1) (D := 0) (by norm_num)
    le_rfl (by intro u; change 1*‖u‖^2 ≤ inner ℝ u u; rw [one_mul,real_inner_self_eq_norm_sq])
    (by rw [hflat,(hasFDerivAt_const (𝕜 := ℝ) (innerSL ℝ (E := E)) x).fderiv,norm_zero])
  have he : ((LeviCivita e) (fun _ => w) x v : E) = 0 := norm_le_zero_iff.mp (by simpa using hzero)
  have hdiff := PDE.DeTurck.connectionDifference_apply g e (σ := fun _ => w)
    (mdifferentiableAt_constantField w x) v
  change PDE.DeTurck.connectionDifference g e x w v =
    (LeviCivita g) (fun _ => w) x v - (LeviCivita e) (fun _ => w) x v at hdiff
  change ‖(PDE.DeTurck.connectionDifference g e x w v : E)‖ ≤ _
  rw [hdiff,he,sub_zero]
  exact norm_leviCivita_constant_le g x v w hc hD hlow hjet

end DifferentialGeometry.FourManifold
