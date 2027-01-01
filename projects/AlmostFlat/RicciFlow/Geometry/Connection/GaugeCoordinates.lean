/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameCoordinates
import RicciFlow.Geometry.Connection.GaugeMetric
import DifferentialGeometry.Bundle.Hom

/-! # Actual gauges in their current orthonormal coordinates

Conjugation by the current metric coframe gives a smooth coefficient operator.
Its deviation from the identity has exactly the current-metric bound. The
coframe after the gauge is obtained by left multiplication by this operator,
so the order agrees with the continuous ordered-product convergence theorem.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)

/-- Conjugate the actual gauge by the current metric coframe. -/
def metricFrameGauge (x : M) : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  (metricFrameCoordinates g X hframe horth x).symm.trans
    ((φ x).trans (metricFrameCoordinates g X hframe horth x))

theorem metricFrameGauge_apply (x : M) (a : EuclideanSpace ℝ ι) :
    metricFrameGauge g X hframe horth φ x a =
      metricFrameCoordinates g X hframe horth x
        (φ x ((metricFrameCoordinates g X hframe horth x).symm a)) := rfl

/-- The actual coefficient operator has the same smallness as the gauge in
the current metric, with no comparison factor or dimension loss. -/
theorem norm_metricFrameGauge_sub_id_le {δ : ℝ} (hδ : 0 ≤ δ) (x : M)
    (hsmall : ∀ v : TangentSpace I x,
      Real.sqrt (g.inner x (φ x v - v) (φ x v - v)) ≤
        δ * Real.sqrt (g.inner x v v)) :
    ‖(metricFrameGauge g X hframe horth φ x).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro a
  let q := metricFrameCoordinates g X hframe horth x
  have he : metricFrameGauge g X hframe horth φ x a - a =
      q (φ x (q.symm a) - q.symm a) := by
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  change ‖metricFrameGauge g X hframe horth φ x a - a‖ ≤ δ * ‖a‖
  rw [he, norm_metricFrameCoordinates]
  have hs := hsmall (q.symm a)
  have hn : Real.sqrt (g.inner x (q.symm a) (q.symm a)) = ‖a‖ := by
    rw [← norm_metricFrameCoordinates g X hframe horth]
    exact congrArg norm (q.apply_symm_apply a)
  rwa [hn] at hs

variable (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))

include hφ in
/-- The conjugated coefficient operator is genuinely smooth as a function
into a fixed Euclidean operator space. -/
theorem contMDiff_metricFrameGauge :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ∞
      (fun x => (metricFrameGauge g X hframe horth φ x).toContinuousLinearMap) := by
  intro x
  apply contMDiffAt_clm_of_pointwise
  intro a
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => (metricFrameCoordinates g X hframe horth y).symm a,
      contMDiff_metricFrameCoordinates_symm_apply g X hframe horth contMDiff_const⟩
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => φ y (Y y), hφ.clm_bundle_apply Y.contMDiff⟩
  exact contMDiff_metricFrameCoordinates_apply g X hframe horth Z x

variable [T2Space M]

/-- With the actual inverse frame and pulled-back metric, the new coframe
equals left multiplication of the old coframe by the conjugated gauge. -/
theorem metricFrameCoordinates_gauge
    (Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hY : ∀ i x, Y i x = (φ x).symm (X i x))
    (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
    (hYorth : ∀ x i j, (g.gaugeMetric φ hφ).inner x (Y i x) (Y j x) =
      if i = j then 1 else 0) (x : M) (v : TangentSpace I x) :
    metricFrameCoordinates (g.gaugeMetric φ hφ) Y hYframe hYorth x v =
      metricFrameGauge g X hframe horth φ x (metricFrameCoordinates g X hframe horth x v) := by
  rw [metricFrameGauge_apply, ContinuousLinearEquiv.symm_apply_apply]
  ext i
  simp only [metricFrameCoordinates_apply]
  change g.inner x (φ x v) (φ x (Y i x)) = g.inner x (φ x v) (X i x)
  rw [hY, ContinuousLinearEquiv.apply_symm_apply]

end DifferentialGeometry
