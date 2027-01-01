/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialEndCurvature
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition

/-!
# Replacing a cylindrical blow-down scale by physical scalar curvature

If a metric scaled by `cᵢ` tends to the round product of angular coefficient `k`,
then `Rᵢ / cᵢ → 6 / k`. Multiplying the Gram jets by this constant-in-space
sequence scales both product factors. An axial dilation puts the line factor
back into its unit gauge. The resulting angular coefficient is exactly six.
-/

noncomputable section
open Filter Set Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open BryantLaw
namespace BryantBlueprint.SphericalEnd
local notation "S" => RoundLink
local notation "JP" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "I₄" => 𝓘(ℝ, Cart)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp⟩

private def cylinderCalibration (b : ℝ) (hb : 0 < b) : (S × ℝ) ≃ₘ⟮JP, JP⟯ (S × ℝ) :=
  (Diffeomorph.refl (𝓡 3) S ∞).prodCongr (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt b)
    (Real.sqrt_pos.mpr hb).ne').toContinuousLinearEquiv.toDiffeomorph

private theorem cylinderCalibration_deriv {b : ℝ} (hb : 0 < b) (q : S × ℝ)
    (v : TangentSpace JP q) :
    mfderiv JP JP (cylinderCalibration b hb) q v = (v.1, Real.sqrt b * v.2) := by
  let T := (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt b)
    (Real.sqrt_pos.mpr hb).ne').toContinuousLinearEquiv
  change mfderiv _ _ (Prod.map (id : S → S) T.toDiffeomorph) q v = _
  rw [mfderiv_prodMap mdifferentiableAt_id (T.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))]
  change (mfderiv _ _ id q.1 v.1, mfderiv _ _ T.toDiffeomorph q.2 v.2) = _
  rw [mfderiv_id,mfderiv_eq_fderiv]
  change (_,fderiv ℝ (T.toContinuousLinearMap : ℝ → ℝ) q.2 v.2) = _
  rw [T.toContinuousLinearMap.fderiv]
  rfl

private theorem cylinderCalibration_metric {a : ℝ} (ha : 0 < a) :
    let b := 6 / a
    let hb : 0 < b := div_pos (by norm_num) ha
    localPullMetric (cylinderMetric (scaleMetric 6 (by norm_num) roundLinkMetric))
        (cylinderCalibration b hb) (cylinderCalibration b hb).isLocalDiffeomorph =
      scaleMetric b hb (cylinderMetric (scaleMetric a ha roundLinkMetric)) := by
  dsimp only
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [localPullMetric_inner,cylinderMetric_inner,cylinderCalibration_deriv,
    cylinderCalibration_deriv,
    scaleMetric_inner,cylinderMetric_inner]
  change (scaleMetric 6 _ roundLinkMetric).inner p.1 v.1 w.1 + _ =
    6/a * ((scaleMetric a ha roundLinkMetric).inner p.1 v.1 w.1 + _)
  let A := roundLinkMetric.inner p.1 v.1 w.1
  change 6 * A + (Real.sqrt (6/a) * v.2) * (Real.sqrt (6/a) * w.2) =
    6/a * (a * A + v.2*w.2)
  have hs := Real.sq_sqrt (div_pos (by norm_num : (0 : ℝ) < 6) ha).le
  field_simp at hs ⊢
  nlinarith only [congrArg (fun x : ℝ => x * v.2 * w.2) hs]

private theorem jets_varying_constants {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ → E} {x : E} {b : ℕ → ℝ} {d : ℝ} (h : Tendsto b atTop (𝓝 d)) :
    JetsConverge atTop p x (fun n _ => b n) (fun _ => d) := by
  refine ⟨.of_forall (fun _ => contDiffAt_const),contDiffAt_const,fun k => ?_⟩
  cases k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.continuousAt.tendsto.comp h
  | succ k => simp only [iteratedFDeriv_succ_const]; exact tendsto_const_nhds

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M}

/-- Ordinary cylindrical Gram jets at any positive metric scales, based at physical
points of positive scalar, give the canonical scalar-normalized pointed chart data. -/
def pointedScalarCharts_of_cylindrical_jets (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (φ : ℕ → Cart → M) (hφ : ∀ n, IsLocalDiffeomorph I₄ I₄ ∞ (φ n))
    (u : Cart → S × ℝ) (hu : IsLocalDiffeomorph I₄ JP ∞ u) {a : ℝ} (ha : 0 < a)
    {z : ℕ → Cart} {x : Cart} (hR : ∀ i, 0 < metricScalarAt g (φ i (z i)))
    (h : JetsConverge atTop z x
      (fun i => euclideanGram (localPullMetric (scaleMetric (c i) (hc i) g) (φ i) (hφ i)))
      (euclideanGram (localPullMetric (cylinderMetric (scaleMetric a ha roundLinkMetric)) u hu))) :
    PointedScalarCylinderCharts g (fun i => φ i (z i)) := by
  let b := 6/a
  have hb : 0 < b := div_pos (by norm_num) ha
  let d := cylinderCalibration b hb
  have hdu : IsLocalDiffeomorph I₄ JP ∞ (d ∘ u) :=
    fun y => IsLocalDiffeomorphAt.comp (K := JP) (M := Cart) (N := S × ℝ) (P := S × ℝ)
      (hu y) (d.isLocalDiffeomorph (u y))
  let A := cylinderMetric (scaleMetric a ha roundLinkMetric)
  let B := cylinderMetric (scaleMetric 6 (by norm_num) roundLinkMetric)
  let K n := (c n)⁻¹ * metricScalarAt g (φ n (z n))
  have hRscale : Tendsto K atTop (𝓝 b) := by
    have h₀ : metricScalarAt (localPullMetric A u hu) x = b :=
      (metricScalarAt_localPull A u hu x).trans (scalar_shrinking_cylinder ha _)
    rw [← h₀]
    exact (scalar_jetsConverge h).value.congr fun i => by
      rw [metricScalarAt_localPull,metricScalarAt_scaleMetric]
  refine { scalar_pos := hR, chart := φ, chart_local := hφ, center := z
           chart_center := fun _ => rfl
           limitChart := d ∘ u, limit_local := hdu, limitCenter := x
           linkScale := 6, linkScale_pos := by norm_num, metric_jets := ?_ }
  have hs := (jets_varying_constants (p := z) (x := x) hRscale).smul h
  apply hs.congr (.of_forall fun i => .of_forall fun y => ?_) (.of_forall fun y => ?_)
  · apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change K i * (localPullMetric (scaleMetric (c i) (hc i) g) (φ i) (hφ i)).inner y v w =
      (localPullMetric (scaleMetric _ (hR i) g) (φ i) (hφ i)).inner y v w
    erw [localPullMetric_inner (scaleMetric (c i) (hc i) g) (φ i) (hφ i) y v w,
      localPullMetric_inner (scaleMetric _ (hR i) g) (φ i) (hφ i) y v w]
    change K i * (c i * _) = metricScalarAt g (φ i (z i)) * _
    dsimp only [K]
    field_simp [(hc i).ne']
  · have he := localPullMetric_comp B d u d.isLocalDiffeomorph hu hdu
    change localPullMetric (localPullMetric B d d.isLocalDiffeomorph) u hu =
      localPullMetric B (d ∘ u) hdu at he
    rw [show localPullMetric B d d.isLocalDiffeomorph = scaleMetric b hb A from
      cylinderCalibration_metric ha] at he
    rw [← he]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change b * (localPullMetric A u hu).inner y v w =
      (localPullMetric (scaleMetric b hb A) u hu).inner y v w
    erw [localPullMetric_inner A u hu y v w,localPullMetric_inner (scaleMetric b hb A) u hu y v w]
    rfl

end BryantBlueprint.SphericalEnd
