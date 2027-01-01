/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Flow.MetricVariation
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # A global test for the fifth tensor

Along a smooth complete flow, a constant infinitesimal dilation exponentiates.
A positive attained maximum of scalar curvature rules out this dilation. This
proves a global version of the tip test without differentiating scalar curvature
as a function on the space of metrics. The flow hypotheses are explicit.
-/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.BryantHomothety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The linear map used in the count, on smooth fields and actual metric pairings. -/
def variation (g : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ] pointwiseBilin (M := M) I where
  toFun := lieDerivMetric g
  map_add' U V := by
    funext x
    ext v w
    exact lieDerivMetric_add_vectorField g U V x v w
  map_smul' c V := by
    funext x
    ext v w
    exact lieDerivMetric_smul_vectorField g c V x v w

-- BEGIN READER variation_sub
theorem variation_sub (g : SmoothRiemannianMetric I M)
    (W V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    lieDerivMetric g (W - V) = lieDerivMetric g W - lieDerivMetric g V := by
  exact map_sub (variation g) W V
-- END READER variation_sub

variable [T2Space M] [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
  {Φ : ℝ → M ≃ₘ⟮I, I⟯ M} {c : ℝ}

-- BEGIN READER flow_scales
theorem flow_scales
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) V)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hv : ∀ x u w, lieDerivMetric g V x u w = c * g.inner x u w) (t : ℝ) :
    Diffeomorph.pullbackMetric g (Φ t) =
      scaleMetric (Real.exp (c * t)) (Real.exp_pos _) (Diffeomorph.pullbackMetric g (Φ 0)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u w
  let y (s : ℝ) := g.inner (Φ s x) (mfderiv I I (Φ s) x u) (mfderiv I I (Φ s) x w)
  have dy (s : ℝ) : HasDerivAt y (c * y s) s := by
    have h := Riemannian.Variation.flow_metric_pairing_hasDerivAt g V Φ hode hs s x u w
    rw [hv] at h
    exact h
  let f (s : ℝ) := y s / Real.exp (c * s)
  have df (s : ℝ) : HasDerivAt f 0 s := by
    have h := (dy s).div (((hasDerivAt_id' s).const_mul c).exp) (Real.exp_pos _).ne'
    convert h using 1
    ring
  have eq := is_const_of_deriv_eq_zero (fun s => (df s).differentiableAt)
    (fun s => (df s).deriv) t 0
  dsimp only [f] at eq
  rw [mul_zero, Real.exp_zero, div_one, div_eq_iff (Real.exp_pos _).ne', mul_comm (y 0)] at eq
  rw [scaleMetric_inner, Diffeomorph.pullbackMetric_inner, Diffeomorph.pullbackMetric_inner]
  exact eq
-- END READER flow_scales

-- BEGIN READER no_dilation
theorem no_dilation {o : M} (hpos : 0 < metricScalarAt g o)
    (hmax : ∀ x, metricScalarAt g x ≤ metricScalarAt g o)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) V)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hv : ∀ x u w, lieDerivMetric g V x u w = c * g.inner x u w) :
    c = 0 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨x, hx⟩ := (Φ 0).surjective o
  change Φ 0 x = o at hx
  have h := congrArg (fun m => metricScalarAt m x) (flow_scales hode hs hv (-c))
  rw [metricScalarAt_pullback, metricScalarAt_scaleMetric, metricScalarAt_pullback,
    hx, mul_neg, ← Real.exp_neg, neg_neg] at h
  by_contra hc
  have one : 1 < Real.exp (c * c) := Real.one_lt_exp_iff.mpr (mul_self_pos.mpr hc)
  have hm := hmax (Φ (-c) x)
  rw [h] at hm
  exact hm.not_gt (lt_mul_of_one_lt_left hpos one)
-- END READER no_dilation

-- BEGIN READER missing_tensor
theorem missing_tensor {o : M} (hpos : 0 < metricScalarAt g o)
    (hmax : ∀ x, metricScalarAt g x ≤ metricScalarAt g o)
    {W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {T : pointwiseBilin (M := M) I}
    (hT : ∀ x u w, T x u w = lieDerivMetric g W x u w - g.inner x u w)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) (W - V))
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2)) :
    T ≠ variation g V := by
  intro he
  have hv (x) (u w : TangentSpace I x) :
      lieDerivMetric g (W - V) x u w = 1 * g.inner x u w := by
    rw [variation_sub, one_mul]
    change lieDerivMetric g W x u w - variation g V x u w = _
    rw [← he, hT, sub_sub_cancel]
  exact one_ne_zero (no_dilation hpos hmax (V := W - V) hode hs hv)
-- END READER missing_tensor

-- BEGIN READER flow_isometry
theorem flow_isometry
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) V)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hi : Φ 0 = Diffeomorph.refl I M ∞) (hv : variation g V = 0) (t : ℝ) :
    Diffeomorph.pullbackMetric g (Φ t) = g := by
  have hz (x) (u w : TangentSpace I x) : lieDerivMetric g V x u w = 0 * g.inner x u w := by
    change variation g V x u w = _
    rw [hv, zero_mul]
    rfl
  rw [flow_scales hode hs hz, hi]
  apply SmoothRiemannianMetric.ext_inner
  intro x u w
  rw [scaleMetric_inner, zero_mul, Real.exp_zero, one_mul, Diffeomorph.pullbackMetric_inner]
  change g.inner x (mfderiv I I (id : M → M) x u) (mfderiv I I (id : M → M) x w) = _
  rw [mfderiv_id]
  rfl
-- END READER flow_isometry

-- BEGIN READER fixes_tip
theorem fixes_tip {o : M} (huniq : ∀ x, metricScalarAt g x = metricScalarAt g o → x = o)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) V)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hi : Φ 0 = Diffeomorph.refl I M ∞) (hv : variation g V = 0) (t : ℝ) :
    Φ t o = o := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply huniq
  rw [← metricScalarAt_pullback g (Φ t), flow_isometry hode hs hi hv]
-- END READER fixes_tip

-- BEGIN READER vanishes_at_tip
theorem vanishes_at_tip {o : M} (huniq : ∀ x, metricScalarAt g x = metricScalarAt g o → x = o)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) V)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hi : Φ 0 = Diffeomorph.refl I M ∞) (hv : variation g V = 0) :
    V o = 0 := by
  have eq : (fun t => Φ t o) = fun _ => o := funext (fixes_tip huniq hode hs hi hv)
  have curve := hode o
  rw [eq] at curve
  have dz := (curve 0).mfderiv.symm.trans
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) o (0 : ℝ)).mfderiv
  have hz := DFunLike.congr_fun dz 1
  change (1 : ℝ) • V o = 0 at hz
  rwa [one_smul] at hz
-- END READER vanishes_at_tip

end RicciFlow.Geometry.BryantHomothety
