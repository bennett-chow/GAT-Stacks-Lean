/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Defs
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Metric.Pullback.Completeness
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import Mathlib.Geometry.Manifold.BumpFunction

/-! # Local gradient-flow coordinates on an incomplete model

A compactly supported extension provides a complete vector field without requiring
metric completeness. Its logarithmic negative-time flow gives the canonical metric
formula and retains a jointly smooth inverse.
-/

set_option autoImplicit false

noncomputable section

open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.LocalSoliton

open DifferentialGeometry
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- A smooth gradient can be extended from a neighborhood of any point to a complete
vector field, even when the metric and manifold are incomplete. -/
theorem exists_complete_gradient_extension
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M) :
    ∃ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport X) ∧
      X =ᶠ[𝓝 p] (fun x => gradFun (I := I) g f x) ∧
      (∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X) := by
  classical
  let κ : SmoothBumpFunction I p := Classical.choice inferInstance
  let X : (x : M) → TangentSpace I x := fun x => κ x • gradFun (I := I) g f x
  have hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) :=
    κ.contMDiff.smul_section (gradFun_contMDiff_total_section (I := I) g f.contMDiff)
  have hsupport : tsupport X ⊆ tsupport κ := by
    apply closure_mono
    intro x hx
    by_contra h
    have hκ : κ x = 0 := by simpa only [Function.mem_support, not_not] using h
    apply hx
    exact (congrArg (fun a : ℝ => a • (gradFun (I := I) g f x : TangentSpace I x)) hκ).trans
      (zero_smul ℝ (gradFun (I := I) g f x : TangentSpace I x))
  have hcompact : IsCompact (tsupport X) :=
    κ.hasCompactSupport.of_isClosed_subset isClosed_closure hsupport
  have hsame : X =ᶠ[𝓝 p] (fun x => gradFun (I := I) g f x) := by
    filter_upwards [κ.eventuallyEq_one] with x hx
    exact (congrArg (fun a : ℝ => a • (gradFun (I := I) g f x : TangentSpace I x)) hx).trans
      (one_smul ℝ (gradFun (I := I) g f x : TangentSpace I x))
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact ⟨X, hX, hcompact, hsame,
    exists_globalIntegralCurve_of_compactSupport X hX hcompact⟩

/-- Physical negative time, normalized at `t = -1`. -/
def negativeTimeParameter (t : ℝ) : ℝ := -Real.log (-t)

@[simp] theorem negativeTimeParameter_neg_one : negativeTimeParameter (-1) = 0 := by
  simp [negativeTimeParameter]

theorem negativeTimeParameter_hasDerivAt {t : ℝ} (ht : t < 0) :
    HasDerivAt negativeTimeParameter ((-t)⁻¹) t := by
  have hn : -t ≠ 0 := ne_of_gt (neg_pos.mpr ht)
  have h := ((Real.hasDerivAt_log hn).comp t (hasDerivAt_id t).neg).neg
  convert h using 1
  · rfl
  · ring

theorem negativeTimeParameter_contDiffAt {t : ℝ} (ht : t < 0) :
    ContDiffAt ℝ ∞ negativeTimeParameter t := by
  exact ((contDiffAt_id.neg.log (ne_of_gt (neg_pos.mpr ht))).neg)

section CompleteField

variable (X : (x : M) → TangentSpace I x)
  (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
  (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)

def negativeTimeDiffeomorph (t : ℝ) : Diffeomorph I I M M ∞ :=
  curveAtDiffeomorph X hX hcomplete (negativeTimeParameter t)

@[simp] theorem negativeTimeDiffeomorph_neg_one :
    negativeTimeDiffeomorph X hX hcomplete (-1) = Diffeomorph.refl I M ∞ := by
  simp [negativeTimeDiffeomorph]

theorem negativeTimeDiffeomorph_joint {t : ℝ} (ht : t < 0) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => negativeTimeDiffeomorph X hX hcomplete q.1 q.2) (t, x) := by
  exact (contMDiff_curveAt X hX hcomplete).contMDiffAt.comp (t, x)
    (((negativeTimeParameter_contDiffAt ht).contMDiffAt.comp (t, x)
      contMDiffAt_fst).prodMk contMDiffAt_snd)

/-- The inverses form a jointly smooth family on negative physical time. -/
theorem negativeTimeDiffeomorph_symm_joint {t : ℝ} (ht : t < 0) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (negativeTimeDiffeomorph X hX hcomplete q.1).symm q.2)
      (t, x) := by
  exact (contMDiff_curveAt X hX hcomplete).contMDiffAt.comp (t, x)
    ((((negativeTimeParameter_contDiffAt ht).neg).contMDiffAt.comp (t, x)
      contMDiffAt_fst).prodMk contMDiffAt_snd)

/-- A fixed basepoint remains in the image of the restricted chart for all times
sufficiently close to `-1`; its preimage is the actual inverse flow. -/
theorem eventually_negativeTimeDiffeomorph_symm_mem
    (U : TopologicalSpace.Opens M) (p : M) (hp : p ∈ U) :
    ∀ᶠ t in 𝓝 (-1 : ℝ), (negativeTimeDiffeomorph X hX hcomplete t).symm p ∈ U := by
  have hpair : ContinuousAt (fun t : ℝ => (t, p)) (-1) :=
    continuousAt_id.prodMk continuousAt_const
  have hc : ContinuousAt
      (fun t : ℝ => (negativeTimeDiffeomorph X hX hcomplete t).symm p) (-1) :=
    ContinuousAt.comp (x := (-1 : ℝ)) (f := fun t : ℝ => (t, p))
      (g := fun q : ℝ × M => (negativeTimeDiffeomorph X hX hcomplete q.1).symm q.2)
      (negativeTimeDiffeomorph_symm_joint X hX hcomplete
        (by norm_num : (-1 : ℝ) < 0) p).continuousAt hpair
  have hp' : (negativeTimeDiffeomorph X hX hcomplete (-1)).symm p ∈ U := by
    rw [negativeTimeDiffeomorph_neg_one]
    exact hp
  exact hc.preimage_mem_nhds (U.isOpen.mem_nhds hp')

theorem negativeTimeDiffeomorph_hasMFDerivAt {t : ℝ} (ht : t < 0) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I
      (fun s => negativeTimeDiffeomorph X hX hcomplete s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((-t)⁻¹ • X (negativeTimeDiffeomorph X hX hcomplete t x))) := by
  have h := (curveAt_integralCurve X hcomplete x (negativeTimeParameter t)).comp t
    (negativeTimeParameter_hasDerivAt ht).hasFDerivAt.hasMFDerivAt
  have hd :
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (X (curveAt X hcomplete x (negativeTimeParameter t)))) ∘SL
          ContinuousLinearMap.toSpanSingleton ℝ (-t)⁻¹ =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        ((-t)⁻¹ • X (negativeTimeDiffeomorph X hX hcomplete t x)) := by
    apply ContinuousLinearMap.ext
    intro a
    exact (smul_smul a (-t)⁻¹ (X (curveAt X hcomplete x (negativeTimeParameter t)))).symm
  exact h.congr_mfderiv hd

/-- The canonical metric formula for a complete extension of the local gradient.
No completeness of `g` is required. Its Ricci-flow equation is local to the region
where this extension equals the gradient. -/
def negativeTimeMetric (g : SmoothRiemannianMetric I M) (t : ℝ) (ht : t < 0) :
    SmoothRiemannianMetric I M :=
  scaleMetric (-t) (neg_pos.mpr ht)
    (Diffeomorph.pullbackMetric g (negativeTimeDiffeomorph X hX hcomplete t))

theorem negativeTimeMetric_inner (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : t < 0) (x : M) (v w : TangentSpace I x) :
    (negativeTimeMetric X hX hcomplete g t ht).inner x v w =
      (-t) * g.inner (negativeTimeDiffeomorph X hX hcomplete t x)
        (mfderiv I I (negativeTimeDiffeomorph X hX hcomplete t : M → M) x v)
        (mfderiv I I (negativeTimeDiffeomorph X hX hcomplete t : M → M) x w) := by
  rw [negativeTimeMetric, scaleMetric_inner, Diffeomorph.pullbackMetric_inner]

theorem negativeTimeMetric_edist (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : t < 0) (x y : M) :
    riemannianEDistOf (negativeTimeMetric X hX hcomplete g t ht) x y =
      ENNReal.ofReal (Real.sqrt (-t)) *
        riemannianEDistOf g (negativeTimeDiffeomorph X hX hcomplete t x)
          (negativeTimeDiffeomorph X hX hcomplete t y) := by
  rw [negativeTimeMetric, edistOf_scale, Diffeomorph.pullbackMetric_edist]

end CompleteField

end RicciFlow.VolumeDichotomy.LocalSoliton
