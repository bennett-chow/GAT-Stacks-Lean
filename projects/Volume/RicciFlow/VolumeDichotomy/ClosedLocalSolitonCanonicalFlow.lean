/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonFlowPatch
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonFlowSmoothness

/-! # The canonical local Ricci flow of an incomplete unit shrinker

Construct the fixed local patch from the supplied smooth metric and potential.
Its public API gives the physical gradient ODE, the smooth inverse family, the
Ricci equation, the unit slice and the slice local-distance formula.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.LocalSoliton

open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- Constructed local flow data, retaining the actual complete extension and the
actual relatively compact part of the original chart. No Ricci-flow equation is
assumed in these data. -/
structure LocalGradientPatch (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (p : M) where
  X : (x : M) → TangentSpace I x
  smoothX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M))
  completeX : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X
  U : TopologicalSpace.Opens M
  base_mem : p ∈ U
  compact_closure : IsCompact (closure (U : Set M))
  closure_in_chart : closure (U : Set M) ⊆ (chartAt H p).source
  δ : ℝ
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 2
  time_negative : ∀ t ∈ Metric.ball (-1 : ℝ) δ, t < 0
  gradient_agreement : ∀ t ∈ Metric.ball (-1 : ℝ) δ, ∀ x : U,
    X =ᶠ[𝓝 (negativeTimeDiffeomorph X smoothX completeX t x)]
      (fun y => gradFun (I := I) g f y)

/-- The local flow data exist without metric completeness or soliton completeness. -/
def localGradientPatch (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M) :
    LocalGradientPatch g f p := by
  classical
  apply Classical.choice
  obtain ⟨X, hX, _, hs, hc⟩ := exists_complete_gradient_extension g f p
  obtain ⟨U, hp, hcompact, hchart, δ, hδ, hδle, hgrad⟩ :=
    exists_fixed_gradient_flow_patch g f p X hX hc hs
  exact ⟨⟨X, hX, hc, U, hp, hcompact, hchart, δ, hδ, hδle,
    fun t ht => (hgrad t ht).1, fun t ht => (hgrad t ht).2⟩⟩

namespace LocalGradientPatch

variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {p : M}
  (P : LocalGradientPatch g f p)

/-- The smooth ambient diffeomorphism, with its actual smooth inverse retained. -/
def flow (t : ℝ) : Diffeomorph I I M M ∞ :=
  negativeTimeDiffeomorph P.X P.smoothX P.completeX t

/-- The local canonical metric on the fixed chart. -/
def metric (t : ℝ) : SmoothRiemannianMetric I P.U :=
  (negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U

@[simp] theorem flow_neg_one : P.flow (-1) = Diffeomorph.refl I M ∞ := by
  exact negativeTimeDiffeomorph_neg_one P.X P.smoothX P.completeX

theorem flow_joint {t : ℝ} (ht : t < 0) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => P.flow q.1 q.2) (t, x) :=
  negativeTimeDiffeomorph_joint P.X P.smoothX P.completeX ht x

/-- On the fixed product neighborhood this is the actual gradient flow with the
logarithmic physical-time change, rather than only the flow of its extension. -/
theorem gradientFlowODE {t : ℝ} (ht : t ∈ Metric.ball (-1 : ℝ) P.δ) (x : P.U) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => P.flow s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((-t)⁻¹ • gradFun (I := I) g f (P.flow t x))) := by
  have h := negativeTimeDiffeomorph_hasMFDerivAt P.X P.smoothX P.completeX
    (P.time_negative t ht) (x : M)
  have heq : P.X (P.flow t x) = gradFun (I := I) g f (P.flow t x) :=
    (P.gradient_agreement t ht x).eq_of_nhds
  exact h.congr_mfderiv (congrArg
    (fun y : TangentSpace I (P.flow t x) =>
      (1 : ℝ →L[ℝ] ℝ).smulRight ((-t)⁻¹ • y)) heq)

theorem inverse_joint {t : ℝ} (ht : t < 0) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (P.flow q.1).symm q.2) (t, x) :=
  negativeTimeDiffeomorph_symm_joint P.X P.smoothX P.completeX ht x

theorem inverse_basepoint_mem : ∀ᶠ t in 𝓝 (-1 : ℝ), (P.flow t).symm p ∈ P.U :=
  eventually_negativeTimeDiffeomorph_symm_mem P.X P.smoothX P.completeX P.U p P.base_mem

theorem basepoint_in_image :
    ∀ᶠ t in 𝓝 (-1 : ℝ), p ∈ Set.range (fun x : P.U => P.flow t x) := by
  filter_upwards [P.inverse_basepoint_mem] with t ht
  exact ⟨⟨(P.flow t).symm p, ht⟩, (P.flow t).apply_symm_apply p⟩

/-- The physical Ricci-flow equation on the whole fixed product neighborhood. -/
theorem ricciFlow (hsol : gradientRicciSoliton (I := I) g f 1)
    {t : ℝ} (ht : t ∈ Metric.ball (-1 : ℝ) P.δ)
    (x : P.U) (v w : TangentSpace I x) :
    HasDerivAt (fun s => (P.metric s).inner x v w)
      (-2 * ricciTensor (P.metric t) x v w) t :=
  negativeTimeMetricFamily_restrict_ricciFlow g f hsol P.X P.smoothX P.completeX P.U
    (P.time_negative t ht) x (P.gradient_agreement t ht x) v w

/-- Smoothness is joint in physical time and space, as a metric bundle section. -/
theorem metric_joint :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × P.U => (⟨q.2, (P.metric q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Metric.ball (-1 : ℝ) P.δ ×ˢ Set.univ) := by
  exact (negativeTime_metric_restrict_joint g P.X P.smoothX P.completeX P.U).mono
    (Set.prod_mono (fun t ht => P.time_negative t ht) Set.Subset.rfl)

theorem metric_inner {t : ℝ} (ht : t ∈ Metric.ball (-1 : ℝ) P.δ)
    (x : P.U) (v w : TangentSpace I x) :
    (P.metric t).inner x v w = (-t) * g.inner (P.flow t x)
      (mfderiv I I (P.flow t : M → M) x (mfderiv I I (Subtype.val : P.U → M) x v))
      (mfderiv I I (P.flow t : M → M) x (mfderiv I I (Subtype.val : P.U → M) x w)) := by
  rw [metric, SmoothRiemannianMetric.restrictOpen_inner,
    negativeTimeMetricFamily_eq P.X P.smoothX P.completeX g (P.time_negative t ht),
    mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  exact negativeTimeMetric_inner P.X P.smoothX P.completeX g (P.time_negative t ht)
    (x : M) v w

@[simp] theorem metric_neg_one : P.metric (-1) = g.restrictOpen P.U := by
  rw [metric, negativeTimeMetricFamily_eq P.X P.smoothX P.completeX g
    (by norm_num : (-1 : ℝ) < 0), negativeTimeMetric,
    negativeTimeDiffeomorph_neg_one, Diffeomorph.pullbackMetric_refl]
  simp only [neg_neg]
  apply congrArg (fun h : SmoothRiemannianMetric I M => h.restrictOpen P.U)
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner]
  ring

theorem local_edist {t : ℝ} (ht : t ∈ Metric.ball (-1 : ℝ) P.δ) (x : P.U) :
    ∃ V ∈ 𝓝 (x : M), ∀ y z : P.U, (y : M) ∈ V → (z : M) ∈ V →
      riemannianEDistOf (P.metric t) y z =
        ENNReal.ofReal (Real.sqrt (-t)) * riemannianEDistOf g (P.flow t y) (P.flow t z) := by
  rw [metric, negativeTimeMetricFamily_eq P.X P.smoothX P.completeX g
    (P.time_negative t ht)]
  exact negativeTimeMetric_restrict_local_edist g P.X P.smoothX P.completeX P.U
    (P.time_negative t ht) x

end LocalGradientPatch

end RicciFlow.VolumeDichotomy.LocalSoliton
