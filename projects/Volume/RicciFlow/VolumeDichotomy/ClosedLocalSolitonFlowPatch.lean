/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonFlowVariation

/-! # A fixed relatively compact gradient-flow patch

Choose one part of the original chart and one time interval about -1 on which
the extension is the actual gradient along every trajectory. Restriction gives
the local Ricci equation and the intrinsic slice local-distance formula.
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

/-- One relatively compact part of the original chart and one physical time interval
work simultaneously for all trajectories starting in that part. -/
theorem exists_fixed_gradient_flow_patch
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (hsame : X =ᶠ[𝓝 p] (fun x => gradFun (I := I) g f x)) :
    ∃ U : TopologicalSpace.Opens M, p ∈ U ∧ IsCompact (closure (U : Set M)) ∧
      closure (U : Set M) ⊆ (chartAt H p).source ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        ∀ t ∈ Metric.ball (-1 : ℝ) δ, t < 0 ∧
          ∀ x : U, X =ᶠ[𝓝 (negativeTimeDiffeomorph X hX hcomplete t x)]
            (fun y => gradFun (I := I) g f y) := by
  classical
  obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.mp hsame
  have hΦ := (negativeTimeDiffeomorph_joint X hX hcomplete
    (by norm_num : (-1 : ℝ) < 0) p).continuousAt
  have hpV' : negativeTimeDiffeomorph X hX hcomplete (-1) p ∈ V := by
    rw [negativeTimeDiffeomorph_neg_one]
    exact hpV
  have hpre := hΦ.preimage_mem_nhds (hVo.mem_nhds hpV')
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hS
  have hT' : T ∩ (chartAt H p).source ∈ 𝓝 p :=
    inter_mem hT ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))
  obtain ⟨κ, _, hκ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp hT'
  let U : TopologicalSpace.Opens M :=
    ⟨Function.support κ, isOpen_compl_singleton.preimage κ.continuous⟩
  have hUc : IsCompact (closure (U : Set M)) := κ.hasCompactSupport
  have hUsub : closure (U : Set M) ⊆ (chartAt H p).source :=
    fun x hx => (hκ hx).2
  refine ⟨U, κ.c_mem_support, hUc, hUsub, min ε (1 / 2),
    lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro t ht
  have htε : t ∈ Metric.ball (-1 : ℝ) ε :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp ht).trans_le (min_le_left _ _))
  have htδ : |t + 1| < min ε (1 / 2 : ℝ) := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_neg_eq_add] using ht
  have htneg : t < 0 := by
    have h := (abs_lt.mp htδ).2
    have hh := min_le_right ε (1 / 2 : ℝ)
    linarith
  refine ⟨htneg, ?_⟩
  intro x
  have hxT : (x : M) ∈ T := (hκ (subset_closure x.property)).1
  have himage : negativeTimeDiffeomorph X hX hcomplete t x ∈ V :=
    hST (show ((t, (x : M)) : ℝ × M) ∈ S ×ˢ T from ⟨hεS htε, hxT⟩)
  filter_upwards [hVo.mem_nhds himage] with y hy
  exact hVsub hy

/-- On the fixed patch the ambient canonical metric restricts to an actual local
Ricci flow. This statement does not require completeness of the soliton metric. -/
theorem negativeTimeMetricFamily_restrict_ricciFlow
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton (I := I) g f 1)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (U : TopologicalSpace.Opens M) {t : ℝ} (ht : t < 0) (x : U)
    (hsame : X =ᶠ[𝓝 (negativeTimeDiffeomorph X hX hcomplete t x)]
      (fun y => gradFun (I := I) g f y)) (v w : TangentSpace I x) :
    HasDerivAt
      (fun s => ((negativeTimeMetricFamily X hX hcomplete g s).restrictOpen U).inner x v w)
      (-2 * ricciTensor ((negativeTimeMetricFamily X hX hcomplete g t).restrictOpen U)
        x v w) t := by
  have h := negativeTimeMetricFamily_ricciFlow_at X hX hcomplete g f hsol ht
    (x : M) hsame (mfderiv I I (Subtype.val : U → M) x v)
      (mfderiv I I (Subtype.val : U → M) x w)
  simpa only [SmoothRiemannianMetric.restrictOpen_inner,
    DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
    mfderiv_subtype_val_apply] using h

/-- The intrinsic restricted-slice distance has the canonical scaling formula
near each point. It is not asserted for remote pairs in the patch. -/
theorem negativeTimeMetric_restrict_local_edist
    (g : SmoothRiemannianMetric I M)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (U : TopologicalSpace.Opens M) {t : ℝ} (ht : t < 0) (p : U) :
    ∃ V ∈ 𝓝 (p : M), ∀ x y : U, (x : M) ∈ V → (y : M) ∈ V →
      riemannianEDistOf ((negativeTimeMetric X hX hcomplete g t ht).restrictOpen U) x y =
        ENNReal.ofReal (Real.sqrt (-t)) *
          riemannianEDistOf g (negativeTimeDiffeomorph X hX hcomplete t x)
            (negativeTimeDiffeomorph X hX hcomplete t y) := by
  let : RegularSpace M := by
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro q W hW
    obtain ⟨κ, _, hκ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) q).mem_iff.mp hW
    exact ⟨tsupport κ, κ.tsupport_mem_nhds, isClosed_tsupport κ, hκ⟩
  obtain ⟨V, hV, heq⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
      (negativeTimeMetric X hX hcomplete g t ht) U p
  refine ⟨V, hV, ?_⟩
  intro x y hx hy
  rw [heq x y hx hy, negativeTimeMetric_edist]

end RicciFlow.VolumeDichotomy.LocalSoliton
