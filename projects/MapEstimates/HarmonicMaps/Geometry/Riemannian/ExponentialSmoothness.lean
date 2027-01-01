/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The reservation applies only to original additions. The cutoff-flow proof is
adapted from DifferentialGeometry at revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342, Geometry/Exponential/Smoothness/Domain.lean,
and remains under Apache License 2.0. See
LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream source is relicensed.
-/
import DifferentialGeometry.Geometry.Exponential.Smoothness.Domain
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Exponential.Variation.Smoothness

/-!
# Joint exponential smoothness on the actual existence domain

The actual cutoff geodesic flow gives joint smoothness of the exponential on
the tangent bundle near every vector where the geodesic exists to unit time.
Completeness supplies existence for the intrinsic exponential. Consequently
the actual diagonal exponential is smooth at all vectors, including nonzero
vectors. No local inverse, endpoint selector, or radius estimate is assumed.
-/

section
noncomputable section
open Bundle Filter Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.ODE
open Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private theorem exists_contMDiff_eq_totalExpMap_nhds
    [I.Boundaryless] [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hv : (show TangentSpace I p from v) ∈ expDomain (I := I) g p) :
    ∃ U : Set (TangentBundle I M), IsOpen U ∧
      (⟨p, v⟩ : TangentBundle I M) ∈ U ∧
      ∃ F : TangentBundle I M → M,
        ContMDiff I.tangent I ∞ F ∧
        (∀ q ∈ U, q.snd ∈ expDomain (I := I) g q.proj) ∧
        (∀ q ∈ U, expMap (I := I) g q.proj q.snd = F q) := by
  classical
  change HasGeodesicAt (I := I) g p v 1 at hv
  obtain ⟨_γ, J, hJ_open, hJ_conn, h0J, h1J, f, _hproj, hf0, hf_on⟩ := hv
  obtain ⟨ε0, hε0_pos, hball0⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  obtain ⟨ε1, hε1_pos, hball1⟩ := Metric.isOpen_iff.mp hJ_open 1 h1J
  let δ : ℝ := min ε0 ε1 / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ₀ : δ < ε0 := by
    dsimp [δ]
    have hmin : min ε0 ε1 ≤ ε0 := min_le_left _ _
    nlinarith
  have hδ₁ : δ < ε1 := by
    dsimp [δ]
    have hmin : min ε0 ε1 ≤ ε1 := min_le_right _ _
    nlinarith
  let c : ℝ := -δ
  let a : ℝ := -δ / 2
  let b : ℝ := 1 + δ / 2
  let d : ℝ := 1 + δ
  have hc_lt_a : c < a := by dsimp [c, a]; linarith
  have ha_lt_zero : a < 0 := by dsimp [a]; linarith
  have hone_lt_b : 1 < b := by dsimp [b]; linarith
  have hb_lt_d : b < d := by dsimp [b, d]; linarith
  have hcJ : c ∈ J := by
    apply hball0
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [c]
    rw [sub_zero, abs_neg, abs_of_nonneg hδ_pos.le]
    exact hδ₀
  have hdJ : d ∈ J := by
    apply hball1
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [d]
    rw [add_sub_cancel_left, abs_of_nonneg hδ_pos.le]
    exact hδ₁
  have hcdJ : Set.Icc c d ⊆ J := hJ_conn.ordConnected.out hcJ hdJ
  have h0cd : (0 : ℝ) ∈ Set.Ioo c d := by
    constructor <;> dsimp [c, d] <;> linarith
  have h0ab : (0 : ℝ) ∈ Set.Ioo a b := by
    constructor <;> linarith
  have h1ab : (1 : ℝ) ∈ Set.Ioo a b := by
    constructor <;> linarith
  let K : Set (TangentBundle I M) := f '' Set.Icc c d
  have hK : IsCompact K :=
    isCompact_Icc.image_of_continuousOn ((hf_on.mono hcdJ).continuousOn)
  obtain ⟨χ, hχ, hχc, hχone⟩ := exists_bump_nhds (I := I.tangent) hK
  change {q : TangentBundle I M | χ q = 1} ∈ 𝓝ˢ K at hχone
  obtain ⟨O, hO_open, hKO, hOχ⟩ := mem_nhdsSet_iff_exists.mp hχone
  let X : (q : TangentBundle I M) → TangentSpace I.tangent q :=
    fun q => χ q • geodesicVectorField (I := I) g q
  have hX : ContMDiff I.tangent I.tangent.tangent ∞
      (fun q : TangentBundle I M =>
        (⟨q, X q⟩ : TangentBundle I.tangent (TangentBundle I M))) := by
    exact hχ.smul_section (contMDiff_geodesicVectorField (I := I) g)
  have hXc : IsCompact (tsupport X) := by
    change HasCompactSupport (χ • geodesicVectorField (I := I) g)
    exact hχc.smul_right
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let hcomplete : ∀ q : TangentBundle I M,
      ∃ η : ℝ → TangentBundle I M, η 0 = q ∧ IsMIntegralCurve η X :=
    exists_globalIntegralCurve_of_compactSupport
      (I := I.tangent) (M := TangentBundle I M) X hX hXc
  have hflow : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun z : ℝ × TangentBundle I M => curveAt X hcomplete z.2 z.1) :=
    contMDiff_curveAt X hX hcomplete
  have hf_X : IsMIntegralCurveOn f X (Set.Ioo c d) := by
    have hf_g := hf_on.mono (Set.Ioo_subset_Icc_self.trans hcdJ)
    intro t ht
    have hftK : f t ∈ K := ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, rfl⟩
    have hχt : χ (f t) = 1 := hOχ (hKO hftK)
    simpa only [X, hχt, one_smul] using hf_g t ht
  let q₀ : TangentBundle I M := ⟨p, v⟩
  have hcut_eq : Set.EqOn (curveAt X hcomplete q₀) f (Set.Ioo c d) := by
    apply isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (t₀ := (0 : ℝ)) h0cd (hX.of_le (by norm_num))
      ((curveAt_integralCurve X hcomplete q₀).isMIntegralCurveOn (Set.Ioo c d)) hf_X
    rw [curveAt_zero, hf0]
  let S : Set (ℝ × TangentBundle I M) :=
    (fun z : ℝ × TangentBundle I M => curveAt X hcomplete z.2 z.1) ⁻¹' O
  have hS_open : IsOpen S := hO_open.preimage hflow.continuous
  have hslice : Set.Icc a b ×ˢ ({q₀} : Set (TangentBundle I M)) ⊆ S := by
    rintro ⟨t, q⟩ ⟨ht, rfl⟩
    have htcd : t ∈ Set.Ioo c d := ⟨lt_of_lt_of_le hc_lt_a ht.1,
      lt_of_le_of_lt ht.2 hb_lt_d⟩
    exact hKO ⟨t, ⟨le_of_lt htcd.1, le_of_lt htcd.2⟩, (hcut_eq htcd).symm⟩
  obtain ⟨W, U₀, _hW_open, hU₀_open, hIccW, hq₀U, hWU⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact (Set.Icc a b))
      (isCompact_singleton : IsCompact ({q₀} : Set (TangentBundle I M))) hS_open hslice
  have hq₀U' : q₀ ∈ U₀ := hq₀U rfl
  let F : TangentBundle I M → M :=
    fun q => (curveAt X hcomplete q 1).proj
  have hF : ContMDiff I.tangent I ∞ F := by
    have hlaunch : ContMDiff I.tangent (𝓘(ℝ, ℝ).prod I.tangent) ∞
        (fun q : TangentBundle I M => ((1 : ℝ), q)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (contMDiff_proj (TangentSpace I)).comp (hflow.comp hlaunch)
  have hnear (q : TangentBundle I M) (hq : q ∈ U₀) :
      q.snd ∈ expDomain (I := I) g q.proj ∧
        expMap (I := I) g q.proj q.snd = F q := by
    let η : ℝ → TangentBundle I M := curveAt X hcomplete q
    have hη_g : IsMIntegralCurveOn η (geodesicVectorField (I := I) g)
        (Set.Ioo a b) := by
      intro t ht
      have hflowO : curveAt X hcomplete q t ∈ O := by
        have hpair : (t, q) ∈ W ×ˢ U₀ :=
          ⟨hIccW ⟨le_of_lt ht.1, le_of_lt ht.2⟩, hq⟩
        exact hWU hpair
      have hχt : χ (η t) = 1 := hOχ hflowO
      have hder := (curveAt_integralCurve X hcomplete q).isMIntegralCurveOn
        (Set.Ioo a b) t ht
      simpa only [η, X, hχt, one_smul] using hder
    have hgeo : IsGeodesicOnWithInitial (I := I) g
        (projectCurve (I := I) η) (Set.Ioo a b) q.proj q.snd := by
      refine ⟨η, (fun _ => rfl), ?_, hη_g⟩
      simp only [η, curveAt_zero]
    have hqdom : q.snd ∈ expDomain (I := I) g q.proj := by
      change HasGeodesicAt (I := I) g q.proj q.snd 1
      exact ⟨projectCurve (I := I) η, Set.Ioo a b, isOpen_Ioo,
        isPreconnected_Ioo, h0ab, h1ab, hgeo⟩
    have heq := maximalGeodesic_eqOn (I := I) g isOpen_Ioo isPreconnected_Ioo h0ab hgeo
    refine ⟨hqdom, ?_⟩
    change maximalGeodesic g q.proj q.snd 1 = (η 1).proj
    exact heq h1ab
  exact ⟨U₀, hU₀_open, hq₀U', F, hF, (fun q hq => (hnear q hq).1),
    (fun q hq => (hnear q hq).2)⟩

/-- The exponential is smooth jointly in its actual base point and initial
vector wherever the geodesic exists through time one. -/
theorem contMDiffAt_totalExpMap_of_mem_expDomain
    [I.Boundaryless] [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (q : TangentBundle I M)
    (hq : q.snd ∈ expDomain (I := I) g q.proj) :
    ContMDiffAt I.tangent I ∞
      (fun z : TangentBundle I M => expMap (I := I) g z.proj z.snd) q := by
  obtain ⟨U, hU, hqU, F, hF, _, heq⟩ :=
    exists_contMDiff_eq_totalExpMap_nhds (I := I) g q.proj hq
  have heq_ev :
      (fun z : TangentBundle I M => expMap (I := I) g z.proj z.snd) =ᶠ[𝓝 q] F :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hqU) (fun z hz => heq z hz)
  exact hF.contMDiffAt.congr_of_eventuallyEq heq_ev

section Complete

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
variable [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- On a complete Riemannian manifold, the actual intrinsic exponential is
smooth jointly on the full tangent bundle, including the zero section. -/
theorem contMDiff_totalExpMapIntrinsic
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) :
    ContMDiff I.tangent I ∞
      (fun z : TangentBundle I M => expMapIntrinsic (I := I) g hEnorm z.proj z.snd) := by
  have hraw : ContMDiff I.tangent I ∞
      (fun z : TangentBundle I M => expMap (I := I) g z.proj z.snd) := by
    intro q
    apply contMDiffAt_totalExpMap_of_mem_expDomain
    rw [expDomain_eq_univ_of_completeSpace g hEnorm]
    exact mem_univ _
  have heq :
      (fun z : TangentBundle I M => expMapIntrinsic (I := I) g hEnorm z.proj z.snd) =
        (fun z : TangentBundle I M => expMap (I := I) g z.proj z.snd) := by
    funext z
    exact (congrFun (expMap_eq_expMapIntrinsic g hEnorm z.proj) z.snd).symm
  rw [heq]
  exact hraw

/-- The diagonal exponential is smooth at every actual tangent vector on a
complete Riemannian manifold, not only along the zero section. -/
theorem contMDiff_diagExp_of_completeSpace
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) :
    ContMDiff I.tangent (I.prod I) ∞ (diagExp (I := I) g hEnorm) := by
  exact (contMDiff_proj (TangentSpace I)).prodMk
    (contMDiff_totalExpMapIntrinsic g hEnorm)

end Complete
end DifferentialGeometry.Geometry.Riemannian.Exponential

end
end

noncomputable section
open Bundle Filter Function Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual unit-time existence domain is open in the full tangent bundle.
This is the domain projection of the existing local cutoff-flow construction. -/
theorem isOpen_totalExpDomain (g : SmoothRiemannianMetric I M) :
    IsOpen {q : TangentBundle I M | q.snd ∈ expDomain (I := I) g q.proj} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨U, hU, hqU, _, _, hdom, _⟩ :=
    exists_contMDiff_eq_totalExpMap_nhds (I := I) g q.proj hq
  exact Filter.mem_of_superset (hU.mem_nhds hqU) hdom

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
