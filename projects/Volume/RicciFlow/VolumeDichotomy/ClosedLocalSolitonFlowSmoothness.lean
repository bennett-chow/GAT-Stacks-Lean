/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonFlowVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Solution
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # Joint smoothness of the local canonical metric

Prove joint smoothness of the negative-time pullback metric, both in smooth
frames and as a bundle-valued metric section, including restriction to a fixed
open chart.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.LocalSoliton

open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem spatial_lift_contMDiffOn
    (Y : (x : M) → TangentSpace I x) {u : Set M} (K : Set Real)
    (hY : ContMDiffOn I (I.prod 𝓘(Real, E)) ∞
      (fun x : M => TotalSpace.mk' E x (Y x)) u) :
    ContMDiffOn (𝓘(Real, Real).prod I)
      ((𝓘(Real, Real).prod I).prod 𝓘(Real, Real × E)) ∞
      (fun q : Real × M =>
        (⟨q, ((0 : Real), Y q.2)⟩ : TangentBundle (𝓘(Real, Real).prod I) (Real × M)))
      (K ×ˢ u) := by
  have hzero : ContMDiffOn (𝓘(Real, Real).prod I)
      (𝓘(Real, Real).prod 𝓘(Real, Real)) ∞
      (fun q : Real × M => (⟨q.1, (0 : Real)⟩ : TangentBundle 𝓘(Real, Real) Real))
      (K ×ˢ u) :=
    ((contMDiff_zeroSection Real
      (TangentSpace 𝓘(Real, Real) : Real → Type _)).comp contMDiff_fst).contMDiffOn
  have hv := hY.comp
    (contMDiffOn_snd (I := 𝓘(Real, Real)) (s := K ×ˢ u))
    (fun q hq => hq.2)
  exact (contMDiff_equivTangentBundleProd_symm
    (I := 𝓘(Real, Real)) (I' := I) (M := Real) (M' := M)
    (n := (∞ : WithTop ℕ∞))).comp_contMDiffOn (hzero.prodMk hv)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem spatial_pushforward_contMDiffOn
    (Phi : Real × M → M) (U : Set Real) (hU : IsOpen U)
    (hPhi : ContMDiffOn (𝓘(Real, Real).prod I) I ∞ Phi (U ×ˢ Set.univ))
    (Y : (x : M) → TangentSpace I x) {u : Set M}
    (hY : ContMDiffOn I (I.prod 𝓘(Real, E)) ∞
      (fun x : M => TotalSpace.mk' E x (Y x)) u) :
    ContMDiffOn (𝓘(Real, Real).prod I) (I.prod 𝓘(Real, E)) ∞
      (fun q : Real × M => TotalSpace.mk' E (Phi q)
        (mfderiv I I (fun x => Phi (q.1, x)) q.2 (Y q.2))) (U ×ˢ u) := by
  have hOpen := hU.prod (isOpen_univ : IsOpen (Set.univ : Set M))
  have htan := hPhi.contMDiffOn_tangentMapWithin (m := (∞ : WithTop ℕ∞))
    (by simp) hOpen.uniqueMDiffOn
  have hinput := spatial_lift_contMDiffOn (I := I) Y U hY
  have hcomp := htan.comp hinput (fun q hq => ⟨hq.1, mem_univ q.2⟩)
  refine hcomp.congr ?_
  intro q hq
  have hPhiAt : MDifferentiableAt (𝓘(Real, Real).prod I) I Phi q :=
    ((hPhi q ⟨hq.1, mem_univ q.2⟩).contMDiffAt
      (hOpen.mem_nhds ⟨hq.1, mem_univ q.2⟩)).mdifferentiableAt (by simp)
  change TotalSpace.mk' E (Phi q)
      (mfderiv I I (fun x => Phi (q.1, x)) q.2 (Y q.2)) =
    tangentMapWithin (𝓘(Real, Real).prod I) I Phi (U ×ˢ Set.univ)
      (⟨q, (0, Y q.2)⟩ : TangentBundle (𝓘(Real, Real).prod I) (Real × M))
  have hwithin := tangentMapWithin_eq_tangentMap
    (I := 𝓘(Real, Real).prod I) (I' := I) (f := Phi)
    (p := (⟨q, (0, Y q.2)⟩ : TangentBundle (𝓘(Real, Real).prod I) (Real × M)))
    (hOpen.uniqueMDiffOn q ⟨hq.1, mem_univ q.2⟩) hPhiAt
  have heq : mfderiv (𝓘(Real, Real).prod I) I Phi q (0, Y q.2) =
      mfderiv I I (fun x => Phi (q.1, x)) q.2 (Y q.2) := by
    have hsplit := mfderiv_prod_eq_add_apply
      (I := 𝓘(Real, Real)) (I' := I) (I'' := I)
      (f := Phi) (p := q) (v := (0, Y q.2)) hPhiAt
    have hz := (mfderiv 𝓘(Real, Real) I (fun z => Phi (z, q.2)) q.1).map_zero
    exact hsplit.trans ((congrArg
      (fun a : TangentSpace I (Phi q) =>
        a + mfderiv I I (fun x => Phi (q.1, x)) q.2 (Y q.2)) hz).trans (zero_add _))
  exact (congrArg (TotalSpace.mk' E (Phi q)) heq.symm).trans hwithin.symm


private theorem negativeTime_pushforward_contMDiffOn
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (Y : (x : M) → TangentSpace I x) {u : Set M}
    (hY : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) u) :
    ContMDiffOn (𝓘(Real, Real).prod I) I.tangent ∞
      (fun q : Real × M => TotalSpace.mk' E
        (negativeTimeDiffeomorph X hX hcomplete q.1 q.2)
        (mfderiv I I (negativeTimeDiffeomorph X hX hcomplete q.1 : M → M) q.2 (Y q.2)))
      (Iio (0 : Real) ×ˢ u) := by
  apply spatial_pushforward_contMDiffOn
    (fun q => negativeTimeDiffeomorph X hX hcomplete q.1 q.2) (Iio 0) isOpen_Iio
    (fun q hq => (negativeTimeDiffeomorph_joint X hX hcomplete hq.1 q.2).contMDiffWithinAt)
    Y hY

theorem negativeTime_metric_frame_contMDiffOn
    (g : SmoothRiemannianMetric I M)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (Y Z : (x : M) → TangentSpace I x) {u : Set M}
    (hY : ContMDiffOn I (I.prod 𝓘(Real, E)) ∞
      (fun x : M => TotalSpace.mk' E x (Y x)) u)
    (hZ : ContMDiffOn I (I.prod 𝓘(Real, E)) ∞
      (fun x : M => TotalSpace.mk' E x (Z x)) u) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M =>
        (negativeTimeMetricFamily X hX hcomplete g q.1).inner
          q.2 (Y q.2) (Z q.2))
      (Iio (0 : Real) ×ˢ u) := by
  let Phi : Real × M → M := fun q =>
    negativeTimeDiffeomorph X hX hcomplete q.1 q.2
  have hPhi : ContMDiffOn (𝓘(Real, Real).prod I) I ∞ Phi
      (Iio (0 : Real) ×ˢ u) := by
    intro q hq
    exact (negativeTimeDiffeomorph_joint X hX hcomplete hq.1 q.2).contMDiffWithinAt
  have hg := g.contMDiff.comp_contMDiffOn hPhi
  have hpushY := negativeTime_pushforward_contMDiffOn X hX hcomplete Y hY
  have hpushZ := negativeTime_pushforward_contMDiffOn X hX hcomplete Z hZ
  have happ := ContMDiffOn.clm_bundle_apply₂
    (F₁ := E) (F₂ := E) (F₃ := Real)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M Real)
    (b := Phi) hg hpushY hpushZ
  have hscalar : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => g.inner (Phi q)
        (mfderiv I I
          (negativeTimeDiffeomorph X hX hcomplete q.1 : M → M) q.2 (Y q.2))
        (mfderiv I I
          (negativeTimeDiffeomorph X hX hcomplete q.1 : M → M) q.2 (Z q.2)))
      (Iio (0 : Real) ×ˢ u) := by
    intro q hq
    have h := happ q hq
    rw [contMDiffWithinAt_totalSpace] at h
    exact h.2
  have hscale : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => -q.1)
      (Iio (0 : Real) ×ˢ u) :=
    contMDiffOn_fst.neg
  refine (hscale.mul hscalar).congr ?_
  intro q hq
  rw [negativeTimeMetricFamily_eq X hX hcomplete g hq.1]
  rfl

theorem negativeTime_metric_chartGram_contMDiffOn
    (g : SmoothRiemannianMetric I M)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (x : M) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => chartGramMatrix (I := I)
        (negativeTimeMetricFamily X hX hcomplete g q.1) x q.2 i j)
      (Iio (0 : Real) ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) := by
  exact negativeTime_metric_frame_contMDiffOn g X hX hcomplete
    (chartBasisVecFiber (I := I) x i) (chartBasisVecFiber (I := I) x j)
    (chartBasisVec_contMDiffOn (I := I) x i)
    (chartBasisVec_contMDiffOn (I := I) x j)

theorem negativeTime_metric_coeff_contDiffOn
    (g : SmoothRiemannianMetric I M)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (x : M) (v w : TangentSpace I x) :
    ContDiffOn Real ∞
      (fun t : Real =>
        (negativeTimeMetricFamily X hX hcomplete g t).inner x v w)
      (Iio (0 : Real)) := by
  have hframe := negativeTime_metric_frame_contMDiffOn (u := Set.univ) g X hX hcomplete
    (smoothExtensionTangent (I := I) x v) (smoothExtensionTangent (I := I) x w)
    (smoothExtensionTangent_contMDiff (I := I) x v).contMDiffOn
    (smoothExtensionTangent_contMDiff (I := I) x w).contMDiffOn
  have hcurve : ContMDiffOn 𝓘(Real, Real) (𝓘(Real, Real).prod I) ∞
      (fun t : Real => (t, x)) (Iio (0 : Real)) :=
    contMDiffOn_id.prodMk contMDiffOn_const
  have h := hframe.comp hcurve (fun t ht => ⟨ht, mem_univ x⟩)
  simpa only [Function.comp_def, smoothExtensionTangent_eq] using h.contDiffOn

theorem negativeTime_metricFamilySmoothOn
    (g : SmoothRiemannianMetric I M)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (D : RealTimeInterval) (hD : D.carrier ⊆ Iio (0 : Real)) :
    MetricFamilySmoothOn (I := I) D
      (negativeTimeMetricFamily X hX hcomplete g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x v w
    exact (negativeTime_metric_coeff_contDiffOn g X hX hcomplete x v w).mono
      (D.regular_subset.trans hD)
  · intro x v w
    have h := negativeTime_metric_coeff_contDiffOn g X hX hcomplete x v w
    exact h.continuousOn.mono hD
  · apply metricTensorCont_of_chartGram
    intro x i j
    have h := (negativeTime_metric_chartGram_contMDiffOn g X hX hcomplete x i j).continuousOn
    have hincl : ContinuousOn
        (fun q : {t : Real // t ∈ D.carrier} × M => ((q.1 : Real), q.2))
        {q : {t : Real // t ∈ D.carrier} × M |
          q.2 ∈ (trivializationAt E (TangentSpace I) x).baseSet} :=
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
    have hc := h.comp hincl (fun q hq => ⟨hD q.1.2, hq⟩)
    simpa only [Function.comp_def] using hc
  · intro Idx _ frame u hframe i j
    exact (negativeTime_metric_frame_contMDiffOn g X hX hcomplete
      (frame i) (frame j) (hframe.contMDiffOn i) (hframe.contMDiffOn j)).mono
      (prod_mono_left (D.regular_subset.trans hD))


/-- Joint smoothness as the actual bundle-valued metric section. -/
theorem negativeTime_metric_joint
    (g : SmoothRiemannianMetric I M)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (negativeTimeMetricFamily X hX hcomplete g q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Iio (0 : ℝ) ×ˢ Set.univ) := by
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on
  intro x i j
  exact negativeTime_metric_chartGram_contMDiffOn g X hX hcomplete x i j

/-- Restriction of this joint smooth metric to a fixed open chart remains jointly smooth. -/
theorem negativeTime_metric_restrict_joint
    (g : SmoothRiemannianMetric I M)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (U : TopologicalSpace.Opens M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × U =>
        (⟨q.2, ((negativeTimeMetricFamily X hX hcomplete g q.1).restrictOpen U).inner q.2⟩ :
          TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Iio (0 : ℝ) ×ˢ Set.univ) := by
  let : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by decide)
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on (I := I) (M := U)
    (fun t => (negativeTimeMetricFamily X hX hcomplete g t).restrictOpen U) (Iio 0)
  intro x i j
  apply chartGramMatrix_joint_contMDiffOn_of_pullback
    (negativeTimeMetricFamily X hX hcomplete g) (Iio 0)
    (negativeTime_metric_joint g X hX hcomplete)
    (fun t => (negativeTimeMetricFamily X hX hcomplete g t).restrictOpen U)
    (Subtype.val : U → M) (contMDiff_subtype_val (I := I) (U := U))
  intro t _ y v w
  rw [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply,
    mfderiv_subtype_val_apply]

end RicciFlow.VolumeDichotomy.LocalSoliton
