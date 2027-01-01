/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.LocalParameterFlow
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness
import DifferentialGeometry.Geometry.Geodesic.Flow.ChartPhase
import DifferentialGeometry.Geometry.Exponential.Variation.Smoothness
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Metric.Completeness

/-!
# Joint canonical exponential germs for a smooth metric family

The public input is the actual joint metric bilinear-form section. A localized
parameter flow of the canonical geodesic spray is identified with the actual
exponential map. The result retains true exponential-domain membership.
No uniform radius or inverse exponential is asserted here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

section ChartFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual geodesic phase field varies jointly smoothly with the metric time,
base coordinates and velocity. All ambient norms stay fixed. -/
private theorem chartPhaseVF_joint_contDiffAt
    (g : ℝ → SmoothRiemannianMetric I M) (α : M) {J : Set ℝ}
    (hgram : chartGramFamilyJointSmoothOn g α J)
    {t : ℝ} {z : E × E} (ht : t ∈ J)
    (hz : z.1 ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (E × E) => chartPhaseVF (g p.1) α p.2) (t, z) := by
  classical
  have hΓ (i j k : Fin (Module.finrank ℝ E)) :
      ContDiffAt ℝ ∞ (fun p : ℝ × (E × E) =>
        chartChristoffel (g p.1) α i j k p.2.1) (t, z) :=
    (chartChristoffel_joint_contDiffAt g α hgram i j k ht hz).comp (t, z)
      (f := fun p : ℝ × (E × E) => (p.1, p.2.1))
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst))
  have hc (i : Fin (Module.finrank ℝ E)) :
      ContDiffAt ℝ ∞ (fun p : ℝ × (E × E) => chartCoord (E := E) i p.2.2) (t, z) :=
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap
      |>.contDiff.contDiffAt.comp
      (t, z) contDiffAt_snd.snd
  unfold chartPhaseVF chartChristoffelContraction
  refine contDiffAt_snd.snd.prodMk (ContDiffAt.neg ?_)
  exact ContDiffAt.sum fun k _ => (ContDiffAt.sum fun i _ =>
    ContDiffAt.sum fun j _ => ((hΓ i j k).mul (hc i)).mul (hc j)).smul contDiffAt_const

/-- Genuine smooth metric bundle data imply the chart-level hypotheses above.
The parameter interval is open, so no two-sided derivative is inferred from a
within derivative at a closed-slab endpoint. -/
private theorem gram_of_joint_metric
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (α : M) :
    chartGramFamilyJointSmoothOn g α J := by
  intro i j t x ht hx
  exact ((chartGramOnE_joint_contDiffOn g J hg α i j).mono
    (Set.prod_mono_right interior_subset)).contDiffAt
      ((hJ.prod isOpen_interior).mem_nhds ⟨ht, hx⟩)


/-- A local jointly smooth flow of the actual chart geodesic spray for a varying
metric, with metric time frozen along the ODE and the base coordinate retained
inside the chart. -/
private theorem local_metric_family_phase_flow
    (g : ℝ → SmoothRiemannianMetric I M) (α : M) {J : Set ℝ}
    (hJ : IsOpen J) (hgram : chartGramFamilyJointSmoothOn g α J)
    {t : ℝ} {z : E × E} (ht : t ∈ J)
    (hz : z.1 ∈ interior (extChartAt I α).target) :
    ∃ (rP rX ε : ℝ) (Φ : ℝ × (E × E) × ℝ → E × E),
      0 < rP ∧ 0 < rX ∧ 0 < ε ∧
      (∀ p ∈ Metric.ball t rP, ∀ x ∈ Metric.ball z rX, Φ (p, x, 0) = x) ∧
      (∀ p ∈ Metric.ball t rP, ∀ x ∈ Metric.ball z rX,
        ∀ s ∈ Ioo (-ε) ε,
          (p ∈ J ∧ (Φ (p, x, s)).1 ∈ interior (extChartAt I α).target) ∧
          HasDerivAt (fun u => Φ (p, x, u)) (chartPhaseVF (g p) α (Φ (p, x, s))) s) ∧
      ContDiffOn ℝ ∞ Φ (Metric.ball t rP ×ˢ Metric.ball z rX ×ˢ Ioo (-ε) ε) := by
  let U : Set (ℝ × (E × E)) := J ×ˢ interior (extChartAt I α).target ×ˢ Set.univ
  have hU : IsOpen U := hJ.prod (isOpen_interior.prod isOpen_univ)
  have hf : ContDiffOn ℝ ∞ (fun p : ℝ × (E × E) => chartPhaseVF (g p.1) α p.2) U := by
    intro p hp
    exact (chartPhaseVF_joint_contDiffAt g α hgram hp.1 hp.2.1).contDiffWithinAt
  obtain ⟨a, b, c, Φ, ha, hb, hc, hinit, hode, hs⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_local_parametric_flow hU _ hf t z
      ⟨ht, hz, Set.mem_univ _⟩
  exact ⟨a, b, c, Φ, ha, hb, hc, hinit, fun p hp x hx s hs =>
    ⟨⟨(hode p hp x hx s hs).1.1, (hode p hp x hx s hs).1.2.1⟩, (hode p hp x hx s hs).2⟩, hs⟩

end ChartFlow


open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open TangentBundle (chartFiberCoord)

section CompleteMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem expMap_eq_chartFlow_proj_of_complete_metric
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (α : M) (n : ℕ)
    (Φ : (E × E) × ℝ → E × E) (ρ T t' : ℝ)
    (hΦ : 0 < ρ ∧ 0 < T ∧ t' ∈ Set.Ioo (-T) T ∧ 0 < t' ∧
      ContDiffOn ℝ (n : ℕ∞)
        (fun z : E × E => (Φ ((z, t') : (E × E) × ℝ)).1)
        (Metric.ball ((extChartAt I α α, (0 : E)) : E × E) ρ) ∧
      (∀ z ∈ Metric.ball ((extChartAt I α α, (0 : E)) : E × E) ρ,
        Φ ((z, (0 : ℝ)) : (E × E) × ℝ) = z) ∧
      (∀ z ∈ Metric.ball ((extChartAt I α α, (0 : E)) : E × E) ρ,
        ∀ s ∈ Set.Ioo (-T) T,
        HasDerivAt (fun s' : ℝ => Φ ((z, s') : (E × E) × ℝ))
          (chartPhaseVF (I := I) g α (Φ ((z, s) : (E × E) × ℝ))) s) ∧
      (∀ z ∈ Metric.ball ((extChartAt I α α, (0 : E)) : E × E) ρ,
        ∀ s ∈ Set.Icc (-T) T,
        Φ ((z, s) : (E × E) × ℝ) ∈
          (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)))
    (q : M) (hq : q ∈ (chartAt H α).source) (w : TangentSpace I q)
    (hphase : ((extChartAt I α q,
        chartFiberCoord (I := I) α
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) q (t'⁻¹ • w))) : E × E)
      ∈ Metric.ball ((extChartAt I α α, (0 : E)) : E × E) ρ) :
    w ∈ expDomain (I := I) g q ∧
    expMap (I := I) g q w =
      (extChartAt I α).symm
        (Φ (((extChartAt I α q,
            chartFiberCoord (I := I) α
              (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) q (t'⁻¹ • w))) : E × E),
          t') : E × E).1 := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  constructor
  · rw [expDomain_eq_univ_of_completeSpace g hEnorm q]
    exact Set.mem_univ _
  · rw [expMap_eq_expMapIntrinsic g hEnorm q]
    exact expMapIntrinsic_eq_chartFlow_proj_residual g hEnorm α n Φ ρ T t' hΦ q hq w hphase

end CompleteMetric
section JointExponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

/-- A genuine joint smooth germ of the canonical exponential map for a varying
complete metric family. Domain membership rules out the exponential junk value.
No fixed ambient Riemannian metric is imposed on the whole family. -/
private theorem exists_joint_expMap_smooth_near_zero
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (α : M) (hgram : chartGramFamilyJointSmoothOn g α J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∃ W : Set (ℝ × TangentBundle I M), IsOpen W ∧
      (t₀, (⟨α, (0 : E)⟩ : TangentBundle I M)) ∈ W ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I ∞
        (fun p : ℝ × TangentBundle I M => expMap (g p.1) p.2.proj p.2.snd) W ∧
      ∀ p ∈ W, p.1 ∈ J ∧ p.2.snd ∈ expDomain (g p.1) p.2.proj := by
  let z₀ : E × E := (extChartAt I α α, 0)
  have hz₀ : z₀.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless
      α (mem_extChartAt_target α)
  obtain ⟨rP, rX, ε, Φ, hrP, hrX, hε, hinit, hode, hsmooth⟩ :=
    local_metric_family_phase_flow g α hJ hgram ht₀ hz₀
  let h : ℝ := ε / 4
  let T : ℝ := ε / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hhT : h ∈ Ioo (-T) T := by dsimp [h, T]; constructor <;> linarith
  have hhε : h ∈ Ioo (-ε) ε := by dsimp [h]; constructor <;> linarith
  have hTε : Icc (-T) T ⊆ Ioo (-ε) ε := by
    intro s hs; dsimp [T] at hs; constructor <;> linarith [hs.1, hs.2]
  let u₀ : TangentBundle I M := ⟨α, (0 : E)⟩
  let C := extChartAt I.tangent u₀
  let U₀ : Set (ℝ × TangentBundle I M) := Metric.ball t₀ rP ×ˢ C.source
  let D := Metric.ball t₀ rP ×ˢ Metric.ball z₀ rX ×ˢ Ioo (-ε) ε
  let A : ℝ × TangentBundle I M → ℝ × (E × E) × ℝ :=
    fun p => (p.1, ((C p.2).1, h⁻¹ • (C p.2).2), h)
  have hU₀ : IsOpen U₀ := by
    simpa only [U₀, C, extChartAt_source] using
      Metric.isOpen_ball.prod (chartAt (ModelProd H E) u₀).open_source
  have hD : IsOpen D := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod isOpen_Ioo)
  have hC : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, E × E) ∞
      (fun p : ℝ × TangentBundle I M => C p.2) U₀ :=
    (contMDiffOn_extChartAt (I := I.tangent) (x := u₀)).comp contMDiffOn_snd
      (fun p hp => by
        change p.2 ∈ (chartAt (ModelProd H E) u₀).source
        simpa only [C, extChartAt_source] using hp.2)
  have hCf := (contMDiffOn_prod_module_iff _).mp hC |>.1
  have hCs := (contMDiffOn_prod_module_iff _).mp hC |>.2
  have hcoef : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) ∞
      (fun _ : ℝ × TangentBundle I M => h⁻¹) U₀ := contMDiffOn_const
  have hA : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ × (E × E) × ℝ) ∞ A U₀ :=
    contMDiffOn_fst.prodMk_space
      ((hCf.prodMk_space (hcoef.smul hCs)).prodMk_space contMDiffOn_const)
  let W := U₀ ∩ A ⁻¹' D
  have hW : IsOpen W := hA.continuousOn.isOpen_inter_preimage hU₀ hD
  have hCzero : C u₀ = z₀ := by
    change extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M)
      (⟨α, (0 : E)⟩ : TangentBundle I M) = (extChartAt I α α, 0)
    rw [TangentBundle.extChartAt_tangent_zero_apply_chartFiber (I := I) α
      (p := (⟨α, (0 : E)⟩ : TangentBundle I M)) (mem_chart_source H α),
      TangentBundle.chartFiberCoord_self_zero]
  have hWzero : (t₀, u₀) ∈ W := by
    refine ⟨⟨Metric.mem_ball_self hrP, mem_extChartAt_source (I := I.tangent) u₀⟩, ?_⟩
    change (t₀, ((C u₀).1, h⁻¹ • (C u₀).2), h) ∈ D
    rw [hCzero]
    exact ⟨Metric.mem_ball_self hrP,
      by simpa only [z₀, smul_zero] using (Metric.mem_ball_self (x := z₀) hrX), hhε⟩
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, E) ∞
      (fun p => (Φ (A p)).1) W :=
    hsmooth.fst.contMDiffOn.comp (hA.mono inter_subset_left) (fun p hp => hp.2)
  have htarget : MapsTo (fun p => (Φ (A p)).1) W (extChartAt I α).target := by
    intro p hp
    exact interior_subset (hode p.1 hp.2.1 _ hp.2.2.1 h hhε).1.2
  have hrep : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I ∞
      (fun p => (extChartAt I α).symm (Φ (A p)).1) W :=
    (contMDiffOn_extChartAt_symm α).comp hG htarget
  have hbridge : ∀ p ∈ W,
      p.1 ∈ J ∧ p.2.snd ∈ expDomain (g p.1) p.2.proj ∧
      expMap (g p.1) p.2.proj p.2.snd = (extChartAt I α).symm (Φ (A p)).1 := by
    intro p hp
    have ht := (hode p.1 hp.2.1 _ hp.2.2.1 h hhε).1.1
    have hq : p.2.proj ∈ (chartAt H α).source := by
      apply (mem_chartAt_modelProd_zero_source_iff α p.2).mp
      simpa only [C, u₀, extChartAt_source] using hp.1.2
    have hcoord : ((extChartAt I α p.2.proj,
        chartFiberCoord α (TotalSpace.mk' E (E := TangentSpace I) p.2.proj
          (h⁻¹ • p.2.snd))) : E × E) = ((C p.2).1, h⁻¹ • (C p.2).2) := by
      change _ = ((extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) p.2).1,
        h⁻¹ • (extChartAt I.tangent (⟨α, (0 : E)⟩ : TangentBundle I M) p.2).2)
      rw [TangentBundle.extChartAt_tangent_zero_apply_chartFiber (I := I) α hq]
      refine Prod.ext ?_ ?_
      · rfl
      · exact ((trivializationAt E (TangentSpace I) α).linear ℝ
          (by simpa only [TangentBundle.trivializationAt_baseSet] using hq)).2 h⁻¹ p.2.snd
    have hslice : ContDiffOn ℝ (0 : ℕ∞) (fun x : E × E => (Φ (p.1, x, h)).1)
        (Metric.ball z₀ rX) := by
      exact ((hsmooth.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
        (fun x hx => ⟨hp.2.1, hx, hhε⟩)).fst).of_le (by simp)
    have hd := expMap_eq_chartFlow_proj_of_complete_metric (g p.1) (hcomplete p.1 ht) α 0
      (fun q => Φ (p.1, q.1, q.2)) rX T h
      ⟨hrX, hT, hhT, hh, hslice, hinit p.1 hp.2.1,
        fun x hx s hs => (hode p.1 hp.2.1 x hx s (hTε (Ioo_subset_Icc_self hs))).2,
        fun x hx s hs => ⟨(hode p.1 hp.2.1 x hx s (hTε hs)).1.2, Set.mem_univ _⟩⟩
      p.2.proj hq p.2.snd (by rw [hcoord]; exact hp.2.2.1)
    refine ⟨ht, hd.1, ?_⟩
    simpa only [hcoord, A] using hd.2
  refine ⟨W, hW, hWzero, hrep.congr (fun p hp => (hbridge p hp).2.2), ?_⟩
  intro p hp
  exact ⟨(hbridge p hp).1, (hbridge p hp).2.1⟩

/-- The canonical exponential map varies jointly smoothly with metric time, basepoint
and velocity near every point of the zero section. Completeness is explicit for
each metric; the model topology and norms remain fixed throughout the family. -/
theorem exists_expMap_joint_contMDiffOn_near_zero_of_complete
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (α : M) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∃ W : Set (ℝ × TangentBundle I M), IsOpen W ∧
      (t₀, (⟨α, (0 : E)⟩ : TangentBundle I M)) ∈ W ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I ∞
        (fun p : ℝ × TangentBundle I M => expMap (g p.1) p.2.proj p.2.snd) W ∧
      ∀ p ∈ W, p.1 ∈ J ∧ p.2.snd ∈ expDomain (g p.1) p.2.proj :=
  exists_joint_expMap_smooth_near_zero g hJ
    hcomplete α
    (gram_of_joint_metric g hJ hg α) ht₀


omit [SigmaCompactSpace M] in
/-- Compact-manifold consumer with a genuine smooth metric CLM section as input.
Completeness is proved from compactness independently at each metric time. -/
theorem exists_expMap_joint_contMDiffOn_near_zero_of_compact [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (α : M) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∃ W : Set (ℝ × TangentBundle I M), IsOpen W ∧
      (t₀, (⟨α, (0 : E)⟩ : TangentBundle I M)) ∈ W ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I ∞
        (fun p : ℝ × TangentBundle I M => expMap (g p.1) p.2.proj p.2.snd) W ∧
      ∀ p ∈ W, p.1 ∈ J ∧ p.2.snd ∈ expDomain (g p.1) p.2.proj :=
  exists_expMap_joint_contMDiffOn_near_zero_of_complete g hJ
    (fun t _ => RiemannianMetricComplete.of_compact (g t)) hg α ht₀

end JointExponential

end DifferentialGeometry.Geometry.Riemannian.Exponential
