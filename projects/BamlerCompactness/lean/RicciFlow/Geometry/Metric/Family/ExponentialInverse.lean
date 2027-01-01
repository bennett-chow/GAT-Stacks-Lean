/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.Exponential
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Parametric
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.LocalInverse
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Metric.Completeness

/-!
# Local inverse of the canonical metric-family exponential graph

The parameter graph retains time and basepoint. Its fixed-time diagonal
exponential derivative is the invertible map `(dy, dv) ↦ (dy, dy + dv)`.
The existing parameter inverse theorem and the joint exponential germ therefore
produce an actual local inverse. Per-metric instances are confined to the private
fixed-metric derivative proof; the family uses a fixed ambient topology.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open TangentBundle (chartFiberCoord)

namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem canonical_diagExp_hasFDerivAt_zero
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M) :
    HasFDerivAt
      (extChartAt (I.prod I) (p, p) ∘
        (fun u : TangentBundle I M => (u.proj, expMap g u.proj u.snd)) ∘
        (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm)
      (DifferentialGeometry.PhaseFlow.freeDiagCLE (E := E) :
        (E × E) →L[ℝ] (E × E))
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)
        (⟨p, (0 : E)⟩ : TangentBundle I M)) := by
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
  have hd := diagExp_hasFDerivAt_zero_linearEquiv g hEnorm p 1 le_rfl
  change HasFDerivAt
    (extChartAt (I.prod I) (diagExp g hEnorm (⟨p, (0 : E)⟩ : TangentBundle I M)) ∘
      diagExp g hEnorm ∘
      (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)).symm)
    (DifferentialGeometry.PhaseFlow.freeDiagCLE (E := E) :
      (E × E) →L[ℝ] (E × E))
    (extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)
      (⟨p, (0 : E)⟩ : TangentBundle I M)) at hd
  have heq : diagExp g hEnorm =
      fun u : TangentBundle I M => (u.proj, expMap g u.proj u.snd) := by
    funext u
    simp only [diagExp_apply, expMap_eq_expMapIntrinsic g hEnorm]
  have hz : diagExp g hEnorm (⟨p, (0 : E)⟩ : TangentBundle I M) = (p, p) := by
    rw [diagExp_apply]
    exact Prod.ext rfl (expMapIntrinsic_zero g hEnorm p)
  rw [hz, heq] at hd
  exact hd


/-- Actual family graph in one fixed source tangent chart. No inverse producer is assumed. -/
private theorem coordinate_expMap_parameter_graph_local_diffeomorph
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (p : M) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    let C := extChartAt I.tangent (⟨p, (0 : E)⟩ : TangentBundle I M)
    IsLocalDiffeomorphAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ))
      ((I.prod I).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : (E × E) × ℝ =>
        (((C.symm q.1).proj, expMap (g q.2) (C.symm q.1).proj (C.symm q.1).snd), q.2))
      (C (⟨p, (0 : E)⟩ : TangentBundle I M), t₀) := by
  let u₀ : TangentBundle I M := ⟨p, (0 : E)⟩
  let C := extChartAt I.tangent u₀
  let z₀ := C u₀
  let A : (E × E) × ℝ → ℝ × TangentBundle I M := fun q => (q.2, C.symm q.1)
  let α : (E × E) × ℝ → M × M := fun q =>
    ((C.symm q.1).proj, expMap (g q.2) (C.symm q.1).proj (C.symm q.1).snd)
  change IsLocalDiffeomorphAt _ _ ∞ (fun q => (α q, q.2)) (z₀, t₀)
  obtain ⟨W, hW, hzW, hexp, _⟩ :=
    exists_expMap_joint_contMDiffOn_near_zero_of_complete g hJ hcomplete hg p ht₀
  have hu₀ : u₀ ∈ C.source := mem_extChartAt_source (I := I.tangent) u₀
  have hz₀ : z₀ ∈ C.target := C.map_source hu₀
  have hCzero : C.symm z₀ = u₀ := C.left_inv hu₀
  let D : Set ((E × E) × ℝ) := C.target ×ˢ Set.univ
  have hD : IsOpen D := (isOpen_extChartAt_target u₀).prod isOpen_univ
  have hAu : ContMDiffOn (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun q : (E × E) × ℝ => C.symm q.1) D :=
    (contMDiffOn_extChartAt_symm u₀).comp contMDiffOn_fst (fun q hq => hq.1)
  have hA : ContMDiffOn (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod I.tangent) ∞ A D := contMDiffOn_snd.prodMk hAu
  let U := D ∩ A ⁻¹' W
  have hU : IsOpen U := hA.continuousOn.isOpen_inter_preimage hD hW
  have hzU : (z₀, t₀) ∈ U := by
    refine ⟨⟨hz₀, mem_univ _⟩, ?_⟩
    change (t₀, C.symm z₀) ∈ W
    rw [hCzero]
    exact hzW
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
  let V := Metric.ball z₀ δ
  let K := Metric.ball t₀ δ
  have hVK : V ×ˢ K ⊆ U := by
    intro q hq
    apply hδU
    rw [← ball_prod_same]
    exact hq
  have hbase : ContMDiffOn (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : (E × E) × ℝ => (C.symm q.1).proj) (V ×ˢ K) :=
    (contMDiff_proj (TangentSpace I)).comp_contMDiffOn
      (hAu.mono (fun q hq => (hVK hq).1))
  have hα : ContMDiffOn (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ)) (I.prod I) ∞ α
      (V ×ˢ K) :=
    hbase.prodMk (hexp.comp (hA.mono (fun q hq => (hVK hq).1))
      (fun q hq => (hVK hq).2))
  have hslice : ContMDiffAt 𝓘(ℝ, E × E) (I.prod I) ∞
      (fun z => α (z, t₀)) z₀ :=
    ((hα.contMDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩)).comp z₀
      (contMDiffAt_id.prodMk contMDiffAt_const))
  have hαzero : α (z₀, t₀) = (p, p) := by
    change ((C.symm z₀).proj, expMap (g t₀) (C.symm z₀).proj (C.symm z₀).snd) = (p, p)
    rw [hCzero]
    change (p, expMap (g t₀) p (0 : TangentSpace I p)) = (p, p)
    rw [expMap_zero]
  have hchart : MDifferentiableAt (I.prod I) 𝓘(ℝ, E × E)
      (extChartAt (I.prod I) (p, p)) (α (z₀, t₀)) := by
    rw [hαzero]
    exact contMDiffAt_extChartAt.mdifferentiableAt (n := ∞) (by simp)
  have hraw := canonical_diagExp_hasFDerivAt_zero (g t₀) (hcomplete t₀ ht₀) p
  have hrawm : mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E × E)
      ((extChartAt (I.prod I) (p, p)) ∘ (fun z => α (z, t₀))) z₀ =
      (DifferentialGeometry.PhaseFlow.freeDiagCLE (E := E) : (E × E) →L[ℝ] (E × E)) :=
    hraw.hasMFDerivAt.mfderiv
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, E × E) (I.prod I)
      (fun z => α (z, t₀)) z₀) := by
    intro v w hvw
    apply DifferentialGeometry.PhaseFlow.freeDiagCLE.injective
    change (DifferentialGeometry.PhaseFlow.freeDiagCLE (E := E) :
      (E × E) →L[ℝ] (E × E)) v =
        (DifferentialGeometry.PhaseFlow.freeDiagCLE (E := E) :
          (E × E) →L[ℝ] (E × E)) w
    rw [← hrawm, mfderiv_comp z₀ hchart (hslice.mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (I.prod I) 𝓘(ℝ, E × E)
      (extChartAt (I.prod I) (p, p)) (α (z₀, t₀))) hvw
  exact
    DifferentialGeometry.Coordinates.isLocalDiffeomorphAt_parameter_graph_of_slice_mfderiv_injective
      Metric.isOpen_ball (Metric.mem_ball_self hδ)
      Metric.isOpen_ball (Metric.mem_ball_self hδ) hα hinj

/-- The canonical graph `(t, x, v) ↦ (t, x, exp_{g(t),x}(v))` is a local smooth
 diffeomorphism at every zero vector over the open parameter set. The input is
 the actual smooth metric section and pointwise metric completeness. The chosen
 inverse has genuine open source and target neighborhoods and both inverse laws.
 No uniform tube radius is asserted. -/
theorem expMap_parameter_graph_local_diffeomorph
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (p : M) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
      (fun q : ℝ × TangentBundle I M =>
        (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd))
      (t₀, (⟨p, (0 : E)⟩ : TangentBundle I M)) := by
  let u₀ : TangentBundle I M := ⟨p, (0 : E)⟩
  let c := DifferentialGeometry.Topology.PartialDiffeomorph.extendedChart
    (I := I.tangent) u₀
  let e := DifferentialGeometry.Topology.PartialDiffeomorph.prod c
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).toPartialDiffeomorph
  let F : TangentBundle I M × ℝ → (M × M) × ℝ :=
    fun q => ((q.1.proj, expMap (g q.2) q.1.proj q.1.snd), q.2)
  have hu₀ : u₀ ∈ c.source := mem_extChartAt_source (I := I.tangent) u₀
  have htarget : (c u₀, t₀) ∈ e.target := ⟨c.map_source hu₀, mem_univ _⟩
  have heinv : IsLocalDiffeomorphAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ))
      (I.tangent.prod 𝓘(ℝ, ℝ)) ∞ e.symm (c u₀, t₀) :=
    e.symm.isLocalDiffeomorphAt _ _ ∞ htarget
  have hcoord := coordinate_expMap_parameter_graph_local_diffeomorph g hJ hcomplete hg p ht₀
  change IsLocalDiffeomorphAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, ℝ))
    ((I.prod I).prod 𝓘(ℝ, ℝ)) ∞ (F ∘ e.symm) (c u₀, t₀) at hcoord
  have hFlocal := DifferentialGeometry.isLocalDiffeomorphAt_of_comp hcoord heinv
  have hezero : e.symm (c u₀, t₀) = (u₀, t₀) := by
    change (c.symm (c u₀), t₀) = (u₀, t₀)
    exact Prod.ext (c.left_inv hu₀) rfl
  rw [hezero] at hFlocal
  let σ := Diffeomorph.prodComm 𝓘(ℝ, ℝ) I.tangent ℝ (TangentBundle I M) ∞
  let τ := Diffeomorph.prodComm (I.prod I) 𝓘(ℝ, ℝ) (M × M) ℝ ∞
  have hpre : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I.tangent)
      ((I.prod I).prod 𝓘(ℝ, ℝ)) ∞ (F ∘ σ) (t₀, u₀) :=
    IsLocalDiffeomorphAt.comp _ (P := (M × M) × ℝ)
      (σ.isLocalDiffeomorph (t₀, u₀)) hFlocal
  have hpost := IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (I.prod I))
    (P := ℝ × (M × M)) hpre (τ.isLocalDiffeomorph ((F ∘ σ) (t₀, u₀)))
  exact hpost

end DifferentialGeometry.Geometry.Riemannian.Exponential
