import Continuation.SignatureRadialSmooth.Fundamental
import Continuation.SignatureRadialSmooth.NormalSmooth

/-! Smoothness near the center of the unchanged original spatial radial extension. -/
noncomputable section
open Bundle Manifold Set Filter Metric Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential NormalCoordinates DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- One open neighborhood works for every initial vector in the original radial extension. -/
theorem exists_radialTransportSection_contMDiffOn_neighborhood
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ η : TangentSpace I p,
        ContMDiffOn I I.tangent ∞ (T% (radialTransportSection g p η)) U := by
  obtain ⟨V, hVo, hpV, -, hV⟩ := exists_normalChartAt_contMDiffOn_infty g p
  obtain ⟨Φ, hΦ, -, -, hchoice⟩ := exists_contDiffOn_radial_transport_fundamental g p
  let U := V ∩ radialTransportSectionDomain g p
  let e := trivializationAt E (TangentSpace I) p
  have h₁ : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have he (y : M) (hy : y ∈ U) : y ∈ e.baseSet := by
    change y ∈ (trivializationAt E (TangentSpace I) p).baseSet
    rw [DifferentialGeometry.Tensor.Coordinates.trivializationAt_baseSet_eq_chartAt_source]
    exact exp_target_sub_chart g p hy.2.1
  refine ⟨U, hVo.inter (radialTransportSectionDomain_isOpen g p),
    ⟨hpV, mem_radialTransportSectionDomain_self g p⟩, inter_subset_right, fun η => ?_⟩
  let z : E := e.continuousLinearMapAt ℝ p η
  have hparam : ContMDiffOn I 𝓘(ℝ, E × ℝ) ∞ (fun y => (normalChartAt g p y, (1 : ℝ))) U :=
    (hV.mono inter_subset_left).prodMk_space contMDiffOn_const
  have hm : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y => Φ (normalChartAt g p y) 1 z) U := by
    have h := hΦ.contMDiffOn.comp hparam (fun y hy =>
      ⟨by simpa only [mem_ball, dist_zero_right] using hy.2.2, h₁⟩)
    exact h.clm_apply contMDiffOn_const
  apply (e.contMDiffOn_iff (fun y hy => e.mem_source.mpr (he y hy))).mpr
  refine ⟨contMDiffOn_id, hm.congr ?_⟩
  intro y hy
  have hcond : y ∈ (normalChartAt g p).source ∧
      ‖normalChartAt g p y‖ < radialRadius g p := hy.2
  let v : E := normalChartAt g p y
  have hbase : expMap g p (show TangentSpace I p from (1 : ℝ) • v) = y := by
    rw [one_smul, ← normalChartAt_symm_apply g p ((normalChartAt g p).map_source hcond.1)]
    exact normalChartAt_left_inv g p hcond.1
  have hval : radialTransportSection g p η y =
      radialParallelTransportSection g p (v := v) hcond.2 η 1 := by
    simp only [radialTransportSection, dite_eq_left hcond]
    with_unfolding_all rfl
  have hc := hchoice v hcond.2 η 1 h₁
  rw [hbase] at hc
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ (he y hy), hval, hc]
  exact e.continuousLinearMapAt_symmL (he y hy) _

/-- The original spatial radial section is smooth on a neighborhood inside its original domain. -/
theorem radialTransportSection_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) (η : TangentSpace I p) :
    ∃ U : Set M, U ∈ 𝓝 p ∧ U ⊆ radialTransportSectionDomain g p ∧
      ContMDiffOn I I.tangent ∞ (T% (radialTransportSection g p η)) U := by
  obtain ⟨U, ho, hp, hsub, hs⟩ := exists_radialTransportSection_contMDiffOn_neighborhood g p
  exact ⟨U, ho.mem_nhds hp, hsub, hs η⟩

/-- The original spatial radial section is smooth at its center. -/
theorem radialTransportSection_contMDiffAt_center
    (g : SmoothRiemannianMetric I M) (p : M) (η : TangentSpace I p) :
    ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p η)) p := by
  obtain ⟨U, hp, -, hs⟩ := radialTransportSection_contMDiffOn g p η
  exact hs.contMDiffAt hp

end DifferentialGeometry.Geometry.Riemannian.Variation
