/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.Composition
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.Whitney
import RicciFlow.CheegerNaber2015.RegularConvergence.LocalComparison

/-! The single glued comparison converges to the identity through second derivatives. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
  {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
local notation "E" => Coordinates n

structure RegularChartFamily.IsSecondLocalComparison (C : RegularChartFamily J N M g)
    (P : ∀ i, M i → N) (O : Set N) : Prop extends C.IsLocalComparison P O where
  second : ∀ j (K : Set E), IsCompact K → K ⊆ ball 0 (C.middle j) → MapsTo (C.model j) K O →
    TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ ((C.model j).symm ∘ P i ∘ C.chart j i)))
      (fun _ => 0) atTop K

theorem RegularChartFamily.HasSecondComparisonJets.retract {C : RegularChartFamily J N M g}
    {d : ℕ} {f : ∀ i, M i → Coordinates d} {H : N → Coordinates d} {r : Coordinates d → N}
    (h : C.HasSecondComparisonJets f H) {O : Set N} {V : Set (Coordinates d)} (ho : IsOpen O)
    (hV : IsOpen V) (hHO : MapsTo H O V) (hH : ContMDiff (𝓡 n) (𝓡 d) ∞ H)
    (hr : ContMDiffOn (𝓡 d) (𝓡 n) ∞ r V) (hleft : EqOn (r ∘ H) id O) :
    C.IsSecondLocalComparison (fun i => r ∘ f i) O := by
  refine ⟨h.toHasComparisonJets.retract ho hV hHO hH hr hleft,fun j K hK hm hKO => ?_⟩
  let e := C.model j
  let W := V ∩ r ⁻¹' e.target
  have hW : IsOpen W := hr.continuousOn.isOpen_inter_preimage hV e.open_target
  have hs : K ⊆ e.source := C.source_eq j ▸ hm.trans (ball_subset_ball (C.middle_lt j).le)
  have hw : MapsTo (H ∘ e) K W := by
    intro x hx
    refine ⟨hHO (hKO hx),?_⟩
    change r (H (e x)) ∈ e.target
    rw [show r (H (e x)) = e x from hleft (hKO hx)]
    exact e.map_source (hs hx)
  have hA : ContMDiffOn (𝓡 d) (𝓡 n) ∞ (e.symm ∘ r) W :=
    (C.smooth_inverse j).comp (hr.mono inter_subset_left) (fun _ hx => hx.2)
  apply (uniform_hessian_comp_on_compact hK ((h.values j).mono (hm.trans ball_subset_closedBall))
    (h.first j K hK hm) (h.second j K hK hm)
    (fun i x hx => C.source_comp_contDiffAt (h.smooth i) j (hm hx))
    (fun x hx => C.model_comp_contDiffAt hH j (hm hx)) hW hw
    (contMDiffOn_iff_contDiffOn.mp hA)).congr_right
  intro x hx
  have he : (e.symm ∘ r) ∘ H ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [(e.continuousAt (hs hx)).preimage_mem_nhds (ho.mem_nhds (hKO hx)),
      e.open_source.mem_nhds (hs hx)] with y hy hy'
    exact (congrArg e.symm (hleft hy)).trans (e.left_inv hy')
  have he' : fderiv ℝ ((e.symm ∘ r) ∘ H ∘ e) =ᶠ[𝓝 x] fderiv ℝ id :=
    he.eventuallyEq_nhds.mono fun _ h => h.fderiv_eq
  have hId : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
    funext fun _ => fderiv_id
  exact he'.fderiv_eq.trans (by rw [hId,fderiv_const_apply])

variable [IsManifold (𝓡 n) ∞ N] [SigmaCompactSpace N] [Finite J] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, ConnectedSpace (M i)]
  [∀ i, SigmaCompactSpace (M i)]

/-- One smooth comparison on the full approximating manifold works simultaneously in every
observing chart on a common neighborhood of the prescribed compact set. -/
theorem RegularChartFamily.exists_secondLocalComparison [NeZero (Module.finrank ℝ E)]
    (C : RegularChartFamily J N M g) (hg : ∀ i, RiemannianMetricComplete (g i))
    {K : Set N} (hK : IsCompact K) (hne : K.Nonempty)
    (hcov : K ⊆ ⋃ j, C.model j '' ball 0 (C.inner j)) :
    ∃ (O : Set N) (P : ∀ i, M i → N), IsOpen O ∧ K ⊆ O ∧ C.IsSecondLocalComparison P O := by
  obtain ⟨_,_,_,_,O,_,ho,hKO,hV,hHO,hH,hr,hleft,h⟩ :=
    C.exists_second_comparison_retraction hg hK hne hcov
  exact ⟨O,_,ho,hKO,h.retract ho hV hHO hH hr hleft⟩

end DifferentialGeometry.HarmonicRadius
