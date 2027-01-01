/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.Retraction
import RicciFlow.CheegerNaber2015.RegularConvergence.Composition

/-! A common original-to-limit map is close to the identity in normalized chart coordinates. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
  {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
local notation "E" => Coordinates n

/-- Original maps agree to first order with the comparison parameterizations over a region.
The maps may be arbitrary outside this region. -/
structure RegularChartFamily.IsLocalComparison (C : RegularChartFamily J N M g)
    (P : ∀ i, M i → N) (O : Set N) : Prop where
  estimates : ∀ j (K : Set E), IsCompact K → K ⊆ ball 0 (C.middle j) → MapsTo (C.model j) K O →
    (∀ᶠ i in atTop, ∀ x ∈ K, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (P i) (C.chart j i x) ∧
      P i (C.chart j i x) ∈ (C.model j).target) ∧
    TendstoUniformlyOn (fun i => P i ∘ C.chart j i) (C.model j) atTop K ∧
    TendstoUniformlyOn (fun i => (C.model j).symm ∘ P i ∘ C.chart j i) id atTop K ∧
    TendstoUniformlyOn (fun i => fderiv ℝ ((C.model j).symm ∘ P i ∘ C.chart j i))
      (fun _ => ContinuousLinearMap.id ℝ E) atTop K

theorem RegularChartFamily.HasComparisonJets.retract {C : RegularChartFamily J N M g}
    {d : ℕ} {f : ∀ i, M i → Coordinates d} {H : N → Coordinates d} {r : Coordinates d → N}
    (h : C.HasComparisonJets f H) {O : Set N} {V : Set (Coordinates d)} (ho : IsOpen O)
    (hV : IsOpen V) (hHO : MapsTo H O V) (hH : ContMDiff (𝓡 n) (𝓡 d) ∞ H)
    (hr : ContMDiffOn (𝓡 d) (𝓡 n) ∞ r V) (hleft : EqOn (r ∘ H) id O) :
    C.IsLocalComparison (fun i => r ∘ f i) O := by
  refine ⟨fun j K hK hKt hKO => ?_⟩
  let e := C.model j
  let W := V ∩ r ⁻¹' e.target
  have hW : IsOpen W := hr.continuousOn.isOpen_inter_preimage hV e.open_target
  have hsrc : K ⊆ e.source := C.source_eq j ▸ hKt.trans (ball_subset_ball (C.middle_lt j).le)
  have hw : MapsTo (H ∘ e) K W := by
    intro x hx
    refine ⟨hHO (hKO hx), ?_⟩
    change r (H (e x)) ∈ e.target
    rw [show r (H (e x)) = e x from hleft (hKO hx)]
    exact e.map_source (hsrc hx)
  have hv := (h.values j).mono (hKt.trans ball_subset_closedBall)
  have hHE (x : E) (hx : x ∈ K) : ContDiffAt ℝ ∞ (H ∘ e) x :=
    contMDiffAt_iff_contDiffAt.mp (hH.contMDiffAt.comp x ((C.smooth j).contMDiffAt
      (e.open_source.mem_nhds (hsrc hx))))
  have hc : ContinuousOn (H ∘ e) K := fun x hx => (hHE x hx).continuousAt.continuousWithinAt
  have heq x (hx : x ∈ K) : (r ∘ H ∘ e) x = e x := hleft (hKO hx)
  have hnear x (hx : x ∈ K) : (e.symm ∘ r ∘ H ∘ e) =ᶠ[𝓝 x] id := by
    have ho' : e ⁻¹' O ∈ 𝓝 x := (e.continuousAt (hsrc hx)).tendsto (ho.mem_nhds (hKO hx))
    filter_upwards [ho', e.open_source.mem_nhds (hsrc hx)] with z hz hs
    exact (congrArg e.symm (hleft hz)).trans (e.left_inv hs)
  have hA : ContMDiffOn (𝓡 d) (𝓡 n) ∞ (e.symm ∘ r) W :=
    (C.smooth_inverse j).comp (hr.mono inter_subset_left) (fun _ hx => hx.2)
  have hA' := contMDiffOn_iff_contDiffOn.mp hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [Metric.eventually_mapsTo_of_uniform_compact hK hv hc hW hw] with i hi
    intro x hx
    exact ⟨(hr.contMDiffAt (hV.mem_nhds (hi hx).1)).comp
      (C.chart j i x) (h.smooth i).contMDiffAt, (hi hx).2⟩
  · exact (Metric.uniform_comp_on_compact hK hv hc hV (fun x hx => (hw hx).1) hr.continuousOn)
      |>.congr_right (fun x hx => heq x hx)
  · exact (Metric.uniform_comp_on_compact hK hv hc hW hw hA.continuousOn)
      |>.congr_right (fun x hx => (hnear x hx).eq_of_nhds)
  · apply (uniform_fderiv_comp_on_compact hK hv (h.first j K hK hKt)
      (fun i x hx => C.source_comp_differentiableAt (h.smooth i) j (hKt hx))
      hHE hW hw hA').congr_right
    intro x hx
    exact (hnear x hx).fderiv_eq.trans (fderiv_id (𝕜 := ℝ))

variable [IsManifold (𝓡 n) ∞ N] [SigmaCompactSpace N]
  [Finite J] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, ConnectedSpace (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem RegularChartFamily.exists_localComparison [NeZero (Module.finrank ℝ E)]
    (C : RegularChartFamily J N M g)
    (hg : ∀ i, RiemannianMetricComplete (g i)) {S : Set N} (hS : IsCompact S) (hne : S.Nonempty)
    (hcov : S ⊆ ⋃ j, C.model j '' ball 0 (C.inner j)) :
    ∃ (O : Set N) (P : ∀ i, M i → N), IsOpen O ∧ S ⊆ O ∧ C.IsLocalComparison P O := by
  obtain ⟨d, f, H, r, O, V, ho, hSO, hV, hHO, hH, hr, hleft, h⟩ :=
    C.exists_comparison_retraction hg hS hne hcov
  exact ⟨O, _, ho, hSO, h.retract ho hV hHO hH hr hleft⟩

end DifferentialGeometry.HarmonicRadius
