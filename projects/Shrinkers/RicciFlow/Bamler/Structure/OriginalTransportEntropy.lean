/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyScaleChange
import RicciFlow.Bamler.Entropy.NashLowerTransport
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Uniform original-pole entropy bounds from transport and time margins

An actual waiting interval gives scalar control. Existing scale-change and
transport estimates move the fixed original entropy anchor to every nearby pole
at every admitted smaller positive age. The budget is independent of the flow.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

/-- The common budget after original-anchor scale change and actual kernel transport. -/
def waitingTransportNashBudget (n : ℕ) (Y : ℝ) (D L : ℝ≥0) : ℝ :=
  nashTransportLowerBudget n (-(n : ℝ) / 2)
    (Y + entropyScaleChangeLoss n ((n : ℝ≥0) / 2) L) D L

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Waiting time and the actual transport bound move an original entropy anchor
uniformly to every smaller positive target age. Scalar control is derived. -/
theorem pointedNashEntropy_ge_of_transport_and_waiting_time
    (D L : ℝ≥0) {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b r T τ₀ δ t ρ Y : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hδ : 0 < δ) (hwait : a ≤ r - 2 * δ) (hrT : r ≤ T) (hTb : T ≤ b)
    (hτ : δ ≤ τ₀) (hτpast : a ≤ T - τ₀) (ht : t ∈ Icc r T)
    (hL : T - r ≤ L * δ) (hρ : 0 < ρ) (hsmall : ρ ^ 2 ≤ δ)
    (hn : 0 < Module.finrank ℝ E) (p q : M)
    (hW : (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hK
        (by linarith only [hwait, hδ] : a ≤ r) hrT hTb p)
      (conjugateKernelProbability S.base.metric K hK
        (by linarith only [hwait, hδ] : a ≤ r) ht.1 (ht.2.trans hTb) q)).toReal ≤
        D * Real.sqrt δ)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p) :
    -waitingTransportNashBudget (Module.finrank ℝ E) Y D L ≤
      pointedNashEntropy S.base.metric K (t - ρ ^ 2) t q := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let n := Module.finrank ℝ E
  let s := r - δ
  have has : a ≤ s := by dsimp only [s]; linarith only [hwait, hδ]
  have hsr : s < r := by dsimp only [s]; linarith only [hδ]
  have hgap : r - s = δ := by dsimp only [s]; ring
  have hRs (x : M) : (-(n : ℝ) / 2) / (r - s) ≤
      metricScalarAt (S.base.metric s) x := by
    have hstart : r - 2 * δ < s := by dsimp only [s]; linarith only [hδ]
    have hh := scalar_curvature_ge_neg_dim_div_two_time_of_complete S hS hstart
      (fun z (hz : z ∈ Icc (r - 2 * δ) s) =>
        hcarrier ⟨hwait.trans hz.1, hz.2.trans ((hsr.le.trans hrT).trans hTb)⟩)
      (fun z (hz : z ∈ Ioo (r - 2 * δ) s) =>
        hflow ⟨hwait.trans_lt hz.1, hz.2.trans_le ((hsr.le.trans hrT).trans hTb)⟩)
      (fun z _ => RiemannianMetricComplete.of_compact (S.base.metric z)) x
    change -(n : ℝ) / (2 * (s - (r - 2 * δ))) ≤ metricScalarAt (S.base.metric s) x at hh
    rw [show s - (r - 2 * δ) = δ by dsimp only [s]; ring] at hh
    simpa only [hgap, div_div] using hh
  have hA (x : M) : -(((n : ℝ≥0) / 2 : ℝ≥0) : ℝ) / (r - s) ≤
      metricScalarAt (S.base.metric s) x := by
    simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, neg_div] using hRs x
  have hanchor := pointedNashEntropy_ge_of_scale_bound
    (t₀ := s + τ₀) (t₁ := T) S hS hK hg hflow hcarrier has hsr
    (by dsimp only [s]; linarith only [hτ]) hrT hTb
    (by simpa only [add_sub_cancel_left] using hτpast) ((n : ℝ≥0) / 2) L hA
    (by simpa only [hgap] using hL) p Y
    (by simpa only [add_sub_cancel_left, SolutionOn.family_metric] using hN)
  have htarget := pointedNashEntropy_ge_of_wassersteinOne_le (-(n : ℝ) / 2)
    (Y + entropyScaleChangeLoss n ((n : ℝ≥0) / 2) L) D L
    S hS hK hg hflow hcarrier has hsr hrT ht.1 hTb (ht.2.trans hTb) hn p q hRs
    (by simpa only [hgap] using (sub_le_sub_right ht.2 r).trans hL)
    (by simpa only [hgap] using hW)
    (by simpa only [SolutionOn.family_metric] using hanchor)
  have hsref : s ≤ t - ρ ^ 2 := by dsimp only [s]; linarith only [ht.1, hsmall]
  exact pointedNashEntropy_ge_of_reference_le S hS hK hg (ht.2.trans hTb)
    ((Ioo_subset_Ioo le_rfl (ht.2.trans hTb)).trans hflow)
    ((Icc_subset_Icc le_rfl (ht.2.trans hTb)).trans hcarrier) hn has hsref
    (sub_lt_self _ (sq_pos_of_pos hρ)) q htarget

omit [ConnectedSpace M] in
/-- The same bound from the original interval Ricci law and full kernel, with
analytic slab data and connectedness derived from the original objects. -/
theorem pointedNashEntropy_ge_of_transport_and_waiting_time_on_interval
    (D L : ℝ≥0) {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hJ : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {a r T τ₀ δ t ρ Y : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    (hslab : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hwait : a ≤ r - 2 * δ) (hrT : r ≤ T)
    (hτ : δ ≤ τ₀) (hτpast : a ≤ T - τ₀) (ht : t ∈ Icc r T)
    (hL : T - r ≤ L * δ) (hρ : 0 < ρ) (hsmall : ρ ^ 2 ≤ δ)
    (hn : 0 < Module.finrank ℝ E) (p q : M) :
    let haT : a < T := by linarith only [hδ, hwait, hrT]
    let hKs := hK a T haT hslab
    letI : PreconnectedSpace M := hKs.preconnectedSpace haT
    (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hKs
        (by linarith only [hwait, hδ] : a ≤ r) hrT le_rfl p)
      (conjugateKernelProbability S.base.metric K hKs
        (by linarith only [hwait, hδ] : a ≤ r) ht.1 ht.2 q)).toReal ≤ D * Real.sqrt δ →
    -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p →
    -waitingTransportNashBudget (Module.finrank ℝ E) Y D L ≤
      pointedNashEntropy S.base.metric K (t - ρ ^ 2) t q := by
  dsimp only
  intro hW hN
  have haT : a < T := by linarith only [hδ, hwait, hrT]
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hJ haT hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  let hKs := hK a T haT hslab
  let : PreconnectedSpace M := hKs.preconnectedSpace haT
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  have hreg : Ioo a T ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  exact pointedNashEntropy_ge_of_transport_and_waiting_time D L S hS hKs hg hreg hslab
    hδ hwait hrT le_rfl hτ hτpast ht hL hρ hsmall hn p q hW hN

end RicciFlow.Bamler.Structure
