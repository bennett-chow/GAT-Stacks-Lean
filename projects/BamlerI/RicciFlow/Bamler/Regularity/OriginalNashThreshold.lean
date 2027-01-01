/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.OriginalNashConvergence

/-!
# A dimension-one threshold for original-reference Nash entropy

The threshold is chosen before the original manifold, interval and flow.
A sequence of counterexamples has original basepoint Nash entropy tending
to zero. The dimension-one closed-terminal convergence theorem contradicts
such counterexamples, using the same full original kernel at every target.

This is the normalized backward entropy conclusion of Bamler I Theorem 10.3
for dimension one and `0 < ε ≤ 1`, under the documented compact connected
standard-model conventions. It includes `ε = 1` and both time faces. The
source's `P` notation for `ε > 1` is not interpreted here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- In dimension one, one positive threshold chosen before all source
geometry controls the original-reference Nash entropy on the closed backward
cylinder. At `ε = 1` the conclusion retains the full terminal spatial ball. -/
theorem exists_normalized_original_nash_threshold_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1) (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
        [CompactSpace F.M] [ConnectedSpace F.M]
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
          let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
          Icc (-1 : ℝ) 0 ⊆ D.carrier →
          -δ ≤ pointedNashEntropy F.S.base.metric K (-1) 0 F.basepoint →
          ∀ v ∈ Icc (-(1-ε)) 0 ∩ D.carrier,
            ∀ x ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint ε⁻¹,
              -ε ≤ pointedNashEntropy F.S.base.metric K (-1) v x := by
  classical
  by_contra h
  dsimp only at h
  push Not at h
  have hcounter (i : ℕ) := h (1 / ((i : ℝ) + 1)) (by positivity)
  choose D F hcompact hconn hinterval hregular hflow hwindow hN v hv x hx hbad
    using hcounter
  let : ∀ i, CompactSpace (F i).M := hcompact
  let : ∀ i, ConnectedSpace (F i).M := hconn
  let K : ∀ i, KernelFunction (F i).M := fun i =>
    intervalHeatKernel (F i).S.base.metric (hinterval i) (hflow i).metric_local_extension
  have hreg (i : ℕ) : Ioo (-1 : ℝ) 0 ⊆ (D i).regular :=
    (isOpen_Ioo.subset_interior_iff.mpr
      (Ioo_subset_Icc_self.trans (hwindow i))).trans (hregular i)
  have hnonpos (i : ℕ) :
      pointedNashEntropy (F i).S.base.metric (K i) (-1) 0 (F i).basepoint ≤ 0 := by
    have hKi := isEvolvingHeatKernelOn_intervalHeatKernel (F i).S.base.metric
      (hinterval i) (hflow i).metric_local_extension
    have hh := pointedNashEntropy_nonpos (F i).S (F i).isSolution
      (hKi (-1) 0 (by norm_num) (hwindow i))
      ((hflow i).metric_local_extension.mono (hwindow i)) le_rfl (hreg i) (hwindow i)
      (τ := 1) (by norm_num) (F i).basepoint
    simpa only [zero_sub, K, SolutionOn.family_metric] using hh
  have hsmall : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hNlim : Tendsto (fun i =>
      pointedNashEntropy (F i).S.base.metric (K i) (-1) 0 (F i).basepoint)
      atTop (𝓝 0) := by
    have hh := squeeze_zero (fun i => neg_nonneg.mpr (hnonpos i))
      (fun i => by
        have hi : -(1 / ((i : ℝ)+1)) ≤
            pointedNashEntropy (F i).S.base.metric (K i) (-1) 0 (F i).basepoint := hN i
        linarith only [hi])
      hsmall
    simpa only [neg_neg, neg_zero] using hh.neg
  let J := RealTimeInterval.closed (-1) 0 (by norm_num)
  let X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E) :=
    { obj := fun i => (F i).atTime 0 }
  let S : ∀ i, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj i).M) J :=
    fun i => (F i).S.timeRestrict J
  let : ∀ i, CompactSpace (X.obj i).M := fun i => hcompact i
  let : ∀ i, ConnectedSpace (X.obj i).M := fun i => hconn i
  have hflowPast (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (S i).base.metric J.carrier := (hflow i).mono (hwindow i)
  let Kpast : ∀ i, KernelFunction (X.obj i).M := fun i =>
    intervalHeatKernel (S i).base.metric ordConnected_Icc (hflowPast i).metric_local_extension
  have hNeq (i : ℕ) (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 0)
      (hgap : -1 < v) (x : (F i).M) :
      pointedNashEntropy (S i).base.metric (Kpast i) (-1) v x =
        pointedNashEntropy (F i).S.base.metric (K i) (-1) v x := by
    have hpair (y : (F i).M) : Kpast i x v y (-1) = K i x v y (-1) := by
      have hh := intervalHeatKernel_eq_on_restrict (F i).S.base.metric
        (hinterval i) ordConnected_Icc (hflow i).metric_local_extension (hwindow i)
        (x := ((v, x), (-1, y)))
        (show ((v, x), (-1, y)) ∈ kernelDomainOn (F i).M (Icc (-1 : ℝ) 0) from
          ⟨⟨le_rfl, by norm_num⟩, hv, hgap⟩)
      exact hh.symm
    change pointedNashEntropy (F i).S.base.metric (Kpast i) (-1) v x = _
    simp only [pointedNashEntropy, hpair]
  have hNpast : Tendsto (fun i =>
      pointedNashEntropy (S i).base.metric (Kpast i) (-1) 0 (X.obj i).basepoint)
      atTop (𝓝 0) := by
    have heq : (fun i =>
        pointedNashEntropy (S i).base.metric (Kpast i) (-1) 0 (X.obj i).basepoint) =
        (fun i => pointedNashEntropy (F i).S.base.metric (K i) (-1) 0 (F i).basepoint) := by
      funext i
      exact hNeq i 0 (by norm_num) (by norm_num) (F i).basepoint
    rw [heq]
    exact hNlim
  have hpast := eventually_original_nash_small_on_closed_cylinder_of_finrank_eq_one
    hdim X S (fun _ => inferInstance) (fun _ => inferInstance) ordConnected_Icc
    (by change interior (Icc (-1 : ℝ) 0) ⊆ Ioo (-1 : ℝ) 0; rw [interior_Icc])
    hflowPast (by norm_num : (-1 : ℝ) < 0) (fun _ h => h) (fun _ => rfl) hNpast
    ε⁻¹ (-(1-ε)) (inv_pos.mpr hε).le (by linarith) (by linarith) ε hε
  obtain ⟨i, hi⟩ := hpast.exists
  have hvi : -1 < v i := by linarith [(hv i).1.1]
  have hh := hi (v i) (hv i).1 (x i) (hx i)
  change |pointedNashEntropy (S i).base.metric (Kpast i) (-1) (v i) (x i)| < ε at hh
  rw [hNeq i (v i) ⟨hvi.le, (hv i).1.2⟩ hvi (x i)] at hh
  exact (not_lt_of_ge (abs_lt.mp hh).1.le) (hbad i)

end RicciFlow.Bamler.Regularity
