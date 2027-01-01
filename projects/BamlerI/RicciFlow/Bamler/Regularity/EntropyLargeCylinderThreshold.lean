/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyFutureCurvature

/-!
# A uniform entropy threshold for large normalized curvature cylinders

The threshold is chosen before the original manifold, time domain and flow.
A genuine sequence of counterexamples would have original basepoint Nash
entropy tending to zero. The accepted backward and future sequence estimates
then control the entire original-domain cylinder, a contradiction.

This is the normalized curvature conclusion of Bamler I Theorem 10.3 in a
fixed positive-dimensional standard model. It makes no original-reference
spatial entropy assertion, and does not assert the full source theorem.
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

/-- The positive backward window is proved before extending the explicit
cylinder formula to all positive tolerances. -/
private theorem exists_normalized_large_cylinder_threshold_lt_one
    (ε : ℝ) (hε : 0 < ε) (hεone : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
        [CompactSpace F.M] [ConnectedSpace F.M]
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
          let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
          Icc (-1 : ℝ) 0 ⊆ D.carrier →
          -δ ≤ pointedNashEntropy F.S.base.metric K (-1) 0 F.basepoint →
          ∀ v ∈ Icc (-(1-ε)) ε⁻¹ ∩ D.carrier,
            ∀ x ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint ε⁻¹,
              curvDerivNorm 0 (F.S.base.metric v) x ≤ ε := by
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
  have hfuture := eventually_curvature_small_on_original_future_cylinder_of_nash
    D F hinterval hregular hflow (-1) (by norm_num) hwindow hNlim
    ε⁻¹ ε⁻¹ ε (inv_pos.mpr hε).le (inv_pos.mpr hε) hε
  let J := RealTimeInterval.closed (-1) 0 (by norm_num)
  let X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E) :=
    { obj := fun i => (F i).atTime 0 }
  let S : ∀ i, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj i).M) J :=
    fun i => (F i).S.timeRestrict J
  let : ∀ i, CompactSpace (X.obj i).M := fun i => hcompact i
  let : ∀ i, ConnectedSpace (X.obj i).M := fun i => hconn i
  have hS (i : ℕ) : IsSolutionOn (S i) :=
    isSolutionOn_timeRestrict (F i).isSolution (hwindow i) (hreg i)
  have hflowPast (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (S i).base.metric J.carrier := (hflow i).mono (hwindow i)
  let Kpast : ∀ i, KernelFunction (X.obj i).M := fun i =>
    intervalHeatKernel (S i).base.metric ordConnected_Icc (hflowPast i).metric_local_extension
  have hNeq (i : ℕ) :
      pointedNashEntropy (S i).family.metric (Kpast i) (-1) 0 (X.obj i).basepoint =
        pointedNashEntropy (F i).S.base.metric (K i) (-1) 0 (F i).basepoint := by
    have hpair (y : (X.obj i).M) :
        Kpast i (X.obj i).basepoint 0 y (-1) = K i (F i).basepoint 0 y (-1) := by
      have hh := intervalHeatKernel_eq_on_restrict (F i).S.base.metric
        (hinterval i) ordConnected_Icc (hflow i).metric_local_extension (hwindow i)
        (x := ((0, (F i).basepoint), (-1, y)))
        (show ((0, (F i).basepoint), (-1, y)) ∈
          kernelDomainOn (F i).M (Icc (-1 : ℝ) 0) from
            ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩, by norm_num⟩)
      exact hh.symm
    simp only [pointedNashEntropy, hpair]
    rfl
  have hNpast : Tendsto (fun i =>
      pointedNashEntropy (S i).family.metric (Kpast i) (-1) 0 (X.obj i).basepoint)
      atTop (𝓝 0) := by
    simp_rw [hNeq]
    exact hNlim
  have hpast := eventually_curvature_small_on_closed_cylinder_of_original_nash_convergence
    (-1) (-(1-ε)) 0 (by linarith) (by linarith) X S hS
    (fun _ => inferInstance) (fun _ => inferInstance) ordConnected_Icc
    (by change interior (Icc (-1 : ℝ) 0) ⊆ Ioo (-1 : ℝ) 0; rw [interior_Icc])
    hflowPast (-1) 0 (fun _ h => h) le_rfl le_rfl (fun _ => rfl) hNpast
    ε⁻¹ ε (inv_pos.mpr hε).le hε
  obtain ⟨i, hipast, hifuture⟩ := (hpast.and hfuture).exists
  apply (not_lt_of_ge ?_) (hbad i)
  by_cases hvi : v i ≤ 0
  · exact (hipast (v i) ⟨(hv i).1.1, hvi⟩ (x i) (hx i)).le
  · exact (hifuture (v i) ⟨⟨(lt_of_not_ge hvi).le, (hv i).1.2⟩, (hv i).2⟩
      (x i) (hx i)).le

/-- One threshold, chosen before the source geometry, controls the entire
explicit normalized cylinder. It includes both time faces when admitted by
the ORIGINAL domain. The spatial closed ball is stronger than the source's
open ball. For epsilon greater than one, the displayed interval formula is
used literally; no separate extension of the source's P notation is claimed. -/
theorem exists_normalized_large_cylinder_entropy_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
        [CompactSpace F.M] [ConnectedSpace F.M]
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
          let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
          Icc (-1 : ℝ) 0 ⊆ D.carrier →
          -δ ≤ pointedNashEntropy F.S.base.metric K (-1) 0 F.basepoint →
          ∀ v ∈ Icc (-(1-ε)) ε⁻¹ ∩ D.carrier,
            ∀ x ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint ε⁻¹,
              curvDerivNorm 0 (F.S.base.metric v) x ≤ ε := by
  let e := min ε (1/2)
  have he : 0 < e := lt_min hε (by norm_num)
  have heone : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_normalized_large_cylinder_threshold_lt_one (E := E) e he heone
  refine ⟨δ, hδ, ?_⟩
  intro D F _ _ hinterval hregular hflow K hwindow hN v hv x hx
  have hinv : ε⁻¹ ≤ e⁻¹ := inv_anti₀ he heε
  have hvc : v ∈ Icc (-(1-e)) e⁻¹ ∩ D.carrier :=
    ⟨⟨by linarith [hv.1.1], hv.1.2.trans hinv⟩, hv.2⟩
  have hxc : x ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint e⁻¹ :=
    hx.trans (ENNReal.ofReal_le_ofReal hinv)
  exact (hbound D F hinterval hregular hflow hwindow hN v hvc x hxc).trans heε

end RicciFlow.Bamler.Regularity
