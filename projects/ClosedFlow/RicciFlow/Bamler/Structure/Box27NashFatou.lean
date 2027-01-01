/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashFatouGlue
import RicciFlow.Bamler.Structure.Box27NashFatouDensity
import RicciFlow.Bamler.Structure.Box27NashLimitBounds
import RicciFlow.Bamler.Structure.Box27RowRescaleSupport
import RicciFlow.Bamler.Structure.Box210ChartVolume
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting

/-! # The Fatou child of the Nash limit bounds (`Box27NashLimitFatouStatement`), over one child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5283–5291, at the final point `x'_∞ = x_∞` of `Thm_more_general_F_limit` (l.669–670), with
`ν_{x'_∞} = μ_∞` (l.646–648), through Bamler II, Theorem 9.21.

`box27NashLimitFatou_of_children` proves `Box27NashLimitFatouStatement` over
`Box27NashFatouRowDensityStatement` (the rows' integrand is `-log v_i - c`, `μ_{i,-τ}`-a.e., for
the density `v_i = nonterminalDensity` of the support pair of `μ_i`).

Proof. On `G ⊆ R_{-τ}` the integrand `finalIntegrand = -log w - c`, with `w` the reproduction
integral, agrees `μ_{∞,-τ}`-a.e. with `-log v_∞ - c`, `v_∞ = nonterminalDensity`: chartwise,
`w = v_∞` `dg'`-a.e. (`integral_regularPartHeatKernel_ae_eq_nonterminalDensity`), and
`μ_{∞,-τ} ≪ dg'` on chart slice images; finitely many chart slice images cover `G`
(`ae_imp_of_isCompact_of_forall_isOpen`). On the rows, the child and the support identification
`map val μ^{pair}_{i,-τ} = μ_{i,-τ}` turn the hypothesis into the bound on
`∫ ψ(-log v_i - c) dμ^{pair}_{i,-τ}`. The Fatou direction for the densities
(`setLIntegralConj_le_of_rows`) concludes, with the volume child discharged by
`box210ChartVolume` through `box210ChartVolumeLower_of_chartVolume`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ENNReal NNReal

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Child (the rows' integrand is `-log v_i - c` a.e.)** (Bamler III, l.657–659; Bamler II,
Theorem 9.12 (d)). For a row `i` and `τ ∈ (0, T_i)`, for `μ^{pair}_{i,-τ}`-a.e. point `z` of the
support pair of `μ_i`, `rowIntegrand(z) = -log v_i(z) - (n/2) log(4πτ)`, where `v_i` is the
density `nonterminalDensity` of the support pair's conjugate heat flow.

*Why true.* The support of `μ_{i,t}` is all of `M_i` (`SmoothSeq.support_μ_eq_univ`). By the
reproduction formula from `-τ/2` and `dν_{y;-τ} = K_i(y, -τ/2; ·, -τ) dg_{i,-τ}`, Tonelli gives
`dμ_{i,-τ} = u dg_{i,-τ}` with `u(z) = ∫ K_i(y, -τ/2; z, -τ) dμ_{i,-τ/2}(y)` continuous and
positive. The identity chart of the row (`M_i` with `g_i`, carried to the support pair as in
`nashBaseBounds_restrictSupport_of_regularChart`) is a regular chart of the support pair at
`-τ`, and continuous densities of one measure agree
(`eq_nonterminalDensity_of_isChartDensityBefore`,
`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`), so `v_i = u ∘ val` everywhere, and
`rowIntegrand = -log u - (n/2) log(4πτ)` by definition. -/
def Box27NashFatouRowDensityStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) (τ : ℝ)
    (h : 0 < τ ∧ -τ ∈ limitTimes (S.T i) ∧ -(τ / 2) ∈ limitTimes (S.T i)),
    ∀ᵐ z ∂((S.pair i).conjugate.probability ⟨-τ, h.2.1⟩ :
        Measure ((S.pair i).flow.Slice ⟨-τ, h.2.1⟩)),
      S.rowIntegrand i τ h z.val =
        -Real.log (nonterminalDensity (limitTimes_ordConnected (S.T i)) (S.pair i).conjugate
          ⟨⟨-τ, h.2.1⟩, z⟩) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)

/-- An a.e. implication on the members of an open cover of a compact set holds a.e. on the
compact set. -/
theorem ae_imp_of_isCompact_of_forall_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {G : Set X} (hG : IsCompact G) {p : X → Prop}
    (h : ∀ y ∈ G, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ ∀ᵐ z ∂μ, z ∈ O → p z) :
    ∀ᵐ z ∂μ, z ∈ G → p z := by
  classical
  choose O hOo hyO hO using h
  obtain ⟨F, hF⟩ := hG.elim_finite_subcover (fun y : G => O y.1 y.2) (fun y => hOo _ _)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyO y hy⟩)
  have hall := (eventually_all_finset F).2 fun (i : G) (_ : i ∈ F) => hO i.1 i.2
  filter_upwards [hall] with z hz hzG
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hF hzG)
  exact hz i hi hzi

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **On a compact set of `R_{-τ}`, `finalIntegrand = -log v_∞ - c` a.e.** See the module
docstring. -/
theorem ae_finalIntegrand_eq_nonterminalDensity (τ : ℝ)
    (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times)
    (G : Set (L.flow.Slice ⟨-τ, h.2.1⟩)) (hGc : IsCompact G)
    (hGR : G ⊆ regularSlice L.flow ⟨-τ, h.2.1⟩) :
    ∀ᵐ z ∂(L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice ⟨-τ, h.2.1⟩)),
      z ∈ G → L.finalIntegrand τ h z =
        -Real.log (nonterminalDensity L.ordConnected L.limit.conjugate ⟨⟨-τ, h.2.1⟩, z⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact limitTimes_leftOpen Tinf t ht
  have hsm : ¬ IsGreatest L.limit.times (-τ) := fun hg =>
    absurd (hg.2 h.2.2) (by linarith [h.1])
  refine ae_imp_of_isCompact_of_forall_isOpen hGc fun y hy => ?_
  obtain ⟨φ, hφ, ⟨q, ⟨t', ht'⟩⟩, hq⟩ := hGR hy
  have hts : t' = -τ := congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hq
  subst hts
  have hsO : -τ ∈ φ.openTimes := ⟨ht', hφ⟩
  have hacc : IsLeftAccumulationTime L.limit.times (-τ) :=
    isLeftAccumulationTime_of_leftOpen L.ordConnected hIl h.2.1
  have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨-τ, ht'⟩ hacc
  have hmemb := φ.measurableEmbedding_slice_of_leftAccumulation ⟨-τ, ht'⟩ hacc
  have hyq : φ.slice ⟨-τ, ht'⟩ q = y := (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, ht'⟩) hq).2
  refine ⟨range (φ.slice ⟨-τ, ht'⟩), hemb.isOpen_range, ⟨q, hyq⟩, ?_⟩
  have hst : -τ < (⟨-(τ / 2), h.2.2⟩ : L.limit.times) := show -τ < -(τ / 2) by linarith [h.1]
  have hae := integral_regularPartHeatKernel_ae_eq_nonterminalDensity L.ordConnected hIl
    L.limit.conjugate φ hsO hsm ⟨-(τ / 2), h.2.2⟩ hst
  set N := {p | ¬ (∫ y, L.flow.regularPartHeatKernel ⟨⟨-(τ / 2), h.2.2⟩, y⟩
      (φ.toSpaceTime (p, ⟨-τ, hsO.1⟩))
      ∂(L.limit.conjugate.probability ⟨-(τ / 2), h.2.2⟩ : Measure (L.flow.Slice _)) =
    nonterminalDensity L.ordConnected L.limit.conjugate (φ.toSpaceTime (p, ⟨-τ, hsO.1⟩)))}
    with hN
  have hN0 : riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (-τ)) N = 0 :=
    ae_iff.1 hae
  have hc := comap_eq_withDensity_nonterminalDensity L.ordConnected L.limit.conjugate φ hsO hsm
  have hμN : (L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice _))
      (φ.slice ⟨-τ, ht'⟩ '' N) = 0 := by
    rw [← hmemb.comap_apply]
    have := congrArg (fun m : Measure φ.Carrier => m N) hc
    simp only at this
    rw [this]
    exact withDensity_absolutelyContinuous _ _ hN0
  refine measure_mono_null (fun z hz => ?_) hμN
  obtain ⟨⟨p, rfl⟩, hne⟩ := Classical.not_imp.1 hz
  refine ⟨p, fun hp => hne ?_, rfl⟩
  exact congrArg (fun r => -Real.log r - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) hp

end NoncollapsedRFLimit

/-- **`Box27NashLimitFatouStatement` over the row density child.** See the module docstring. -/
theorem box27NashLimitFatou_of_children (hRow : Box27NashFatouRowDensityStatement) :
    Box27NashLimitFatouStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn _ τ h ψ hψ β hr G hGc hGR hGs
  set cn : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hcn
  have hGm : MeasurableSet G := hGc.isClosed.measurableSet
  have hres : (L.finalBaseMeasure τ h).restrict G =
      (L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice _)).restrict G := by
    rw [NoncollapsedRFLimit.finalBaseMeasure, Measure.restrict_restrict hGm,
      inter_eq_left.2 hGR]
  rw [hres]
  have hae := L.ae_finalIntegrand_eq_nonterminalDensity τ h G hGc hGR
  have hcongr : ∀ᵐ z ∂(L.limit.conjugate.probability ⟨-τ, h.2.1⟩ :
      Measure (L.flow.Slice _)).restrict G,
      ENNReal.ofReal (ψ (L.finalIntegrand τ h z)) = ENNReal.ofReal (ψ (-Real.log
        (nonterminalDensity L.ordConnected L.limit.conjugate ⟨⟨-τ, h.2.1⟩, z⟩) - cn)) :=
    (ae_restrict_iff' hGm).2 (hae.mono fun z hz hzG => by rw [hz hzG])
  rw [lintegral_congr_ae hcongr]
  have hsm : ∀ o, ¬ IsGreatest (pairFamily L.toSmoothSeq Tinf L.limit o).times (-τ) := by
    intro o hg
    cases o with
    | none => exact absurd (hg.2 h.2.2) (by linarith [h.1])
    | some k =>
      obtain ⟨hmem, hlt⟩ :=
        half_mem_limitTimes (show -τ ∈ limitTimes (L.toSmoothSeq.T k) from hg.1)
      exact absurd (hg.2 hmem) (not_le.2 hlt)
  refine setLIntegralConj_le_of_rows (box210ChartVolumeLower_of_chartVolume box210ChartVolume)
    hS hIn (s := -τ) h.2.1 hsm ψ hψ cn β ?_ G hGc hGs
  filter_upwards [hr] with k hk
  intro hk'
  have hk'' : -τ ∈ limitTimes (L.toSmoothSeq.T k) := hk'
  have hk2 : -(τ / 2) ∈ limitTimes (L.toSmoothSeq.T k) := by
    have := (half_mem_limitTimes hk'').1
    rwa [neg_div] at this
  have hb := hk ⟨h.1, hk'', hk2⟩
  have hemb := (L.toSmoothSeq.μ k).restrictSupport_measurableEmbedding ⟨-τ, hk''⟩
  have hmap := ofConjugateHeatFlowSupport_map_probability (L.toSmoothSeq.μ k) ⟨-τ, hk''⟩
  refine le_trans (le_of_eq ?_) hb
  calc _ = ∫⁻ y, ENNReal.ofReal (ψ (L.toSmoothSeq.rowIntegrand k τ ⟨h.1, hk'', hk2⟩ y.val))
          ∂((L.toSmoothSeq.pair k).conjugate.probability ⟨-τ, hk''⟩ :
            Measure ((L.toSmoothSeq.pair k).flow.Slice ⟨-τ, hk''⟩)) :=
        lintegral_congr_ae ((hRow L.toSmoothSeq k τ ⟨h.1, hk'', hk2⟩).mono fun z hz =>
          congrArg (fun r => ENNReal.ofReal (ψ r)) hz.symm)
    _ = _ := by
        rw [SmoothSeq.rowBaseMeasure, ← hmap]
        exact (hemb.lintegral_map (fun z => ENNReal.ofReal
          (ψ (L.toSmoothSeq.rowIntegrand k τ ⟨h.1, hk'', hk2⟩ z)))).symm

/-- **The density of a conjugate heat flow is continuous and positive on a regular slice.** For a
metric flow pair over a left-open interval and a non-terminal time `t`, `v = nonterminalDensity`
is continuous, as a function on the slice, and positive at every point of `R_t`. -/
theorem continuousAt_pos_nonterminalDensity_of_mem_regularSlice {I' : Set ℝ}
    (P₀ : MetricFlowPair.{0} I') (hI : P₀.times.OrdConnected)
    (hIl : ∀ t ∈ P₀.times, ∃ r ∈ P₀.times, r < t) {t : ℝ} (htI : t ∈ P₀.times)
    (hsm : ¬ IsGreatest P₀.times t) {z : P₀.flow.Slice ⟨t, htI⟩}
    (hz : z ∈ regularSlice P₀.flow ⟨t, htI⟩) :
    ContinuousAt (fun y => nonterminalDensity hI P₀.conjugate ⟨⟨t, htI⟩, y⟩) z ∧
      0 < nonterminalDensity hI P₀.conjugate ⟨⟨t, htI⟩, z⟩ := by
  have hlater : ∃ r ∈ P₀.times, t < r := (mem_nonterminalTimes_iff.2 ⟨htI, hsm⟩).2
  refine ⟨?_, nonterminalDensity_pos_of_mem_regularPart P₀ hI hz (hIl t htI) hlater⟩
  obtain ⟨φ, hφ, ⟨q, ⟨t', ht'⟩⟩, hq⟩ := hz
  have hts : t' = t := congrArg (fun z : P₀.flow.SpaceTime => (z.time : ℝ)) hq
  subst hts
  have hsO : t' ∈ φ.openTimes := ⟨ht', hφ⟩
  have hacc : IsLeftAccumulationTime P₀.times t' :=
    isLeftAccumulationTime_of_leftOpen hI hIl htI
  have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨t', ht'⟩ hacc
  have hyq : φ.slice ⟨t', ht'⟩ q = z := (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, ht'⟩) hq).2
  have hc := continuous_nonterminalDensity hI P₀.conjugate φ hsO hsm
  have := (hemb.continuousAt_iff (x := q)
    (g := fun y => nonterminalDensity hI P₀.conjugate ⟨⟨t', htI⟩, y⟩)).1 hc.continuousAt
  rw [hyq] at this
  exact this

/-- **`Box27NashLimitMeasurableStatement`.** On the compacts `G_j ⊆ R_{-τ} ∩ R*_{-τ}` of
`final_tight`, which exhaust `μ_{∞,-τ}|_R`, `finalIntegrand = -log v_∞ - c` a.e.
(`ae_finalIntegrand_eq_nonterminalDensity`), and `-log v_∞ - c` is continuous on `R_{-τ}`
(`continuousAt_pos_nonterminalDensity_of_mem_regularSlice`). -/
theorem box27NashLimitMeasurable : Box27NashLimitMeasurableStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn hnull τ h
  set ν := L.finalBaseMeasure τ h with hν
  set cn : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hcn
  have ht := fun j : ℕ => L.final_tight hS hIn hnull τ h (1 / ((j : ℝ) + 1)) (by positivity)
  choose Gj hGc hGR hGs hGm using ht
  set U := ⋃ j, Gj j with hUdef
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun j => (hGc j).isClosed.measurableSet
  have hUnull : ν Uᶜ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
    rw [zero_add]
    calc ν Uᶜ ≤ ν (Gj j)ᶜ := measure_mono (compl_subset_compl.2 fun y hy =>
          mem_iUnion.2 ⟨j, hy⟩)
      _ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := hGm j
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hj.le
      _ = ε := ENNReal.ofReal_coe_nnreal
  have hνU : ν.restrict U = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hUnull)
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact limitTimes_leftOpen Tinf t ht
  have hsm : ¬ IsGreatest L.limit.times (-τ) := fun hg =>
    absurd (hg.2 h.2.2) (by linarith [h.1])
  set g : L.flow.Slice ⟨-τ, h.2.1⟩ → ℝ := fun z =>
    -Real.log (nonterminalDensity L.ordConnected L.limit.conjugate ⟨⟨-τ, h.2.1⟩, z⟩) - cn
    with hg
  have hgU : ContinuousOn g U := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    obtain ⟨hc, hpos⟩ := continuousAt_pos_nonterminalDensity_of_mem_regularSlice L.limit
      L.ordConnected hIl h.2.1 hsm (hGR j hj)
    exact ((hc.log hpos.ne').neg.sub continuousAt_const).continuousWithinAt
  have hae : ∀ᵐ z ∂(L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice _)),
      ∀ j, z ∈ Gj j → L.finalIntegrand τ h z = g z :=
    ae_all_iff.2 fun j => L.ae_finalIntegrand_eq_nonterminalDensity τ h (Gj j) (hGc j) (hGR j)
  have hfg : L.finalIntegrand τ h =ᵐ[ν] g := by
    filter_upwards [ae_restrict_of_ae hae, ae_iff.2 hUnull] with z hz hzU
    obtain ⟨j, hj⟩ := mem_iUnion.1 hzU
    exact hz j hj
  have hgm : AEStronglyMeasurable g ν := by
    rw [← hνU]
    exact hgU.aestronglyMeasurable hUm
  exact hgm.congr hfg.symm

end RicciFlow.Bamler.Structure
