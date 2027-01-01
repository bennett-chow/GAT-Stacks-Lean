/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseChildren
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseWindow
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting

/-! # Dense determination of the point clause over two row-side children

`limitRowWholePrimeDense_of_children` proves `LimitRowWholePrimeDenseStatement E`
(`LimitRowSpacetimeWholeSequencePrimePoint.lean`) from the spatial-closeness child
`LimitRowWholePrimeDenseSpatialStatement E` and the kernel time-variation child
`LimitRowWholePrimeDenseTimeStatement E` (`LimitRowWholePrimeDenseChildren.lean`).

`Q` is a countable dense subset of `ℛ*` (second countability of the regular part,
`secondCountableTopology_regularPart_of_ordConnected`; `Q = ∅` when no glued maps exist). For
`x ∈ ℛ*`, a compact window `[a', b']` of its past and an error, pick `q ∈ Q` in the intersection
of the neighbourhood of the spatial child, the limit-side neighbourhood
`exists_nhds_eventually_kernelWindowGood` (a past-kernel ball) and the times `t(q) > b'` within
the `δ` of the time child. The good windows of `q` transfer to the limit `x`
(`exists_nhds_eventually_kernelWindowGood`) and then to the source points `(ψ_k x, sₖ)`
(`KernelWindowGood.changeSource`) at the cost of the `W₁` distance at `b'` of the backward kernels
of `(ψ_k q, τₖ)` and `(ψ_k x, sₖ)`, which is bounded through `(ψ_k x, τₖ)` by the two children.
A whole-sequence diagonal over windows and errors (`exists_tendsto_eventually_of_forall_eventually`,
`pointConvergesWithin_of_eventually_kernelWindowGood`) concludes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Dense determination of the point clause over its two row-side children.** -/
theorem limitRowWholePrimeDense_of_children
    (hsp : LimitRowWholePrimeDenseSpatialStatement.{u} E)
    (htv : LimitRowWholePrimeDenseTimeStatement.{u} E) :
    LimitRowWholePrimeDenseStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  have hRt : R.times = Iic 0 := hZ.2.1
  obtain ⟨Q, hQc, hQS, hQd⟩ : ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧
      Q ⊆ limitRowStar Z φ R C M a hI hIn hcompat ∧
      (Nonempty (LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) →
        ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ V ∈ 𝓝 x, (V ∩ Q).Nonempty) := by
    by_cases hD : Nonempty (LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
    · obtain ⟨D₀⟩ := hD
      have hoc : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
      have hnt : R.times.Nontrivial := by
        rw [hRt]
        exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
      have : SecondCountableTopology R.flow.regularPart :=
        secondCountableTopology_regularPart_of_ordConnected (F := R.flow) hoc hnt
      have : SecondCountableTopology (limitRowStar Z φ R C M a hI hIn hcompat) :=
        (Topology.IsEmbedding.inclusion D₀.star_subset_regular).secondCountableTopology
      obtain ⟨T, hTc, hTd⟩ :=
        TopologicalSpace.exists_countable_dense (limitRowStar Z φ R C M a hI hIn hcompat)
      refine ⟨Subtype.val '' T, hTc.image _, ?_, fun _ x hx V hV => ?_⟩
      · rintro _ ⟨y, _, rfl⟩
        exact y.2
      · have hV' : Subtype.val ⁻¹' V ∈ 𝓝 (⟨x, hx⟩ : limitRowStar Z φ R C M a hI hIn hcompat) :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds hV
        obtain ⟨y, hyV, hyT⟩ := mem_closure_iff_nhds.mp (hTd ⟨x, hx⟩) _ hV'
        exact ⟨y, hyV, y, hyT, rfl⟩
    · exact ⟨∅, countable_empty, empty_subset _, fun h => absurd h hD⟩
  refine ⟨Q, hQc, hQS, fun D hQ x hx s hs hsI => ?_⟩
  obtain ⟨hxt, -⟩ := id hx
  let xs : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime := fun k =>
    (Z (φ k)).slabPoint (s k) (hsI k) (D.map k x)
  refine ⟨xs, fun n => ⟨rfl, rfl⟩, ?_⟩
  have hstart : Tendsto (fun k => (Z (φ k)).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hZ.1.tendsto_atTop
  -- one window and one error
  have key : ∀ a' b' : ℝ, b' < x.time → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop,
      KernelWindowGood (C.reindex (Option.map id)) ∅
        (fun o => ((extend (P := fun o => limitRowFamily Z φ R (o.map id)) x xs o).time : ℝ))
        (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map id)) x xs o).time.2)
        x.point (Icc a' b') ε k (xs k).point := by
    intro a' b' hb' ε hε
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ≥0, 0 < r ∧ 4 * (r : ℝ≥0∞) ≤ ε := by
      have h4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
      obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h4
      refine ⟨r, ENNReal.coe_pos.mp hr0, ?_⟩
      calc 4 * (r : ℝ≥0∞) ≤ 4 * (ε / 4) := by gcongr
        _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    have hrE : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr hr0
    have hx' : x ∈ limitRowStar Z φ R C M a hI hIn hcompat := hx
    obtain ⟨δ, hδ, hB⟩ := htv Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x hx' r hrE
    obtain ⟨VA, hVA, hA⟩ := hsp Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x hx' r hrE
    have hb'R : b' ∈ R.times := by rw [hRt]; exact (hb'.trans hxt.2).le
    have hWR : Icc a' b' ⊆ R.times := fun t ht => by
      rw [hRt]; exact (ht.2.trans (hb'.trans hxt.2).le)
    obtain ⟨VL, hVL, hL⟩ := exists_nhds_eventually_kernelWindowGood
      (C.reindex (Option.map id)) (J := ∅) x a' ⟨b', hb'R⟩ hb' hWR r hr0
    have hct := R.flow.continuous_time.tendsto x
    have hV : VA ∩ VL ∩ {q : R.flow.SpaceTime | b' < q.time ∧
        (q.time : ℝ) ∈ Metric.ball (x.time : ℝ) δ} ∈ 𝓝 x :=
      inter_mem (inter_mem hVA hVL)
        ((hct.eventually (lt_mem_nhds hb')).and (hct.eventually_mem (Metric.ball_mem_nhds _ hδ)))
    obtain ⟨q, ⟨⟨hqA, hqL⟩, hqb, hqδ⟩, hqQ⟩ := hQd ⟨D⟩ x hx' _ hV
    have hqS := hQS hqQ
    obtain ⟨hqt, -⟩ := id hqS
    obtain ⟨xq, hxq, hconv⟩ := hQ q hqQ
    have hLq := hL q hqL xq hconv
    have hAq := hA q hqA hqS
    have hτ : Tendsto (lrwspTime Z φ q.time) atTop (𝓝 q.time) :=
      tendsto_lrwspTime Z φ hlt hqt.1 hqt.2
    filter_upwards [hLq, hAq, hB, hτ.eventually (lt_mem_nhds hqb),
      hτ.eventually_mem (Metric.isOpen_ball.mem_nhds hqδ), hs.eventually (lt_mem_nhds hb'),
      hs.eventually_mem (Metric.ball_mem_nhds _ hδ), hstart.eventually (eventually_le_atBot b')]
      with k hLk hAk hBk hτb hτδ hsb hsδ hstk
    have hqk := hxq k
    set F := (Z (φ k)).slabPair.flow
    have hneg : ((xq k).time : ℝ) < 0 := by
      rw [hqk.1]; exact (lrwspTime_mem Z φ q.time k).2
    obtain ⟨y', hy't, hy'p⟩ : ∃ y' : (Z (φ k)).slabPair.flow.SpaceTime,
        y'.time = (xq k).time ∧ Subtype.val y'.point = D.map k x :=
      ⟨(Z (φ k)).slabPointAt (xq k).time hneg (D.map k x), rfl, rfl⟩
    let b'' : (Z (φ k)).slabPair.times := ⟨b', hstk, (hb'.trans hxt.2).le⟩
    have hbq : b'' ≤ (xq k).time := by
      change (b' : ℝ) ≤ ((xq k).time : ℝ)
      rw [hqk.1]; exact hτb.le
    have hbq' : b'' ≤ y'.time := by rw [hy't]; exact hbq
    have hbx : (b'' : ℝ) < (xs k).time := hsb
    have hc := KernelWindowGood.changeSource
      (P := fun o => limitRowFamily Z φ R (o.map id)) (C := C.reindex (Option.map id))
      x xq xs b'' hLk hbq hbx
    refine hc.mono_error ?_
    have hsp' : wassersteinOnePrimal (F.kernelProbability b'' (xq k).time hbq (xq k).point)
        (F.kernelProbability b'' y'.time hbq' y'.point) ≤ r :=
      hAk (xq k) y' hqk.1 hy't.symm hqk.2 hy'p b'' hbq hbq'
    have hy'δ : |(y'.time : ℝ) - x.time| < δ := by
      rw [hy't, hqk.1, ← Real.dist_eq]; exact hτδ
    have hxsδ : |((xs k).time : ℝ) - x.time| < δ := by
      rw [← Real.dist_eq]; exact hsδ
    have htime : wassersteinOnePrimal (F.kernelProbability b'' (xs k).time hbx.le (xs k).point)
        (F.kernelProbability b'' y'.time hbq' y'.point) ≤ r := by
      rcases le_total y'.time (xs k).time with h1 | h1
      · refine (F.wassersteinOnePrimal_kernel_mono_of_terminal_times b'' y'.time (xs k).time
          y'.time hbq' h1 le_rfl (xs k).point y'.point).trans ?_
        rw [kernelProbability_self]
        exact hBk y' (xs k) hy'p rfl hy'δ hxsδ h1
      · refine (F.wassersteinOnePrimal_kernel_mono_of_terminal_times b'' (xs k).time
          (xs k).time y'.time hbx.le le_rfl h1 (xs k).point y'.point).trans ?_
        rw [kernelProbability_self, wassersteinOnePrimal_comm]
        exact hBk (xs k) y' rfl hy'p hxsδ hy'δ h1
    have htri := wassersteinOnePrimal_triangle
      (F.kernelProbability b'' (xs k).time hbx.le (xs k).point)
      (F.kernelProbability b'' y'.time hbq' y'.point)
      (F.kernelProbability b'' (xq k).time hbq (xq k).point)
    rw [wassersteinOnePrimal_comm (F.kernelProbability b'' (xq k).time hbq (xq k).point)] at hsp'
    calc 2 * (r : ℝ≥0∞) + wassersteinOnePrimal
          (F.kernelProbability b'' (xs k).time hbx.le (xs k).point)
          (F.kernelProbability b'' (xq k).time hbq (xq k).point)
        ≤ 2 * (r : ℝ≥0∞) + (r + r) := by gcongr; exact htri.trans (add_le_add htime hsp')
      _ = 4 * (r : ℝ≥0∞) := by ring
      _ ≤ ε := hr
  -- the whole-sequence diagonal over windows
  let wa : ℕ → ℝ := fun j => (x.time : ℝ) - (j + 1)
  let wb : ℕ → ℝ := fun j => (x.time : ℝ) - 1 / ((j : ℝ) + 1)
  have hwb : ∀ j, wb j < x.time := fun j => by
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    simp only [wb]; linarith
  obtain ⟨m, hm, hgood⟩ := exists_tendsto_eventually_of_forall_eventually
    (Q := fun j k => KernelWindowGood (C.reindex (Option.map id)) ∅
        (fun o => ((extend (P := fun o => limitRowFamily Z φ R (o.map id)) x xs o).time : ℝ))
        (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map id)) x xs o).time.2)
        x.point (Icc (wa j) (wb j)) ((j : ℝ≥0∞)⁻¹) k (xs k).point)
    fun j => key (wa j) (wb j) (hwb j) _ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top j))
  refine pointConvergesWithin_of_eventually_kernelWindowGood (C.reindex (Option.map id)) _ _ _
    hs (fun k => Icc (wa (m k)) (wb (m k))) ?_ (fun k => ((m k : ℕ) : ℝ≥0∞)⁻¹)
    (ENNReal.tendsto_inv_nat_nhds_zero.comp hm) hgood
  intro a₁ b₁ hab
  rcases le_or_gt a₁ b₁ with hle | hlt'
  · have hb₁ : b₁ < x.time := (hab ⟨hle, le_rfl⟩).2
    have h1 : ∀ᶠ j : ℕ in atTop, x.time - a₁ ≤ (j : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    have h2 : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) ≤ x.time - b₁ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds (by linarith))
    filter_upwards [hm.eventually (h1.and h2)] with k hk
    refine Icc_subset_Icc ?_ ?_
    · simp only [wa]; linarith [hk.1]
    · simp only [wb]; linarith [hk.2]
  · refine Eventually.of_forall fun k => ?_
    rw [Icc_eq_empty_of_lt hlt']
    exact empty_subset _

end RicciFlow.Bamler.Structure
