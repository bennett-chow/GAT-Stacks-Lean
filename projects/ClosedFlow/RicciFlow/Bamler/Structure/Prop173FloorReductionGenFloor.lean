/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorReductionGen
import RicciFlow.Bamler.Structure.PotentialSublevelEntropyGen
import RicciFlow.Bamler.Structure.Prop173FloorReductionGenFloorChains

/-! # The floor from the factor-ten improvement in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_curv_bound_slice` (line 6981) on
good fibers: `Cl_Y_prime_F`, `Cl_r_pp_point_picking` and `Lem_improve_rrm_10`
(lines 7078–7150). This file proves `SplitFiberFloorOfImprovementStatementGen`
(`splitFiberFloorOfImprovementGen`), following `selectedFiberFactorTen_of_children`:

* `Cl_Y_prime_F` (`normalizedSplitRowsGen_entropy_floor`): an entropy floor at fiber points of
  bounded potential at every age `≤ 1/10`, from
  `ClosedUnitRicciSource.entropy_lower_on_potential_sublevel_gen` and the monotonicity of the
  Nash entropy in the age;
* the point picking on the compact fiber `y(t, ·)⁻¹(a)` with its intrinsic path distance
  (`exists_potential_radius_point_picking_of_chains` with `exists_short_subsetPath_chain`);
  the oscillation input is part (ii) of `SplitFiberGoodGen`;
* `Lem_improve_rrm_10` at the picked point, with the splitting of part (i) of
  `SplitFiberGoodGen`; a picked radius below the floor contradicts `r_Rm ≥ 10 r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **`Cl_Y_prime_F` on normalized rows with `k` coordinates.** A potential cutoff `G` gives one
entropy floor at every point of the slices `[-2,-1]` with potential `≤ G`, at every age
`≤ 1/10` (as `potentialSublevelEntropyFloor`). -/
theorem normalizedSplitRowsGen_entropy_floor (hn : 0 < Module.finrank ℝ E) {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : NormalizedSplitRowsGen k A X δ y)
    (G : ℝ) (i : ℕ) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (x : (X i).data.M)
    (hx : kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤ G)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (1 / 10)) :
    -potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A G ≤
      pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t - τ) t x := by
  have htime := hrows.time_eq i
  have hy : Real.exp (-G / 4) / 2 ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
      (X i).kernel t 0 (X i).data.basepoint x / 4) := by
    have h1 : Real.exp (-G / 4) ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
        (X i).kernel t 0 (X i).data.basepoint x / 4) :=
      Real.exp_le_exp.mpr (by linarith only [hx])
    linarith only [h1, Real.exp_pos (-G / 4)]
  have h0 := (X i).entropy_lower_on_potential_sublevel_gen hn A G htime
    ⟨hrows.tolerance_pos i, hrows.tolerance_le i⟩
    (by rw [htime]; exact hrows.kernel_start i) (by rw [htime]; exact hrows.regular i)
    (hrows.entropy i) (hrows.static i) ht x hy
  have hδ := hrows.tolerance_pos i
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hrows.tolerance_le i]
  have hks : (X i).kernelStart ≤ -4 := by
    have hh := hrows.kernel_start i
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hJ := hrows.regular i
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric (X i).kernelStart 0 (X i).kernel := by
    have hh := (X i).isKernel
    rwa [htime] at hh
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo (X i).kernelStart t ⊆ (X i).domain.regular :=
    fun s hs => hJ ⟨hs.1.le, hs.2.le.trans (by linarith only [ht.2])⟩
  have hcarrier : Icc (X i).kernelStart t ⊆ (X i).domain.carrier :=
    fun s hs => (X i).domain.regular_subset (hJ ⟨hs.1, hs.2.trans (by linarith only [ht.2])⟩)
  have hmono := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution hK hg
    (by linarith only [ht.2] : t ≤ 0) hflow hcarrier hn x
  have hcmp := hmono ⟨hτ.1, by linarith only [hτ.2, hks, ht.1]⟩
    ⟨by norm_num, by linarith only [hks, ht.1]⟩ hτ.2
  exact h0.trans hcmp

/-- A point with `e^{-F/4}/2 < e^{-f/4}` has `f < F + 3`. -/
private theorem lt_add_three_of_half_exp_lt' {F f : ℝ}
    (h : Real.exp (-F / 4) / 2 < Real.exp (-f / 4)) : f < F + 3 := by
  have h1 : Real.exp (-F / 4) / 2 = Real.exp (-F / 4 - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log two_pos]
  rw [h1] at h
  have h2 := Real.exp_lt_exp.mp h
  have h3 := Real.log_two_lt_d9
  linarith only [h2, h3]

/-- **The floor from the factor-ten improvement, dimension `n`.** Bamler III,
`Lem_curv_bound_slice` (line 6981) on good fibers. -/
theorem splitFiberFloorOfImprovementGen (n : ℕ) :
    SplitFiberFloorOfImprovementStatementGen.{u} E n := by
  intro hImp hdim hn A
  have hn0 : 0 < Module.finrank ℝ E := by omega
  choose Df εf hDf hεf _hεf100 hTenf using hImp hdim hn
  let Ym : ℕ → ℝ := fun m => potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A (m : ℝ)
  let εm : ℕ → ℝ := fun m => min (εf (Ym m)) (1 / 4)
  have hεm : ∀ m, εm m ∈ Ioc (0 : ℝ) (1 / 4) := fun m =>
    ⟨lt_min (hεf _) (by norm_num), min_le_right _ _⟩
  refine ⟨εm, hεm, ?_⟩
  intro X δ y hrows t a ht ha hreg hgood F
  -- the cutoff index and the constants it fixes
  let m : ℕ := max 1 (Nat.ceil (F + 3))
  have hmF : F + 3 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨Cosc, hCosc, hev⟩ := hgood m
  let ε := εm m
  have hε : ε ∈ Ioc (0 : ℝ) (1 / 4) := hεm m
  let Y := Ym m
  have hεf' : ε ≤ εf Y := min_le_left _ _
  let Dt := Df Y
  let hs : ℝ := min (1 / 20) (Real.sqrt (ε / 10))
  have hhs : 0 < hs := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith only [hε.1]))
  let thr := potentialRadiusPointPickingThreshold Cosc F Dt
  have hthr := potentialRadiusPointPickingThreshold_mem hCosc F Dt
  refine ⟨min thr hs, lt_min hthr.1 hhs, ?_⟩
  filter_upwards [hev] with i hgi
  intro x hx hxF
  by_contra hlt
  rw [not_le] at hlt
  -- facts about the row
  have htime := hrows.time_eq i
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hδ4]
  have hst0 : splittingStart 0 (δ i) 1 ≤ -4 := by
    simp only [splittingStart, one_pow, mul_one, zero_sub]
    linarith only [hinv]
  have hend0 : -(1 / 4 : ℝ) ≤ splittingEnd 0 (δ i) 1 := by
    simp only [splittingEnd, one_pow, mul_one, zero_sub]
    linarith only [hδ4]
  have hks : (X i).kernelStart ≤ -4 := (hrows.kernel_start i).trans hst0
  have hJ := hrows.regular i
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric (X i).kernelStart 0 (X i).kernel := by
    have hh := (X i).isKernel
    rwa [htime] at hh
  have hti := ht i
  have htIcc : t i ∈ Icc (-2 : ℝ) (-1) := ⟨hti.1.le, hti.2.le⟩
  have htJ : t i ∈ (X i).domain.carrier :=
    (X i).domain.regular_subset (hJ ⟨by linarith only [hks, hti.1], by linarith only [hti.2]⟩)
  have hpot_le (x' : (X i).data.M) (hu : Real.exp (-F / 4) / 2 < Real.exp
      (-kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x' / 4)) :
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x' ≤ (m : ℝ) := by
    have hh := lt_add_three_of_half_exp_lt' hu
    linarith only [hh, hmF]
  -- the fiber, a compact subset
  have htband : t i ∈ Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) :=
    ⟨hst0.trans (by linarith only [hti.1]), by linarith only [hend0, hti.2]⟩
  have hycont : ∀ j, Continuous (y i j (t i)) := fun j =>
    (splitting_component_contMDiff ((hrows.split i).smooth j) htband).continuous
  have hclosed : IsClosed (splitFiber (y i) (t i) (a i)) := by
    have heq : splitFiber (y i) (t i) (a i) = ⋂ j, {x' | y i j (t i) x' = a i j} := by
      ext x'
      simp only [splitFiber, mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun j => isClosed_eq (hycont j) continuous_const
  let Fib := ↥(splitFiber (y i) (t i) (a i))
  have : CompactSpace Fib := isCompact_iff_compactSpace.mp hclosed.isCompact
  let d : Fib → Fib → ℝ≥0∞ := fun z z' =>
    subsetPathEDist ((X i).data.S.base.metric (t i)) (splitFiber (y i) (t i) (a i)) z.1 z'.1
  have hchain : ∀ (q z : Fib) (R : ℝ), 0 < R → d q z < ENNReal.ofReal (Dt * R) →
      ∀ m' : ℕ, 20 * Dt < (m' : ℝ) → ∃ p : ℕ → Fib, p 0 = q ∧ p m' = z ∧
        ∀ k < m', d (p k) (p (k + 1)) < ENNReal.ofReal (R / 20) := by
    intro q z R hR hqz m' hm'
    obtain ⟨p, hp0, hpm, hpS, hstep⟩ := exists_short_subsetPath_chain
      ((X i).data.S.base.metric (t i)) (splitFiber (y i) (t i) (a i)) q.1 z.1 (hDf Y) hR hqz
      m' hm'
    exact ⟨fun k => ⟨p k, hpS k⟩, Subtype.ext hp0, Subtype.ext hpm, hstep⟩
  -- the quarter-power oscillation on the fiber (part (ii) of `SplitFiberGoodGen`)
  have hosc : ∀ z z' : Fib, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
      h ≤ (curvatureRadius (X i).data.S z.1 (t i)).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential (X i).data.S.base.metric
        (X i).kernel (t i) 0 (X i).data.basepoint z.1 / 4) →
      d z z' < ENNReal.ofReal (h / 10) →
      |Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
          (X i).data.basepoint z.1 / 4) -
        Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
          (X i).data.basepoint z'.1 / 4)| ≤ Cosc * h ^ (1 / 4 : ℝ) :=
    fun z z' h hh hhr hu hd => hgi.2 z.1 z.2 z'.1 z'.2 h hh hhr (hpot_le z.1 hu) hd
  -- point picking (`Cl_r_pp_point_picking`)
  obtain ⟨q, huq, hqp, hqthr, hball⟩ := exists_potential_radius_point_picking_of_chains
    (X i).data.S (X i).data.isSolution (X i).interval (X i).regular hK
    (by linarith only [hks, hti.1] : (X i).kernelStart ≤ t i)
    (by linarith only [hti.2] : t i < 0) le_rfl htJ (X i).data.basepoint
    d (fun z : Fib => z.1) continuous_subtype_val hCosc (hDf Y) hchain hosc
    (⟨x, hx⟩ : Fib) hxF (hlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  -- the factor-ten improvement at the picked point (`Lem_improve_rrm_10`)
  have hqfin : curvatureRadius (X i).data.S q.1 (t i) ≠ ⊤ := ne_top_of_lt hqthr
  let r := (curvatureRadius (X i).data.S q.1 (t i)).toReal
  have hrpos : 0 < r :=
    ENNReal.toReal_pos (curvatureRadius_pos _ (X i).data.isSolution htJ _).ne' hqfin
  have hrρ : r < min thr hs := by
    have hh : curvatureRadius (X i).data.S q.1 (t i) < ENNReal.ofReal (min thr hs) :=
      hqp.trans_lt hlt
    have h2 := (ENNReal.toReal_lt_toReal hqfin ENNReal.ofReal_ne_top).mpr hh
    rwa [ENNReal.toReal_ofReal (lt_min hthr.1 hhs).le] at h2
  have hrs : r < hs := hrρ.trans_le (min_le_right _ _)
  have hr20 : r ≤ 1 / 20 := hrs.le.trans (min_le_left _ _)
  have hr2 : r ^ 2 ≤ ε / 10 := by
    have hsq : r ≤ Real.sqrt (ε / 10) := hrs.le.trans (min_le_right _ _)
    exact (Real.le_sqrt hrpos.le (by linarith only [hε.1])).mp hsq
  have hage : ε⁻¹ * r ^ 2 ≤ 1 / 10 := by
    rw [inv_mul_le_iff₀ hε.1]
    linarith only [hr2]
  have hstart : -4 ≤ splittingStart (t i) ε r := by
    simp only [splittingStart]
    linarith only [hage, hti.1]
  have hr400 : r ^ 2 ≤ 1 / 400 := by nlinarith only [hr20, hrpos]
  have hfq := hpot_le q.1 huq
  obtain ⟨B, hBdet, hBs, hBst⟩ := hgi.1 q.1 q.2 hfq r ⟨hrpos, by linarith only [hr20]⟩
  have hband : Icc (splittingStart (t i) ε r) (t i + r ^ 2) ⊆
      Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) :=
    Icc_subset_Icc (hst0.trans hstart) (by linarith only [hti.2, hend0, hr400])
  have hten := hTenf Y ε ⟨hε.1, hεf'⟩ (X i) (y i) (t i) (a i) q.1 r B hrpos hBdet (ha i)
    (fun s hs' => hJ ⟨hks.trans (hstart.trans hs'.1), by linarith only [hs'.2, hti.2, hr400]⟩)
    (hks.trans hstart) (by rw [htime]; linarith only [hti.2, hr400])
    (fun j => ((hrows.split i).smooth j).mono (prod_mono hband subset_rfl))
    (fun j s hs' x' => ((hrows.split i).heat j s (hband hs') x').mono hband)
    (normalizedSplitRowsGen_entropy_floor hn0 hrows (m : ℝ) i htIcc q.1 hfq
      ⟨by have := hε.1; positivity, hage⟩)
    (ENNReal.ofReal_toReal hqfin).le hBs hBst (hreg i)
    ⟨q.2, fun p' hp' hd =>
      (ENNReal.ofReal_le_ofReal (hball ⟨p', hp'⟩ hd)).trans ENNReal.ofReal_toReal_le⟩
  rw [← ENNReal.ofReal_toReal hqfin, ENNReal.ofReal_le_ofReal_iff hrpos.le] at hten
  linarith only [hten, hrpos]

end RicciFlow.Bamler.Structure
