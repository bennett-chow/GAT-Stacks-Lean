/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellProperShells
import RicciFlow.Bamler.Structure.ConeLimitRowEntropyFloor
import RicciFlow.Bamler.Structure.PotentialSublevelEntropyGen

/-! # The row entropy floor on compact shells, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim. The mirror of `ConeLimitRowEntropyFloor` in
dimension `n = finrank E`: the potential-sublevel estimate is
`entropy_lower_on_potential_sublevel_gen`, and the extension from scale `1/10` to scales
`r ≤ 1` loses `(n/2) log 19` (the scalar floor `-n/2` at `t - 1` gives the two-scale
factor `10 (1 + 9/10) = 19` in every dimension).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An entropy floor at scale `1/10` at a point of a slice `t ∈ [-2, -1]` of a regular row
with `kernelStart ≤ -4` extends to every scale `r ≤ 1`, with loss `(n/2) log 19`,
`n = finrank E`. -/
theorem ClosedUnitRicciSource.entropy_floor_of_tenth_scale_gen
    (hn : 0 < Module.finrank ℝ E) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) (ha4 : X.kernelStart ≤ -4)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (y : X.data.M) {B : ℝ}
    (hB : -B ≤ pointedNashEntropy X.data.S.base.metric X.kernel (t - 1 / 10) t y)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    -(B + (Module.finrank ℝ E : ℝ) / 2 * Real.log 19) ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (t - r ^ 2) t y := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  have hnR : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hflowt : Ioo a t ⊆ X.domain.regular :=
    fun s hs => hflow ⟨hs.1, hs.2.trans_le ht0⟩
  have hcart : Icc a t ⊆ X.domain.carrier :=
    fun s hs => hcarrier ⟨hs.1, hs.2.trans ht0⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr.1 2
  have hr21 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2
  have hta : (1 : ℝ) ≤ t - a := by dsimp only [a]; linarith only [ht.1, ha4]
  have hanti := pointedNashEntropy_antitoneOn_scale S X.data.isSolution hK hg ht0
    hflowt hcart hn y
  have h1 : pointedNashEntropy S.base.metric K (t - 1) t y ≤
      pointedNashEntropy S.base.metric K (t - r ^ 2) t y :=
    hanti ⟨hr2, hr21.trans hta⟩ ⟨one_pos, hta⟩ hr21
  have hscal : ∀ x, -((Module.finrank ℝ E : ℝ) / 2) ≤ S.scalar (t - 1) x := by
    intro x
    have hd : (1 : ℝ) ≤ t - 1 - a := by dsimp only [a]; linarith only [ht.1, ha4]
    have h := scalar_lower_bound_from_earlier_slice S X.data.isSolution
      (a := a) (t := t - 1) (by linarith only [hd])
      (fun s hs => hcarrier ⟨hs.1, by linarith only [hs.2, ht0]⟩)
      (fun s hs => hflow ⟨hs.1, by linarith only [hs.2, ht0]⟩) x
    have hq : (Module.finrank ℝ E : ℝ) / (2 * (t - 1 - a)) ≤
        (Module.finrank ℝ E : ℝ) / 2 :=
      div_le_div_of_nonneg_left hnR.le (by norm_num) (by linarith only [hd])
    rw [neg_div] at h
    linarith only [h, hq]
  have hh := pointedNashEntropy_two_scale S X.data.isSolution hK hg ht0 hflowt hcart hn
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1) hta y hscal
  have harg : (1 : ℝ) / (1 / 10) * (1 - 2 * -((Module.finrank ℝ E : ℝ) / 2) /
      (Module.finrank ℝ E : ℝ) * (1 - 1 / 10)) = 19 := by
    field_simp
    ring
  simp only [SolutionOn.family] at hh
  rw [harg] at hh
  have hB' : -B ≤ pointedNashEntropy S.base.metric K (t - 1 / 10) t y := hB
  change -(B + (Module.finrank ℝ E : ℝ) / 2 * Real.log 19) ≤
    pointedNashEntropy S.base.metric K (t - r ^ 2) t y
  linarith only [hh.2.1, h1, hB']

/-- **The row entropy floor, dimension `n`.** On late rows, the re-pointed row sources at
the chart images of a shell point have pointed Nash entropy at least
`-(potentialSublevelEntropyBudgetGen n A F + (n/2) log 19)` at every scale `r ≤ 1`, where
`F` bounds the limit potential on the shell. -/
theorem rowEntropyFloorGen (n k : ℕ) : RowEntropyFloorStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows htime _ t hage L a b R _
  have hn : 0 < Module.finrank ℝ E := by omega
  let F := L.entropy + (b + k * R ^ 2) / (4 * L.age) + 1
  refine ⟨potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A F +
    (Module.finrank ℝ E : ℝ) / 2 * Real.log 19, fun z hz => ?_⟩
  have hF : L.potential z < F := by
    have h := L.potential_le_of_mem_shell hz
    dsimp only [F]
    linarith only [h]
  filter_upwards [(L.tendsto_rowPotential z).eventually (gt_mem_nhds hF)] with i hi r hr
  let j := L.subsequence i
  let w := L.chart i z
  have hδ : δ j ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hrows.tolerance_pos j, hrows.tolerance_le j⟩
  have hinv : 4 ≤ (δ j)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : (X j).kernelStart ≤ -4 := by
    have ha := hrows.kernel_start j
    simp only [splittingStart, htime j, one_pow, mul_one, zero_sub] at ha
    linarith only [ha, hinv]
  have ht : t j ∈ Icc (-2 : ℝ) (-1) := by
    have h := hage j
    rw [htime j] at h
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hpot : kernelPotential (X j).data.S.base.metric (X j).kernel (t j) 0
      (X j).data.basepoint w < F := by
    have h : kernelPotential (X j).data.S.base.metric (X j).kernel (t j) (X j).time
        (X j).data.basepoint w < F := hi
    rwa [htime j] at h
  have hy : Real.exp (-F / 4) / 2 ≤ Real.exp (-kernelPotential (X j).data.S.base.metric
      (X j).kernel (t j) 0 (X j).data.basepoint w / 4) := by
    have he : Real.exp (-F / 4) ≤ Real.exp (-kernelPotential (X j).data.S.base.metric
        (X j).kernel (t j) 0 (X j).data.basepoint w / 4) :=
      Real.exp_le_exp.mpr (by linarith only [hpot])
    linarith only [he, Real.exp_pos (-F / 4)]
  have hB := (X j).entropy_lower_on_potential_sublevel_gen hn A F (htime j) hδ
    (hrows.kernel_start j) (hrows.regular j) (hrows.entropy j) (hrows.static j) ht w hy
  exact (X j).entropy_floor_of_tenth_scale_gen hn (htime j) ha4 (hrows.regular j) ht w hB hr

end RicciFlow.Bamler.Structure
