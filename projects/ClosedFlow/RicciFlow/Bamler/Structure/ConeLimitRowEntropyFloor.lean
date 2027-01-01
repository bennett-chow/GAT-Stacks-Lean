/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitProperShells
import RicciFlow.Bamler.Structure.PotentialSublevelEntropy

/-! # The row entropy floor on compact shells of the almost-cone limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim. A shell point `z` has a bounded limit
potential, so on late rows the row potential at `chart i z` lies below a fixed
cutoff. The checked potential-sublevel estimate (`Cl_Y_prime_F`, through the
Gaussian bound and the Nash entropy variation bound) gives a floor for the
pointed Nash entropy of the re-pointed row at scale `1/10`. Positive-scale
monotonicity and the two-scale comparison extend it to all scales `r ≤ 1`.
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

/-- An entropy floor at scale `1/10` at a point of a slice `t ∈ [-2, -1]` of a
four-dimensional regular row with `kernelStart ≤ -4` extends to every scale
`r ≤ 1`, with loss `2 log 19`. -/
theorem ClosedUnitRicciSource.entropy_floor_of_tenth_scale
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) (ha4 : X.kernelStart ≤ -4)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (y : X.data.M) {B : ℝ}
    (hB : -B ≤ pointedNashEntropy X.data.S.base.metric X.kernel (t - 1 / 10) t y)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    -(B + 2 * Real.log 19) ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (t - r ^ 2) t y := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  have hn : 0 < Module.finrank ℝ E := by omega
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
  have hscal : ∀ x, (-2 : ℝ) ≤ S.scalar (t - 1) x := by
    intro x
    have hd : (1 : ℝ) ≤ t - 1 - a := by dsimp only [a]; linarith only [ht.1, ha4]
    have h := scalar_lower_bound_from_earlier_slice S X.data.isSolution
      (a := a) (t := t - 1) (by linarith only [hd])
      (fun s hs => hcarrier ⟨hs.1, by linarith only [hs.2, ht0]⟩)
      (fun s hs => hflow ⟨hs.1, by linarith only [hs.2, ht0]⟩) x
    simp only [hdim, Nat.cast_ofNat] at h
    have hq : (4 : ℝ) / (2 * (t - 1 - a)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith only [hd])]
      linarith only [hd]
    rw [neg_div] at h
    linarith only [h, hq]
  have hh := pointedNashEntropy_two_scale S X.data.isSolution hK hg ht0 hflowt hcart hn
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1) hta y hscal
  have harg : (1 : ℝ) / (1 / 10) * (1 - 2 * (-2) / 4 * (1 - 1 / 10)) = 19 := by norm_num
  simp only [SolutionOn.family, hdim, Nat.cast_ofNat, harg] at hh
  have hB' : -B ≤ pointedNashEntropy S.base.metric K (t - 1 / 10) t y := hB
  change -(B + 2 * Real.log 19) ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t y
  have h42 : (4 : ℝ) / 2 = 2 := by norm_num
  rw [h42] at hh
  linarith only [hh.2.1, h1, hB']

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The limit potential is bounded above on a shell. -/
theorem potential_lt_of_mem_shell (L : SplitStaticLimit k X y t) {a b R : ℝ} {z : L.Limit}
    (hz : z ∈ L.shell a b R) :
    L.potential z < L.entropy + (b + k * R ^ 2) / (4 * L.age) + 1 := by
  obtain ⟨hq, hc⟩ := hz
  have hsum : ∑ j : Fin k, L.coordinate j z ^ 2 ≤ k * R ^ 2 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      sq_le_sq' (abs_le.mp (hc j)).1 (abs_le.mp (hc j)).2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hage := L.age_pos
  have hle : L.potential z - L.entropy ≤ (b + k * R ^ 2) / (4 * L.age) := by
    rw [le_div_iff₀ (by positivity)]
    have hb := hq.2
    simp only [radialPotential] at hb
    nlinarith only [hb, hsum]
  linarith only [hle]

end SplitStaticLimit

/-- **The row entropy floor.** On late rows, the re-pointed row sources at the
chart images of a shell point have pointed Nash entropy at least
`-(potentialSublevelEntropyBudget A F + 2 log 19)` at every scale `r ≤ 1`,
where `F` bounds the limit potential on the shell. -/
theorem rowEntropyFloor (k : ℕ) : RowEntropyFloorStatement.{u} E k := by
  intro hdim A X δ y hrows htime _ t hage L a b R _
  let F := L.entropy + (b + k * R ^ 2) / (4 * L.age) + 1
  refine ⟨potentialSublevelEntropyBudget A F + 2 * Real.log 19, fun z hz => ?_⟩
  have hF := L.potential_lt_of_mem_shell hz
  filter_upwards [(L.tendsto_rowPotential z).eventually (gt_mem_nhds hF)] with i hi r hr
  let n := L.subsequence i
  let w := L.chart i z
  have hδ : δ n ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hrows.tolerance_pos n, hrows.tolerance_le n⟩
  have hinv : 4 ≤ (δ n)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : (X n).kernelStart ≤ -4 := by
    have ha := hrows.kernel_start n
    simp only [splittingStart, htime n, one_pow, mul_one, zero_sub] at ha
    linarith only [ha, hinv]
  have ht : t n ∈ Icc (-2 : ℝ) (-1) := by
    have h := hage n
    rw [htime n] at h
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hpot : kernelPotential (X n).data.S.base.metric (X n).kernel (t n) 0
      (X n).data.basepoint w < F := by
    have h : kernelPotential (X n).data.S.base.metric (X n).kernel (t n) (X n).time
        (X n).data.basepoint w < F := hi
    rwa [htime n] at h
  have hy : Real.exp (-F / 4) / 2 ≤ Real.exp (-kernelPotential (X n).data.S.base.metric
      (X n).kernel (t n) 0 (X n).data.basepoint w / 4) := by
    have he : Real.exp (-F / 4) ≤ Real.exp (-kernelPotential (X n).data.S.base.metric
        (X n).kernel (t n) 0 (X n).data.basepoint w / 4) :=
      Real.exp_le_exp.mpr (by linarith only [hpot])
    linarith only [he, Real.exp_pos (-F / 4)]
  have hB := (X n).entropy_lower_on_potential_sublevel hdim A F (htime n) hδ
    (hrows.kernel_start n) (hrows.regular n) (hrows.entropy n) (hrows.static n) ht w hy
  exact (X n).entropy_floor_of_tenth_scale hdim (htime n) ha4 (hrows.regular n) ht w hB hr

end RicciFlow.Bamler.Structure
