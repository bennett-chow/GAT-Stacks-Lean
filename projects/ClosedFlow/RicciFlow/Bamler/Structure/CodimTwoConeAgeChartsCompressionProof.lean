/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitSingleAge
import RicciFlow.Bamler.Structure.CodimTwoConeLocalChartsProof

/-! # Compression of radial cone charts at one age

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
lines 5915–5935 (the cone charts `ψᵢ` at the chosen slice, with `qᵢ`, the potentials `fᵢ` and
`fᵢ = Wᵢ + (qᵢ + Σ (yʲᵢ)²)/(4a)`).

Proof of the frozen child `CodimTwoConeAgeChartsCompressionStatementGen E n` of
`codimTwoConeSliceLimitGen_of_singleAge`. At the fixed age `a`, this is the proof of
`CodimTwoConeRadialChartsGen.potential_converges` (`CodimTwoConeLocalChartsProof.lean`) and of
`CodimTwoConeLocalChartsGen.toChartsGen` (`CodimTwoConeCharts.lean`), with the further
subsequence the identity; neither uses a second age.

* `CodimTwoConeRadialAgeChartsGen.agePotential_converges`: `fᵢ ∘ ψᵢ → W + (s² + |y|²)/(4a)`;
* `CodimTwoConeRadialAgeChartsGen.fullChart`: the compressed charts (`coneCompression` onto
  the largest good box of row `i`), smooth on the whole half-space, eventually equal to the
  charts near every compact subset;
* `CodimTwoConeRadialAgeChartsGen.toAgeChartsGen` and `codimTwoConeAgeChartsCompressionGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace CodimTwoConeRadialAgeChartsGen

variable {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
  {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {σ : ℕ → ℕ} {Link : Type}
  [Fintype Link] {a : ℝ}

/-! ## The potentials from the radial functions -/

/-- **The potentials converge at age `a`**: `fᵢ ∘ ψᵢ → W + (s² + |y|²)/(4a)` from
`qᵢ ∘ ψᵢ → s²`, `yᵢ ∘ ψᵢ → y` and `Wᵢ → W`, since `fᵢ = Wᵢ + (qᵢ + Σ (yʲᵢ)²)/(4a)` at time
`Tᵢ - a`. -/
theorem agePotential_converges (G : CodimTwoConeRadialAgeChartsGen X y σ Link a)
    (hσ : StrictMono σ) (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {W : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2)
    (hW : Tendsto (fun i => (X (σ i)).unitEntropy) atTop (𝓝 W)) (b : Link) :
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (σ i)).potential ((X (σ i)).T - a) (G.chart i b z))
      (fun z => W + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a)) := by
  intro K hK hKs p
  have htolτ : Tendsto (fun i => (X (σ i)).tolerance) atTop (𝓝 0) :=
    htol.comp hσ.tendsto_atTop
  have h4a : (4 * a) ≠ 0 := by linarith [ha.1]
  have hid : (fun i z => (X (σ i)).potential ((X (σ i)).T - a) (G.chart i b z)) =
      fun i z => (X (σ i)).unitEntropy + (1 / (4 * a)) *
        ((X (σ i)).radial (y (σ i)) ((X (σ i)).T - a) (G.chart i b z) +
        ∑ j, y (σ i) j ((X (σ i)).T - a) (G.chart i b z) *
          y (σ i) j ((X (σ i)).T - a) (G.chart i b z)) := by
    funext i z
    simp only [CodimTwoBadRowGen.radial, sub_sub_cancel, sq]
    rw [sub_add_cancel, ← mul_assoc, one_div_mul_cancel h4a, one_mul, add_sub_cancel]
  have hlim : (fun z : ConeHalfModel (codimTwoSplitDim n) =>
        W + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a)) =
      fun z => W + (1 / (4 * a)) * (z.1 ^ 2 + ∑ j, z.2 j * z.2 j) := by
    funext z
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [sq]
    ring
  rw [hid, hlim]
  refine mapCPConvergenceOn_affine_sumSq hK hW (κ := 1 / (4 * a))
    (Q := fun i z => (X (σ i)).radial (y (σ i)) ((X (σ i)).T - a) (G.chart i b z))
    (Q₀ := fun z => z.1 ^ 2)
    (Yf := fun j i z => y (σ i) j ((X (σ i)).T - a) (G.chart i b z))
    (Y₀ := fun j z => z.2 j)
    (G.radial_converges b K hK hKs p) (fun j => G.coordinate_converges b j K hK hKs p)
    (fun _ _ => (contDiff_fst.pow 2).contDiffAt)
    (fun j _ _ => (show ContDiff ℝ p fun z : ConeHalfModel (codimTwoSplitDim n) => z.2 j from
      ContDiff.comp (contDiff_piLp_apply (p := 2)) contDiff_snd).contDiffAt) ?_
  have htolev : ∀ᶠ i in atTop, (X (σ i)).tolerance ≤ 1 / 2 :=
    htolτ.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [G.chart_local K hK hKs, htolev] with i hi hti
  obtain ⟨U, hU, hKU, hsm, -⟩ := hi
  intro x hx
  have hxU : U ∈ 𝓝 x := hU.mem_nhds (hKU hx)
  have htm := (X (σ i)).tolerance_mem
  have h2 : (2 : ℝ) ≤ (X (σ i)).tolerance⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) htm.1]
    linarith
  have hband : (X (σ i)).T - a ∈
      Icc (splittingStart (X (σ i)).T (X (σ i)).tolerance 1)
        (splittingEnd (X (σ i)).T (X (σ i)).tolerance 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
    constructor <;> linarith [ha.1, ha.2, htm.2]
  have hp : ((p : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hYsm : ∀ j, ContDiffAt ℝ p
      (fun z => y (σ i) j ((X (σ i)).T - a) (G.chart i b z)) x := by
    intro j
    have h1 := splitting_component_contMDiff ((hsplit (σ i)).smooth j) hband
    have h3 := h1.comp_contMDiffOn (hsm b)
    exact ((contMDiffOn_iff_contDiffOn.mp h3).contDiffAt hxU).of_le hp
  have hf : ContDiffAt ℝ p (fun z => (X (σ i)).potential ((X (σ i)).T - a) (G.chart i b z))
      x := by
    have h1 := kernelPotential_contMDiff (X (σ i)).toLimitRow.heatKernel hband.1
      (sub_lt_self _ (by linarith [ha.1] : (0 : ℝ) < a)) le_rfl (X (σ i)).p
    have h3 := h1.comp_contMDiffOn (hsm b)
    exact ((contMDiffOn_iff_contDiffOn.mp h3).contDiffAt hxU).of_le hp
  refine ⟨?_, hYsm⟩
  exact (contDiffAt_const.mul (hf.sub contDiffAt_const)).sub
    (ContDiffAt.sum fun j _ => (hYsm j).pow 2)

/-! ## Compressing the charts -/

/-- Row `i` is good at level `m`: the charts are smooth and jointly injective on an open
neighbourhood of the outer closed ball of the `m`-th box. -/
def Good (G : CodimTwoConeRadialAgeChartsGen X y σ Link a) (i m : ℕ) : Prop :=
  ∃ U : Set (ConeHalfModel (codimTwoSplitDim n)), IsOpen U ∧
    closedBall (coneBoxCentre (codimTwoSplitDim n) m) (coneBoxOuter m) ⊆ U ∧
    (∀ b : Link, ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞
      (G.chart i b) U) ∧
    InjOn (fun w : Link × ConeHalfModel (codimTwoSplitDim n) => G.chart i w.1 w.2)
      (univ ×ˢ U)

open Classical in
/-- The largest good level `m ≤ i` of row `i` (`0` if there is none). -/
def level (G : CodimTwoConeRadialAgeChartsGen X y σ Link a) (i : ℕ) : ℕ :=
  Nat.findGreatest (G.Good i) i

open Classical in
/-- The compressed chart: the chart after the compression of the level of row `i`, or the
constant map at the base point if that level is not good. -/
def fullChart (G : CodimTwoConeRadialAgeChartsGen X y σ Link a) (i : ℕ) (b : Link) :
    ConeHalfModel (codimTwoSplitDim n) → (X (σ i)).M :=
  if G.Good i (G.level i) then
    G.chart i b ∘ coneCompression (codimTwoSplitDim n) (G.level i)
  else fun _ => (X (σ i)).p

theorem eventually_good (G : CodimTwoConeRadialAgeChartsGen X y σ Link a) (M : ℕ) :
    ∀ᶠ i in atTop, M ≤ G.level i ∧ G.Good i (G.level i) := by
  classical
  have hK : IsCompact (closedBall (coneBoxCentre (codimTwoSplitDim n) M) (coneBoxOuter M)) :=
    isCompact_closedBall _ _
  filter_upwards [G.chart_local _ hK (fun z hz => coneBox_pos hz),
    eventually_ge_atTop M] with i hi hiM
  have hg : G.Good i M := hi
  exact ⟨Nat.le_findGreatest hiM hg, Nat.findGreatest_spec hiM hg⟩

/-- On a compact subset of `{s > 0}` the compressed charts eventually agree with the charts
near every point, and the charts are jointly injective there. -/
theorem eventually_fullChart_eq (G : CodimTwoConeRadialAgeChartsGen X y σ Link a)
    {K : Set (ConeHalfModel (codimTwoSplitDim n))} (hK : IsCompact K)
    (hKs : K ⊆ {z | 0 < z.1}) :
    ∀ᶠ i in atTop, (∀ b, ∀ z ∈ K, G.fullChart i b =ᶠ[𝓝 z] G.chart i b) ∧
      InjOn (fun w : Link × ConeHalfModel (codimTwoSplitDim n) => G.chart i w.1 w.2)
        (univ ×ˢ K) := by
  obtain ⟨M, hM⟩ := exists_coneBox hK hKs
  filter_upwards [G.eventually_good M] with i hi
  obtain ⟨hMi, hgood⟩ := hi
  have hKm := hM _ hMi
  refine ⟨fun b z hz => ?_, ?_⟩
  · simp only [fullChart, hgood, ↓reduceIte]
    exact (coneCompression_eventuallyEq (hKm hz)).fun_comp (G.chart i b)
  · obtain ⟨U, -, hU, -, hinj⟩ := hgood
    exact hinj.mono (prod_mono le_rfl (hKm.trans (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (coneBoxRadius_lt_outer _).le).trans hU))))

theorem fullChart_smooth (G : CodimTwoConeRadialAgeChartsGen X y σ Link a) (i : ℕ)
    (b : Link) :
    ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞ (G.fullChart i b)
      {z | 0 < z.1} := by
  unfold fullChart
  split_ifs with h
  · obtain ⟨U, -, hU, hsm, -⟩ := h
    exact ((hsm b).mono hU).comp (coneCompression_contDiff _).contMDiff.contMDiffOn
      fun z _ => coneCompression_mem _ z
  · exact contMDiffOn_const

/-- **The compressed radial charts at age `a` are cone charts at age `a`.** -/
def toAgeChartsGen (G : CodimTwoConeRadialAgeChartsGen X y σ Link a) (hσ : StrictMono σ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {W : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2)
    (hW : Tendsto (fun i => (X (σ i)).unitEntropy) atTop (𝓝 W)) :
    CodimTwoConeAgeChartsGen X y σ Link W a where
  chart := G.fullChart
  chart_smooth := G.fullChart_smooth
  chart_injOn K hK hKs := by
    filter_upwards [G.eventually_fullChart_eq hK hKs] with i hi
    exact hi.2.congr fun w hw => ((hi.1 w.1 w.2 hw.2).eq_of_nhds).symm
  coordinate_converges b j K hK hKs p := by
    refine mapCPConvergenceOn_congr (G.coordinate_converges b j K hK hKs p) ?_
    filter_upwards [G.eventually_fullChart_eq hK hKs] with i hi z hz
    exact (hi.1 b z hz).fun_comp _
  potential_converges b K hK hKs p := by
    refine mapCPConvergenceOn_congr
      (G.agePotential_converges hσ htol hsplit ha hW b K hK hKs p) ?_
    filter_upwards [G.eventually_fullChart_eq hK hKs] with i hi z hz
    exact (hi.1 b z hz).fun_comp _
  metric_converges b K hK hKs p := by
    refine mapCPConvergenceOn_congr (G.metric_converges b K hK hKs p) ?_
    filter_upwards [G.eventually_fullChart_eq hK hKs] with i hi q hq
    exact coneChartMetricCoord_eventuallyEq _ (hi.1 b q.1 hq.1)
  exhausts ρ hρ := by
    obtain ⟨K, hK, hKs, hev⟩ := G.exhausts ρ hρ
    refine ⟨K, hK, hKs, ?_⟩
    filter_upwards [hev, G.eventually_fullChart_eq hK hKs] with i h1 h2
    exact h1.trans (iUnion_mono fun b =>
      (image_congr fun z hz => ((h2.1 b z hz).eq_of_nhds).symm).subset)

end CodimTwoConeRadialAgeChartsGen

/-- **Compression of radial cone charts at one age (lines 5915–5935)**, proved. -/
theorem codimTwoConeAgeChartsCompressionGen (n : ℕ) :
    CodimTwoConeAgeChartsCompressionStatementGen.{u} E n := by
  intro Y X y σ hσ htol hsplit Link _ a W ha hW G
  exact ⟨G.toAgeChartsGen hσ htol hsplit ha hW⟩

end RicciFlow.Bamler.Structure
