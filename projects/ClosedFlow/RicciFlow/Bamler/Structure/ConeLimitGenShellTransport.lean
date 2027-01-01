/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellRadialSplitting
import RicciFlow.Bamler.Structure.ConeLimitGenShellEntropyFloor
import RicciFlow.Bamler.Structure.ConeLimitRowShellTransport

/-! # Row shell points lie in a transport ball of the pole, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim in the proof of
`Thm_limit_from_almost_cone` (source line 5811, the appeal to `Lem_nu_Pstar_bound`). The
mirror of `ConeLimitRowShellTransport` in dimension `n = finrank E`. The center-distance
bound is that of the first half of `entropy_lower_on_potential_sublevel_gen`: the two-scale
loss `7 n` and the Gaussian constants of dimension `n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open RicciFlow.Bamler.Variance RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The center-distance bound of a potential sublevel, in dimension `n`. -/
def potentialSublevelCenterBoundGen (n : ℕ) (A F : ℝ) : ℝ :=
  Real.sqrt (18 * max 1 (F + (A + 7 * (n : ℝ)) + Real.log (gaussianKernelBound n (-2) 1) +
    (n : ℝ) / 2 * Real.log (4 * Real.pi)))

/-- **A potential sublevel point is near an actual H_n-center of the pole, dimension `n`.**
On an actual regular unit row, a point `y` of a slice `t ∈ [-2, -1]` whose potential is at
most `F` lies within `potentialSublevelCenterBoundGen n A F` of an actual H_n-center of the
pole at time `t`, `n = finrank E`. -/
theorem ClosedUnitRicciSource.exists_center_near_of_potential_le_gen
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (y : X.data.M)
    (hf : kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint y ≤ F) :
    ∃ z, IsHnCenter X.data.S.base.metric X.kernel X.data.basepoint X.time t z ∧
      (riemannianEDistOf (X.data.S.base.metric t) z y).toReal ≤
        potentialSublevelCenterBoundGen (Module.finrank ℝ E) A F := by
  let S := X.data.S
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  have hnR : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hnR1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at ha
    dsimp only [a]
    linarith only [ha, hinv]
  have hR (s : ℝ) (hs : s ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      -1 ≤ metricScalarAt (S.base.metric s) x := by
    have hband : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hs.1, hs.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hband x
    simp only [inv_one, one_pow, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hNu (v : ℝ) (hv : v ∈ Icc (1 : ℝ) 3) :
      -(A + 7 * (Module.finrank ℝ E : ℝ)) ≤ pointedNashEntropy S.base.metric K (-v) 0 p := by
    have hh := pointedNashEntropy_two_scale S X.data.isSolution hK hg le_rfl hflow hcarrier
      hn (by norm_num : (0 : ℝ) < 1) hv.1 (by linarith only [ha4, hv.2] : v ≤ 0 - a) p
      (fun x => show (-1 : ℝ) ≤ S.scalar (0 - v) x by
        simpa only [SolutionOn.scalar, SolutionFamily.scalar, zero_sub] using
          hR (-v) ⟨by linarith only [hv.2], by linarith only [hv.1]⟩ x)
    simp only [SolutionOn.family, div_one, zero_sub] at hh
    have hw0 : 0 ≤ 2 * (v - 1) / (Module.finrank ℝ E : ℝ) :=
      div_nonneg (by linarith only [hv.1]) hnR.le
    have hw4 : 2 * (v - 1) / (Module.finrank ℝ E : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hnR]
      nlinarith only [hv.1, hv.2, hnR1]
    have he : 1 - 2 * (-1 : ℝ) / (Module.finrank ℝ E : ℝ) * (v - 1) =
        1 + 2 * (v - 1) / (Module.finrank ℝ E : ℝ) := by ring
    have hq : v * (1 - 2 * (-1 : ℝ) / (Module.finrank ℝ E : ℝ) * (v - 1)) ≤ 15 := by
      rw [he]
      nlinarith only [hv.1, hv.2, hw0, hw4,
        mul_nonneg (sub_nonneg.mpr hv.2) (by linarith only [hw0] :
          (0 : ℝ) ≤ 1 + 2 * (v - 1) / (Module.finrank ℝ E : ℝ))]
    have hlog := (Real.log_le_log hh.1 hq).trans
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15))
    have hlog' := mul_le_mul_of_nonneg_left hlog
      (by positivity : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2)
    have hN' : -A ≤ pointedNashEntropy S.base.metric K (-1) 0 p := by
      simpa only [ClosedUnitRicciSource.entropy, htime, zero_sub, S, K, p] using hN
    linarith only [hh.2.1, hlog', hN']
  have ht0 : t < 0 := by linarith only [ht.2]
  have hτ : 0 < 0 - t := sub_pos.mpr ht0
  have hat : a ≤ t := by linarith only [ha4, ht.1]
  have hRmin : ∀ x, -2 / (0 - t) ≤ metricScalarAt (S.base.metric t) x := by
    intro x
    apply le_trans _ (hR t ⟨by linarith only [ht.1], ht.2⟩ x)
    apply (div_le_iff₀ hτ).mpr
    linarith only [ht.1]
  have hgau := (kernel_gaussian_bounds S X.data.isSolution hK hg hflow hcarrier hat ht0
    le_rfl hn (-2 / (0 - t)) hRmin (by norm_num : (0 : ℝ) < 1) p).1
  have hSR : ∀ r ∈ Ioo a 0, ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (S.base.metric r) x v v ≤
        deriv (fun q => (S.base.metric q).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR hat ht0.le le_rfl p
  have hgaussian := hgau z hz y
  have hRparam : (-2 / (0 - t)) * (0 - t) = -2 := div_mul_cancel₀ _ hτ.ne'
  simp only [SolutionOn.family, hRparam, show (8 + 1 : ℝ) = 9 by norm_num] at hgaussian
  have hC : 0 < gaussianKernelBound (Module.finrank ℝ E) (-2) 1 :=
    gaussianKernelBound_pos hn (-2) 1
  have hkpos := hK.positive t 0 hat ht0 le_rfl p y
  have hlog := Real.log_le_log hkpos hgaussian
  rw [Real.log_mul (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hτ _))
      (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos hτ _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hτ _).ne', Real.log_rpow hτ,
    Real.log_exp, Real.log_exp] at hlog
  have hf' : kernelPotential S.base.metric K t 0 p y ≤ F := hf
  unfold kernelPotential at hf'
  rw [Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne' hτ.ne'] at hf'
  have hNt := hNu (-t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  simp only [neg_neg] at hNt
  set Z : ℝ := F + (A + 7 * (Module.finrank ℝ E : ℝ)) +
    Real.log (gaussianKernelBound (Module.finrank ℝ E) (-2) 1) +
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi) with hZdef
  have hdistquot : (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 /
      (9 * (0 - t)) ≤ Z := by
    simp only [neg_div] at hlog
    rw [hZdef]
    linarith only [hf', hlog, hNt]
  have hdistSq : (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 ≤ 18 * max 1 Z := by
    have hh := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 9) hτ)).mp hdistquot
    have hscale : 9 * (0 - t) ≤ 18 := by linarith only [ht.1]
    have hm : 0 ≤ max 1 Z := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
    have hh' := hh.trans ((mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Z)
      (mul_pos (by norm_num : (0 : ℝ) < 9) hτ).le).trans
      (mul_le_mul_of_nonneg_left hscale hm))
    simpa only [mul_comm] using hh'
  refine ⟨z, ?_, Real.le_sqrt_of_sq_le hdistSq⟩
  rw [htime]
  exact hz


/-- **Transport proximity of row shell points** (`RowShellTransportStatementGen`). On late
rows, the row point `(chart i z, t i)` of a shell point `z` lies in the transport ball of
the pole of radius `√(2 H₄) + D + 2`, where `D` is the center-distance bound of the shell's
potential cutoff. -/
theorem rowShellTransportGen (n k : ℕ) : RowShellTransportStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows htime _ t hage L a b R _ z hz
  have hn : 0 < Module.finrank ℝ E := by omega
  let F := L.entropy + (b + k * R ^ 2) / (4 * L.age) + 1
  let D := potentialSublevelCenterBoundGen (Module.finrank ℝ E) A F
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  let r := Real.sqrt (2 * Hn (Module.finrank ℝ E)) + D + 2
  have hr2 : 2 ≤ r := by
    have := Real.sqrt_nonneg (2 * Hn (Module.finrank ℝ E))
    dsimp only [r]
    linarith only [this, hD]
  have hrsq : 4 ≤ r ^ 2 := by nlinarith only [hr2]
  refine ⟨r, by linarith only [hr2], ?_⟩
  have hF : L.potential z < F := by
    have h := L.potential_le_of_mem_shell hz
    dsimp only [F]
    linarith only [h]
  have hsub : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hδev : ∀ᶠ i in atTop, δ (L.subsequence i) < (r ^ 2)⁻¹ :=
    hsub.eventually (hrows.tolerance_tendsto.eventually (gt_mem_nhds (by positivity)))
  filter_upwards [(L.tendsto_rowPotential z).eventually (gt_mem_nhds hF), hδev]
    with i hi hδi
  let j := L.subsequence i
  let w := L.chart i z
  let S := (X j).data.S
  let Kn := (X j).kernel
  let hK := (X j).isKernel
  have hδ : δ j ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hrows.tolerance_pos j, hrows.tolerance_le j⟩
  have ht : t j ∈ Icc (-2 : ℝ) (-1) := by
    have h := hage j
    rw [htime j] at h
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hpot : kernelPotential (X j).data.S.base.metric (X j).kernel (t j) 0
      (X j).data.basepoint w ≤ F := by
    have h : kernelPotential (X j).data.S.base.metric (X j).kernel (t j) (X j).time
        (X j).data.basepoint w < F := hi
    rw [htime j] at h
    exact h.le
  obtain ⟨c, hc, hcd⟩ := (X j).exists_center_near_of_potential_le_gen hn A F (htime j) hδ
    (hrows.kernel_start j) (hrows.regular j) (hrows.entropy j) (hrows.static j) ht w hpot
  have hks : (X j).kernelStart ≤ (X j).time - r ^ 2 := by
    have hks0 := hrows.kernel_start j
    simp only [splittingStart, one_pow, mul_one] at hks0
    have hinv : r ^ 2 < (δ j)⁻¹ := (lt_inv_comm₀ hδ.1 (by positivity)).mp hδi
    linarith only [hks0, hinv]
  have htn : (X j).time - r ^ 2 ≤ t j := by
    rw [htime j]
    linarith only [hrsq, ht.1]
  have hJ := hrows.regular j
  have hflow : Ioo (X j).kernelStart (X j).time ⊆ (X j).domain.regular :=
    Ioo_subset_Icc_self.trans hJ
  have hg := (X j).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ s ∈ Ioo (X j).kernelStart (X j).time, ∀ (x : (X j).data.M)
      (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (S.base.metric s) x v v ≤
        deriv (fun q => (S.base.metric q).inner x v v) s := by
    intro s hs x v
    have hh := (metricDerivAt S (X j).data.isSolution ⟨s, hflow hs⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  let p := hrows.slabPole j
  let q := hrows.slabSlicePoint hage j w
  have hrp : t j ≤ p.2.1 := q.2.2.2
  have hrq : t j ≤ q.2.1 := le_rfl
  have has : (X j).kernelStart ≤ t j := hks.trans htn
  have hmono := distanceAt_mono S.base.metric Kn hK hg hSR p q hks htn hrp hrq
  have hcs := distanceAt_le_center_dist_add hK p q has hrp hrq hc
    (isHnCenter_self S.base.metric Kn w (t j))
  have hsq1 : Real.sqrt (Hn (Module.finrank ℝ E) * (p.2.1 - t j)) ≤
      Real.sqrt (2 * Hn (Module.finrank ℝ E)) := by
    apply Real.sqrt_le_sqrt
    have hp : p.2.1 = (X j).time := rfl
    rw [hp, htime j]
    nlinarith only [ht.1, Hn_pos (Module.finrank ℝ E)]
  have hsq2 : Real.sqrt (Hn (Module.finrank ℝ E) * (q.2.1 - t j)) = 0 := by
    have hq : q.2.1 = t j := rfl
    rw [hq, sub_self, mul_zero, Real.sqrt_zero]
  refine ⟨hks, by linarith only [hrsq], htn, ?_, ?_⟩
  · have hp : p.2.1 = (X j).time := rfl
    have hq : q.2.1 = t j := rfl
    change q.2.1 ≤ p.2.1 + r ^ 2
    rw [hp, hq, htime j]
    linarith only [ht.2, hrsq]
  · change distanceAt S.base.metric Kn hK p q hks (htn.trans hrp) (htn.trans hrq) < r
    have hdc : (riemannianEDistOf (S.base.metric (t j)) c w).toReal ≤ D := hcd
    linarith only [hmono, hcs, hsq1, hsq2, hdc]

end RicciFlow.Bamler.Structure
