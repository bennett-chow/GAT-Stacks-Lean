/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowSliceTail
import RicciFlow.Bamler.Structure.ConeLimitProperShells
import RicciFlow.Bamler.Structure.ContinuousGeneralStrongStratificationCover
import RicciFlow.Bamler.Entropy.ParabolicNeighborhoodNashLower
import RicciFlow.Bamler.Entropy.NashUniform
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.Volume.TransportSliceVolume
import RicciFlow.Bamler.Transport.ExteriorCenterDistance
import RicciFlow.Bamler.Transport.CenterSeparation
import RicciFlow.Bamler.Transport.KernelNeighborhoodBridge
import RicciFlow.Bamler.Variance.CenterSeparation
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # The curvature-radius row tail under the working assumption

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. This file proves the frozen child
`RowSliceRadiusTailWAStatement` of `ConeLimitRowSliceTail.lean`.

The argument is the finite-flow form of `Prop_cover_sublevel_tdrrm` (line 4931) and
`Lem_eta_r_on_RR`(a) (line 4955), with `Lem_nu_Pstar_bound` (line 4668):

* `Aspt_working_ass` (line 4581) at `Δ ≥ 3` implies it at `Δ = 3`
  (`workingAssumptionStatement_three`); at `Δ = 3`, `n = 4`, a point of the
  `P*`-neighbourhood `P*(x₀, t₀; A', -2)` with `r_Rm < ε σ` lies in the strong
  stratum `S^{ε, 3}_{σ, ε}` (`mem_stratum_of_curvatureRadius_lt`);
* the proved finite-flow quantitative stratification
  (`exists_finset_general_strong_stratum_cover_with_continuous_bound`,
  `Prop_Quantitative_Strat_preliminary`, line 3405) covers that stratum by
  `C σ^{-3-ε}` balls `P*(z; σ/8)`;
* each ball meets the slice in conjugate mass `≤ C σ⁴` (`Thm_HK_Linfty_bound` and
  the transport slice volume bound, Bamler I Theorem 7.1 and Theorem 9.8);
* outside `P*(x₀, t₀; A', -2)` the slice mass is `≤ 2Hₙ/(A' - √(2Hₙ))²` (variance).

So the mass of `{r_Rm < εσ}` is at most `ε/2 + C σ^{1-ε}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Variance RicciFlow.Bamler.Volume
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Reduction to `Δ = 3` -/

/-- The working assumption at codimension `Δ ≥ 3` implies it at `Δ = 3`: the splitting
hypotheses at `Δ = 3` ask for more coordinates. -/
theorem workingAssumptionStatement_three {Δ : ℕ} (hW : WorkingAssumptionStatement.{u} E Δ)
    (hΔ : 3 ≤ Δ) : WorkingAssumptionStatement.{u} E 3 := by
  intro Y
  obtain ⟨ε₀, hε₀, h⟩ := hW Y
  refine ⟨ε₀, hε₀, fun ε hε X r hr ha hw hN hc => h ε hε X r hr ha hw hN ?_⟩
  rcases hc with h1 | ⟨hs, h2⟩
  · exact Or.inl (h1.mono_dimension (by omega))
  · exact Or.inr ⟨hs, h2.mono_dimension (by omega)⟩

/-! ## Small curvature radius forces the stratum -/

/-- The working-assumption conclusion at one entropy budget `Y'` and one tolerance `ε`,
in dimension four at `Δ = 3`. -/
def WorkingAssumptionAt (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Y' ε : ℝ) : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (r : ℝ), 0 < r →
    X.kernelStart ≤ splittingStart X.time ε r →
    Icc (splittingStart X.time ε r) X.time ⊆ X.domain.carrier →
    -Y' ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint →
    (IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint 4 ∨
      (IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time ε r X.data.basepoint ∧
        IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint 2)) →
    ENNReal.ofReal (ε * r) ≤ X.radius

/-- In dimension four the working assumption at `Δ = 3` gives `WorkingAssumptionAt`
for every budget and every tolerance below a threshold. -/
theorem workingAssumptionAt_of_three (hdim : Module.finrank ℝ E = 4)
    (hW : WorkingAssumptionStatement.{u} E 3) (Y' : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, WorkingAssumptionAt.{u} E Y' ε := by
  obtain ⟨ε₀, hε₀, h⟩ := hW Y'
  refine ⟨ε₀, hε₀, fun ε hε X r hr ha hw hN hc => h ε hε X r hr ha hw hN ?_⟩
  have h4 : (Module.finrank ℝ E : ℤ) + 3 - ((3 : ℕ) : ℤ) = 4 := by rw [hdim]; norm_num
  have h2 : (Module.finrank ℝ E : ℤ) + 1 - ((3 : ℕ) : ℤ) = 2 := by rw [hdim]; norm_num
  rw [h4, h2]
  exact hc

/-- **Small curvature radius forces the stratum.** On a closed unit source with a regular
slab of length four and Nash entropy `≥ -Y`, under `WorkingAssumptionAt` at the local
budget of `P*(x₀, t₀; A', -2)`, a point of this neighbourhood with `r_Rm < ε σ` lies in
the strong stratum `S^{ε, 3}_{σ, ε}`. -/
theorem ClosedUnitRicciSource.mem_stratum_of_curvatureRadius_lt
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    (hstart : X.kernelStart ≤ X.time - 4) (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {Y : ℝ} (hN : -Y ≤ X.entropy) (A' : ℝ≥0) {ε σ : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hσ : σ ∈ Ioo 0 ε)
    (hW : WorkingAssumptionAt.{u} E (parabolicNeighborhoodNashLowerBudget 4 Y 1 A' 2 0 1) ε)
    (z : X.data.M × ℝ)
    (hz : z ∈ kernelParabolicNeighborhood X.isKernel (X.data.basepoint, X.time) A' 2 0)
    (hR : curvatureRadius X.data.S z.1 z.2 < ENNReal.ofReal (ε * σ)) :
    z ∈ scaleNormalizedStrongQuantitativeStratum X.data.S X.kernel ε 3 σ
      (ENNReal.ofReal ε) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨_, _, hy, hyb, _, _⟩ := id hz
  have hy' : X.time - 2 ≤ z.2 := by simpa using hy
  have hzJ : z.2 ∈ Icc X.kernelStart X.time := ⟨by linarith, hyb⟩
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hJ.trans X.domain.regular_subset
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  refine ⟨hcarrier hzJ, fun r hr₁ hr₂ => ?_⟩
  have hr : r < ε := (ENNReal.ofReal_lt_ofReal_iff hε.1).mp hr₂
  have hr0 : 0 < r := hσ.1.trans hr₁
  have key : IsAlmostSelfsimilar X.data.S X.kernel z.2 ε r z.1 →
      (IsStronglySplit X.data.S.base.metric X.kernel z.2 ε r z.1 4 ∨
        (IsScaleNormalizedAlmostStatic X.data.S X.kernel z.2 ε r z.1 ∧
          IsStronglySplit X.data.S.base.metric X.kernel z.2 ε r z.1 2)) → False := by
    intro hs hc
    let X' := X.repoint z.1 z.2 (by linarith) hyb hJ
    have hsmall : ε⁻¹ * r ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ hε.1]
      nlinarith [hε.2]
    have hstart' : X'.kernelStart ≤ splittingStart X'.time ε r := by
      change X.kernelStart ≤ z.2 - ε⁻¹ * r ^ 2
      linarith
    have hNz := pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood X.data.S
      X.data.isSolution X.isKernel hg hflow hcarrier (X.data.basepoint, X.time) z A' 2 0
      one_pos one_pos (by linarith) (by simp; linarith) hz ⟨hr0, by linarith [hε.2]⟩ hN
    rw [hdim] at hNz
    have h := hW X' r hr0 hstart' hs.time_domain hNz hc
    have hlt : ENNReal.ofReal (ε * σ) < ENNReal.ofReal (ε * r) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε.1 hr0)).mpr
        (mul_lt_mul_of_pos_left hr₁ hε.1)
    exact absurd (hR.trans (hlt.trans_le h)) (lt_irrefl _)
  have e1 : ((3 : ℕ) : ℤ) + 1 = 4 := by norm_num
  have e2 : ((3 : ℕ) : ℤ) - 1 = 2 := by norm_num
  rw [e1, e2]
  exact ⟨fun h => key h.1 (Or.inl h.2), fun h => key h.1 (Or.inr h.2)⟩

/-! ## The mass outside the neighbourhood -/

/-- **Variance tail.** On a closed unit source with a regular slab of length four, at a
slice of age in `[1, 2]`, the conjugate mass of the points outside `P*(x₀, t₀; A', -2)`
is at most `2 Hₙ / (A' - √(2 Hₙ))²`. -/
theorem ClosedUnitRicciSource.slice_outside_neighborhood_le
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    (hstart : X.kernelStart ≤ X.time - 4) (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (A' : ℝ≥0) (hA' : Real.sqrt (2 * Hn 4) < A') {s : ℝ} (hage : X.time - s ∈ Icc (1 : ℝ) 2) :
    conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s
      {x | (x, s) ∉ kernelParabolicNeighborhood X.isKernel (X.data.basepoint, X.time) A' 2 0}
      ≤ ENNReal.ofReal (2 * Hn 4 / ((A' : ℝ) - Real.sqrt (2 * Hn 4)) ^ 2) := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  let T := X.time
  have hn : 0 < Module.finrank ℝ E := by omega
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have has : a ≤ s := by linarith [hage.2]
  have hst : s < T := by linarith [hage.1]
  have hflow : Ioo a T ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo a T, ∀ (x : X.data.M) (w : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (S.base.metric r) x w w ≤
        deriv (fun s => (S.base.metric s).inner x w w) r := by
    intro r hr x w
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ x w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  obtain ⟨w, hw⟩ := X.isKernel.exists_isHnCenter hg hSR has hst.le le_rfl X.data.basepoint
  set R := (A' : ℝ) - Real.sqrt (2 * Hn 4) with hRdef
  have hR : 0 < R := sub_pos.mpr hA'
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have href : a ≤ T - ((2 : ℝ≥0) : ℝ) := by rw [h2]; linarith
  have hT2s : T - ((2 : ℝ≥0) : ℝ) ≤ s := by rw [h2]; linarith [hage.2]
  have hsub : {x | (x, s) ∉ kernelParabolicNeighborhood X.isKernel (X.data.basepoint, X.time)
      A' 2 0} ⊆ (riemannianBallOf (S.base.metric s) w R)ᶜ := by
    intro x hx hxball
    apply hx
    let p : SlabPoint X.data.M a T := (X.data.basepoint, ⟨T, by linarith, le_rfl⟩)
    let q : SlabPoint X.data.M a T := (x, ⟨s, has, hst.le⟩)
    have hcenter := distanceAt_le_center_dist_add X.isKernel p q has hst.le le_rfl hw
      (isHnCenter_self S.base.metric K x s)
    have hcontract := distanceAt_mono S.base.metric K X.isKernel hg hSR p q href hT2s
      hst.le le_rfl
    have hd : (riemannianEDistOf (S.base.metric s) w x).toReal < R :=
      ENNReal.toReal_lt_of_lt_ofReal hxball
    have hroot : Real.sqrt (Hn (Module.finrank ℝ E) * (p.2.1 - s)) ≤
        Real.sqrt (2 * Hn 4) := by
      change Real.sqrt (Hn (Module.finrank ℝ E) * (T - s)) ≤ _
      rw [hdim]
      apply Real.sqrt_le_sqrt
      nlinarith [Hn_pos 4, hage.2]
    have hzero : Real.sqrt (Hn (Module.finrank ℝ E) * (q.2.1 - s)) = 0 := by
      change Real.sqrt (Hn (Module.finrank ℝ E) * (s - s)) = 0
      simp
    have hA : (A' : ℝ) = R + Real.sqrt (2 * Hn 4) := by rw [hRdef]; ring
    have hlt : distanceAt S.base.metric K X.isKernel p q href (hT2s.trans hst.le) hT2s
        < A' := by
      rw [hA]
      linarith
    refine ⟨href, le_rfl, hT2s, hst.le, by simpa using hst.le, ?_⟩
    exact hlt
  have hmass := hw.compl_ball_mass_le X.isKernel has le_rfl hR
  rw [hdim] at hmass
  have : IsProbabilityMeasure (conjugateKernelMeasure S.base.metric K T X.data.basepoint s) :=
    X.isKernel.isProbabilityMeasure_conjugate has hst.le le_rfl X.data.basepoint
  calc _ ≤ conjugateKernelMeasure S.base.metric K T X.data.basepoint s
        (riemannianBallOf (S.base.metric s) w R)ᶜ := measure_mono hsub
    _ = ENNReal.ofReal ((conjugateKernelMeasure S.base.metric K T X.data.basepoint s).real
        (riemannianBallOf (S.base.metric s) w R)ᶜ) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine hmass.trans ?_
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [Hn_pos 4, hage.2]

/-! ## The mass of one small ball -/

/-- The constant of the ball-mass bound at entropy budget `Y`. -/
def rowSliceBallMassConstant (Y : ℝ) : ℝ :=
  kernelBound 4 2 * Real.exp (Y + 2 * Real.log 3) * transportSliceVolumeConstant 4 1 1 1 1

theorem rowSliceBallMassConstant_pos (Y : ℝ) : 0 < rowSliceBallMassConstant Y := by
  unfold rowSliceBallMassConstant
  have h1 := kernelBound_pos (n := 4) (κ := 2) (by norm_num) (by norm_num)
  have h2 := one_lt_transportSliceVolumeConstant 4 1 1 1 (α := 1) one_pos
  positivity

/-- **Mass of one ball** (`Lem_nu_Pstar_bound`, finite form). On a closed unit source with a
regular slab of length four and Nash entropy `≥ -Y`, at a slice of age in `[1, 2]`, a ball
`P*(z; r)` with `r ≤ 1` and centre time in `[t₀ - 2, t₀]` meets the slice in conjugate mass
`≤ C(Y) r⁴`. The kernel bound is Bamler I Theorem 7.1 with `R ≥ -1` and the Nash entropy at
scale `t₀ - s` bounded below; the volume bound is Bamler I Theorem 9.8. -/
theorem ClosedUnitRicciSource.slice_ball_mass_le
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    (hstart : X.kernelStart ≤ X.time - 4) (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {Y : ℝ} (hN : -Y ≤ X.entropy) {s : ℝ} (hage : X.time - s ∈ Icc (1 : ℝ) 2)
    (z : X.data.M × ℝ) (hz : X.time - 2 ≤ z.2) (hzT : z.2 ≤ X.time) (r : ℝ≥0) (hr : 0 < r)
    (hr1 : r ≤ 1) :
    conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s
      {x | (x, s) ∈ kernelParabolicBall X.isKernel z r} ≤
      ENNReal.ofReal (rowSliceBallMassConstant Y * (r : ℝ) ^ 4) := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  let T := X.time
  have hn : 0 < Module.finrank ℝ E := by omega
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have has : a ≤ s := by linarith [hage.2]
  have hst : s < T := by linarith [hage.1]
  have hJT : Icc a T ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hflow : Ioo a T ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hS := X.data.isSolution
  -- the scalar lower bound at time `s`
  have hscal : ∀ y, -1 ≤ S.scalar s y := by
    intro y
    have h := scalar_lower_bound_from_finite_past S hS (α := a) (t := s) (by linarith [hage.2])
      (fun q hq => hJT ⟨hq.1.le, hq.2.trans hst.le⟩)
      (fun q hq => hflow ⟨hq.1, hq.2.trans_le hst.le⟩) y
    rw [hdim] at h
    have hsa : 2 ≤ s - a := by linarith [hage.2]
    have : -(4 : ℝ) / (2 * (s - a)) ≥ -1 := by
      rw [ge_iff_le, le_div_iff₀ (by linarith)]
      linarith
    linarith
  -- the Nash entropy at scale `T - s`
  have hNs : -Y - 2 * Real.log 3 ≤ pointedNashEntropy S.base.metric K s T X.data.basepoint := by
    have h := pointedNashEntropy_two_scale S hS X.isKernel hg (T := T) le_rfl hflow hJT hn
      (τ₁ := 1) (τ₂ := T - s) (R₀ := -1) one_pos hage.1 (by linarith [hage.2])
      X.data.basepoint (by rw [sub_sub_cancel]; exact hscal)
    rw [sub_sub_cancel, hdim] at h
    obtain ⟨hpos, hlow, -⟩ := h
    have hlog : Real.log ((T - s) / 1 * (1 - 2 * -1 / ((4 : ℕ) : ℝ) * (T - s - 1))) ≤
        Real.log 3 := by
      apply Real.log_le_log hpos
      push_cast
      nlinarith [hage.1, hage.2]
    refine le_trans ?_ hlow
    have hE : -Y ≤ pointedNashEntropy S.family.metric K (T - 1) T X.data.basepoint := hN
    push_cast at hlog ⊢
    linarith
  -- the kernel bound
  have hK : ∀ y, K X.data.basepoint T y s ≤
      kernelBound 4 2 * Real.exp (Y + 2 * Real.log 3) := by
    intro y
    have h := kernel_le_entropy_normalized S hS X.isKernel hg hflow hJT has hst le_rfl hn
      (-2 / (T - s)) (fun y => ?_) X.data.basepoint y
    · have hTs : T - s ≠ 0 := ne_of_gt (by linarith [hage.1])
      rw [hdim, show -(-2 / (T - s)) * (T - s) = 2 by rw [neg_div, neg_neg, div_mul_cancel₀ 2 hTs],
        max_eq_right (by norm_num)] at h
      have hb := kernelBound_pos (n := 4) (κ := 2) (by norm_num) (by norm_num)
      have hpow : 1 ≤ (T - s) ^ (((4 : ℕ) : ℝ) / 2) :=
        Real.one_le_rpow hage.1 (by norm_num)
      refine h.trans ?_
      apply mul_le_mul _ _ (Real.exp_pos _).le hb.le
      · exact div_le_self hb.le hpow
      · apply Real.exp_le_exp.mpr
        have hNs' : -Y - 2 * Real.log 3 ≤
            pointedNashEntropy S.family.metric X.kernel s T X.data.basepoint := hNs
        linarith
    · have h1 := hscal y
      have : -2 / (T - s) ≤ -1 := by
        rw [div_le_iff₀ (by linarith [hage.1])]
        linarith [hage.2]
      exact this.trans h1
  -- the volume bound
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1' : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  have hr2 : (r : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hza : a ≤ z.2 - (1 + 1) * (r : ℝ) ^ 2 := by linarith
  let p : SlabPoint X.data.M a T := (z.1, ⟨z.2, by linarith, hzT⟩)
  let t : Icc a T := ⟨s, has, hst.le⟩
  have hvol := volume_transportNeighborhood_slice_le_entropy_of_pos_past S hS X.isKernel hg
    hflow hJT p (Tplus := 1) hr0 (by norm_num : (0 : ℝ) ≤ 1) one_pos one_pos hza hn t
  have hNz : pointedNashEntropy S.base.metric K (z.2 - 1 * (r : ℝ) ^ 2) z.2 z.1 ≤ 0 :=
    pointedNashEntropy_nonpos S hS X.isKernel hg (T := z.2) hzT
      (fun q hq => hflow ⟨hq.1, hq.2.trans_le hzT⟩)
      (fun q hq => hJT ⟨hq.1, hq.2.trans hzT⟩)
      ⟨by positivity, by linarith⟩ z.1
  have hCv := one_lt_transportSliceVolumeConstant 4 1 1 1 (α := 1) one_pos
  rw [hdim] at hvol
  have hvol' : (sliceVolume S.base.metric s).real {y | (y, t) ∈ transportNeighborhood
      S.base.metric K X.isKernel p (1 * r) (1 * (r : ℝ) ^ 2) (1 * (r : ℝ) ^ 2)} ≤
      transportSliceVolumeConstant 4 1 1 1 1 * (r : ℝ) ^ 4 := by
    refine hvol.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr hNz)
  have hsub : {x | (x, s) ∈ kernelParabolicBall X.isKernel z r} ⊆ {y | (y, t) ∈
      transportNeighborhood S.base.metric K X.isKernel p (1 * r) (1 * (r : ℝ) ^ 2)
        (1 * (r : ℝ) ^ 2)} := by
    intro x hx
    have h := (Set.ext_iff.mp (preimage_kernelParabolicNeighborhood_slab X.isKernel p r
      (r ^ 2) (r ^ 2)) (x, t)).mp hx
    simp only [NNReal.coe_pow] at h
    simp only [one_mul, mem_ofPred_eq]
    exact h
  have : IsFiniteMeasure (sliceVolume S.base.metric s) := by
    unfold sliceVolume
    exact Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hCk : 0 ≤ kernelBound 4 2 * Real.exp (Y + 2 * Real.log 3) := by
    have hb := kernelBound_pos (n := 4) (κ := 2) (by norm_num) (by norm_num)
    positivity
  rw [conjugateKernelMeasure_of_lt _ _ hst, withDensity_apply' _ _]
  calc ∫⁻ y in {x | (x, s) ∈ kernelParabolicBall X.isKernel z r},
          ENNReal.ofReal (K X.data.basepoint T y s) ∂sliceVolume S.base.metric s
      ≤ ∫⁻ _ in {x | (x, s) ∈ kernelParabolicBall X.isKernel z r},
          ENNReal.ofReal (kernelBound 4 2 * Real.exp (Y + 2 * Real.log 3))
            ∂sliceVolume S.base.metric s :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hK y)
    _ = ENNReal.ofReal (kernelBound 4 2 * Real.exp (Y + 2 * Real.log 3)) *
          sliceVolume S.base.metric s {x | (x, s) ∈ kernelParabolicBall X.isKernel z r} :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (kernelBound 4 2 * Real.exp (Y + 2 * Real.log 3)) *
          ENNReal.ofReal ((sliceVolume S.base.metric s).real {y | (y, t) ∈
            transportNeighborhood S.base.metric K X.isKernel p (1 * r) (1 * (r : ℝ) ^ 2)
              (1 * (r : ℝ) ^ 2)}) := by
        rw [ofReal_measureReal (measure_ne_top _ _)]
        gcongr
    _ ≤ ENNReal.ofReal (kernelBound 4 2 * Real.exp (Y + 2 * Real.log 3)) *
          ENNReal.ofReal (transportSliceVolumeConstant 4 1 1 1 1 * (r : ℝ) ^ 4) :=
        by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hCk]
        congr 1
        unfold rowSliceBallMassConstant
        ring

/-! ## Assembly -/

/-- **The curvature-radius row tail under the working assumption** (Bamler III,
`Prop_cover_sublevel_tdrrm` and `Lem_eta_r_on_RR`(a), finite-flow form). -/
theorem rowSliceRadiusTailWA {Δ : ℕ} : RowSliceRadiusTailWAStatement.{u} E Δ := by
  intro hdim hWA hΔ A ε hε
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hW3 := workingAssumptionStatement_three hWA hΔ
  have hH := Hn_pos 4
  -- the neighbourhood radius
  set R : ℝ := Real.sqrt (4 * Hn 4 / ε) + 1 with hRdef
  have hR : 0 < R := by positivity
  let A' : ℝ≥0 := ⟨Real.sqrt (2 * Hn 4) + R, by positivity⟩
  have hA'R : (A' : ℝ) - Real.sqrt (2 * Hn 4) = R := by
    change Real.sqrt (2 * Hn 4) + R - Real.sqrt (2 * Hn 4) = R
    ring
  have hA' : Real.sqrt (2 * Hn 4) < A' := by linarith
  have htail : 2 * Hn 4 / ((A' : ℝ) - Real.sqrt (2 * Hn 4)) ^ 2 ≤ ε / 2 := by
    rw [hA'R, div_le_iff₀ (by positivity)]
    have hs : 4 * Hn 4 / ε ≤ R ^ 2 := by
      have h1 : Real.sqrt (4 * Hn 4 / ε) ^ 2 = 4 * Hn 4 / ε := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (4 * Hn 4 / ε) ^ 2 ≤ R ^ 2 := by
        rw [hRdef]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
      linarith
    rw [div_le_iff₀ hε] at hs
    nlinarith
  -- the tolerance
  obtain ⟨ε₀, hε₀, hWε⟩ := workingAssumptionAt_of_three hdim hW3
    (parabolicNeighborhoodNashLowerBudget 4 A 1 A' 2 0 1)
  set η : ℝ := min ε₀ (1 / 2) with hηdef
  have hη : η ∈ Ioc (0 : ℝ) (1 / 2) := ⟨lt_min hε₀ (by norm_num), min_le_right _ _⟩
  have hWη := hWε η ⟨hη.1, min_le_left _ _⟩
  -- the constants and the scale
  set Cc := continuousGeneralStrongStratificationCoverConstant (Module.finrank ℝ E)
    ((A, ⟨1, Set.mem_Ioi.mpr one_pos⟩), (A', 2, 0), ⟨η, Set.mem_Ioi.mpr hη.1⟩) with hCcdef
  have hCc : 1 < Cc := one_lt_continuousGeneralStrongStratificationCoverConstant _ _ _ _ _ _ _
  set Cm := rowSliceBallMassConstant A with hCmdef
  have hCm : 0 < Cm := rowSliceBallMassConstant_pos A
  set B := Cc * Cm + 1 with hBdef
  have hB : 0 < B := by positivity
  set σ : ℝ := min (η / 2) ((ε / (2 * B)) ^ 2) with hσdef
  have hσ0 : 0 < σ := lt_min (by linarith [hη.1]) (by positivity)
  have hση : σ < η := (min_le_left _ _).trans_lt (by linarith [hη.1])
  have hσ1 : σ ≤ 1 := by linarith [min_le_left (η / 2) ((ε / (2 * B)) ^ 2), hη.2]
  refine ⟨η * σ, mul_pos hη.1 hσ0, fun X s hstart hJ hN hage => ?_⟩
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hJ.trans X.domain.regular_subset
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  let σ' : ℝ≥0 := ⟨σ, hσ0.le⟩
  let N := kernelParabolicNeighborhood X.isKernel (X.data.basepoint, X.time) A' 2 0
  let Q : Set (X.data.M × ℝ) :=
    {z | z ∈ N ∧ curvatureRadius X.data.S z.1 z.2 < ENNReal.ofReal (η * σ)}
  have hQ : Q ⊆ scaleNormalizedStrongQuantitativeStratum X.data.S X.kernel η 3 σ'
      (ENNReal.ofReal η) ∩ N := fun z hz =>
    ⟨X.mem_stratum_of_curvatureRadius_lt hdim hstart hJ hN A' hη ⟨hσ0, hση⟩ hWη z hz.1 hz.2,
      hz.1⟩
  obtain ⟨u, huQ, hcard, hcover⟩ :=
    exists_finset_general_strong_stratum_cover_with_continuous_bound (Y := A) (τ₀ := 1)
      3 (X.data.basepoint, X.time) A' 2 0 σ' ⟨hη.1, by linarith [hη.2]⟩ ⟨hσ0, hση⟩ one_pos
      X.data.isSolution X.isKernel hg hflow hcarrier Q hQ hN (by linarith)
      (by norm_num; nlinarith [hη.1, hη.2])
  rw [← hCcdef] at hcard
  let ν := conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s
  have hsplit : {x | curvatureRadius X.data.S x s < ENNReal.ofReal (η * σ)} ⊆
      {x | (x, s) ∉ N} ∪ ⋃ z ∈ u, {x | (x, s) ∈ kernelParabolicBall X.isKernel z (σ' / 8)} := by
    intro x hx
    by_cases hxN : (x, s) ∈ N
    · right
      have h := hcover ⟨hxN, hx⟩
      simp only [mem_iUnion] at h ⊢
      exact h
    · exact Or.inl hxN
  have h8 : ((σ' / 8 : ℝ≥0) : ℝ) = σ / 8 := by
    rw [NNReal.coe_div, NNReal.coe_ofNat]
    rfl
  have hball : ∀ z ∈ u, ν {x | (x, s) ∈ kernelParabolicBall X.isKernel z (σ' / 8)} ≤
      ENNReal.ofReal (Cm * (σ / 8) ^ 4) := by
    intro z hz
    obtain ⟨_, _, hy, hyb, _, _⟩ := (huQ hz).1
    have hy' : X.time - 2 ≤ z.2 := by simpa using hy
    have h := X.slice_ball_mass_le hdim hstart hJ hN hage z hy' hyb (σ' / 8)
      (div_pos (NNReal.coe_pos.mp hσ0) (by norm_num))
      (by rw [← NNReal.coe_le_coe, h8, NNReal.coe_one]; linarith)
    rwa [h8] at h
  have hreal : (u.card : ℝ) * (Cm * (σ / 8) ^ 4) ≤ ε / 2 := by
    have hcard' : (u.card : ℝ) ≤ Cc * σ ^ (-((3 : ℕ) : ℝ) - η) := hcard
    have hpow : σ ^ (-((3 : ℕ) : ℝ) - η) * σ ^ 4 = σ ^ (1 - η) := by
      rw [← Real.rpow_natCast σ 4, ← Real.rpow_add hσ0]
      congr 1
      push_cast
      ring
    have h1 : σ ^ (1 - η) ≤ σ ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1 (by linarith [hη.2])
    have h2 : σ ^ ((1 : ℝ) / 2) ≤ ε / (2 * B) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt σ ≤ Real.sqrt ((ε / (2 * B)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ε / (2 * B) := Real.sqrt_sq (by positivity)
    have h3 : (σ / 8) ^ 4 ≤ σ ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    calc (u.card : ℝ) * (Cm * (σ / 8) ^ 4)
        ≤ (Cc * σ ^ (-((3 : ℕ) : ℝ) - η)) * (Cm * σ ^ 4) :=
          mul_le_mul hcard' (mul_le_mul_of_nonneg_left h3 hCm.le) (by positivity)
            (by positivity)
      _ = Cc * Cm * (σ ^ (-((3 : ℕ) : ℝ) - η) * σ ^ 4) := by ring
      _ = Cc * Cm * σ ^ (1 - η) := by rw [hpow]
      _ ≤ Cc * Cm * (ε / (2 * B)) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
  have hT := X.slice_outside_neighborhood_le hdim hstart hJ A' hA' hage
  calc ν {x | curvatureRadius X.data.S x s < ENNReal.ofReal (η * σ)}
      ≤ ν {x | (x, s) ∉ N} + ν (⋃ z ∈ u, {x | (x, s) ∈ kernelParabolicBall X.isKernel z
          (σ' / 8)}) := (measure_mono hsplit).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ∑ z ∈ u, ν {x | (x, s) ∈ kernelParabolicBall X.isKernel z
          (σ' / 8)} :=
        add_le_add (hT.trans (ENNReal.ofReal_le_ofReal htail)) (measure_biUnion_finset_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ∑ _z ∈ u, ENNReal.ofReal (Cm * (σ / 8) ^ 4) :=
        add_le_add le_rfl (Finset.sum_le_sum hball)
    _ = ENNReal.ofReal (ε / 2 + (u.card : ℝ) * (Cm * (σ / 8) ^ 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_add (by linarith) (by positivity),
          ENNReal.ofReal_mul (p := (u.card : ℝ)) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end RicciFlow.Bamler.Structure
