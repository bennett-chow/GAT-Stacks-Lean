/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialSplitProof
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartupKernel
import RicciFlow.Bamler.Entropy.ParabolicNeighborhoodNashLower

/-! # The transport ball and the entropy floor at the band points of b1-i

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_nu_Pstar_bound` (l.4668) as used in
the Claim `eq_tdrrm_q_bound` (l.5810–5812); Bamler I, arXiv:2008.07093v3,
`Thm_HK_pointwise_Gaussian` (the Gaussian upper bound) and Corollary 5.11 (the Nash entropy
over `P*`).

Proved here, with no new hypothesis:

* `weakBckwdsDevRowRadialTransportBall`: `WeakBckwdsDevRowRadialTransportBallStatement`
  (`WeakBckwdsDevRowRadialSplitProof.lean`);
* `weakBckwdsDevRowRadialEntropyFloor`: `WeakBckwdsDevRowRadialEntropyFloorStatement`
  (`WeakBckwdsDevRowRadialRadiusFloorProof.lean`);
* `weakBckwdsDevRowRadialRadiusFloor_of_static_mass`: b1-i over the two remaining children,
  `WeakBckwdsDevRowRadialStaticStatement` and `WeakBckwdsDevRowRadialMassStatement`.

*Route.* At a band point `(x, t)`, `t = Tⱼ + s`, the potential bound `fⱼ(x, t) ≤ G + 1` and the
Gaussian upper bound for `K(pⱼ, Tⱼ; ·, t)` (`kernel_gaussian_bounds`, entropy `≥ -Y` at the
pole at scale `1`, transported to the scales `≤ 4` by `pointedNashEntropy_two_scale`, and the
scalar lower bound `R ≥ -1` from the pole staticity) put an `H_n`-centre `z` of `ν_{pⱼ,Tⱼ; t}`
within a uniform distance of `x` (`exists_isHnCenter_near_band_potential`). Hence
`d_{W₁}(ν_{pⱼ,Tⱼ; t}, δ_x) ≤ √(4 H_n) + dist`, and by the backward monotonicity of `W₁` for two
conjugate kernels the same bound holds at every earlier time (`wassersteinOne_le_of_band`).
This gives the transport ball; the original-anchor Nash bound on parabolic neighbourhoods
(`pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood`) then gives the entropy floor.

Neither `Thm214Nash`, `hBoot`, `Box210`, an all-`φ`/all-`Δ` hypothesis, `ℛ = ℛ*`, worldline
persistence, `SurvivalFloorExit`, an endpoint floor nor a static-limit times clause is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open RicciFlow.Bamler.Variance RicciFlow.Bamler.HeatKernelBootstrap
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Constants -/

/-- The entropy budget at the scales `≤ 4` of a pole with unit entropy `≥ -Y` and `R ≥ -1` at
the time `T - 4`. -/
def bandEntropyBudget (n : ℕ) (Y : ℝ) : ℝ :=
  Y + (n : ℝ) / 2 * Real.log (4 / 1 * (1 - (2 * (-1) / (n : ℝ)) * (4 - 1)))

/-- The uniform distance from a band point to a centre of the pole kernel. -/
def bandCenterDistance (n : ℕ) (Y F : ℝ) : ℝ :=
  Real.sqrt (36 * max 1 (F + bandEntropyBudget n Y +
    Real.log (gaussianKernelBound n (-4) 1) + (n : ℝ) / 2 * Real.log (4 * Real.pi)))

/-- The uniform transport bound at band points. -/
def bandTransportBound (n : ℕ) (Y F : ℝ) : ℝ :=
  Real.sqrt (Hn n * 4) + bandCenterDistance n Y F

theorem bandTransportBound_nonneg (n : ℕ) (Y F : ℝ) : 0 ≤ bandTransportBound n Y F :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-! ## One source -/

/-- **A centre of the pole kernel near a point of bounded potential**, at ages `≤ 4`. -/
theorem ClosedUnitRicciSource.exists_isHnCenter_near_band_potential
    (hn : 0 < Module.finrank ℝ E) (Y F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (ha : X.kernelStart ≤ X.time - 4)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) (hN : -Y ≤ X.entropy)
    {t : ℝ} (ht : t ∈ Ico (X.time - 4) X.time)
    (hR4 : ∀ y, (-1 : ℝ) ≤ X.data.S.scalar (X.time - 4) y)
    (hRt : ∀ y, (-1 : ℝ) ≤ metricScalarAt (X.data.S.base.metric t) y) (y : X.data.M)
    (hy : kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint y ≤ F) :
    ∃ z : X.data.M, IsHnCenter X.data.S.base.metric X.kernel X.data.basepoint X.time t z ∧
      (riemannianEDistOf (X.data.S.base.metric t) z y).toReal ≤
        bandCenterDistance (Module.finrank ℝ E) Y F := by
  let S := X.data.S
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let T := X.time
  let nn := Module.finrank ℝ E
  let C := gaussianKernelBound nn (-4) 1
  let Z := F + bandEntropyBudget nn Y + Real.log C + (nn : ℝ) / 2 * Real.log (4 * Real.pi)
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hK : IsEvolvingHeatKernel S.base.metric a T K := X.isKernel
  have hflow : Ioo a T ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc a T ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hat : a ≤ t := ha.trans ht.1
  have htT : t < T := ht.2
  have hτ : 0 < T - t := sub_pos.mpr htT
  have hτ4 : T - t ≤ 4 := by linarith only [ht.1]
  -- the entropy at the age `T - t`
  have hcomp := pointedNashEntropy_two_scale S X.data.isSolution hK hg le_rfl hflow hcarrier hn
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 4)
    (by linarith only [ha] : (4 : ℝ) ≤ T - a) p hR4
  have hunit : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p := hN
  have h4 : -bandEntropyBudget nn Y ≤ pointedNashEntropy S.base.metric K (T - 4) T p := by
    have hh := hcomp.2.1
    simp only [SolutionOn.family_metric] at hh
    unfold bandEntropyBudget
    linarith only [hh, hunit]
  have hNt : -bandEntropyBudget nn Y ≤ pointedNashEntropy S.base.metric K t T p :=
    pointedNashEntropy_ge_of_reference_le S X.data.isSolution hK hg le_rfl hflow hcarrier hn
      ha ht.1 htT p h4
  -- the Gaussian upper bound
  have hRmin : ∀ x, -4 / (T - t) ≤ metricScalarAt (S.base.metric t) x := by
    intro x
    apply le_trans _ (hRt x)
    rw [div_le_iff₀ hτ]
    linarith only [hτ4]
  have hgau := (kernel_gaussian_bounds S X.data.isSolution hK hg hflow hcarrier hat htT
    le_rfl hn (-4 / (T - t)) hRmin (by norm_num : (0 : ℝ) < 1) p).1
  have hSR : ∀ r ∈ Ioo a T, ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (S.base.metric r) x v v ≤
        deriv (fun q => (S.base.metric q).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR hat htT.le le_rfl p
  have hgaussian := hgau z hz y
  have hRparam : (-4 / (T - t)) * (T - t) = -4 := div_mul_cancel₀ _ hτ.ne'
  simp only [SolutionOn.family, hRparam, show (8 + 1 : ℝ) = 9 by norm_num] at hgaussian
  have hC : 0 < C := gaussianKernelBound_pos hn (-4) 1
  have hkpos := hK.positive t T hat htT le_rfl p y
  have hlog := Real.log_le_log hkpos hgaussian
  rw [Real.log_mul (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hτ _))
      (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos hτ _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hτ _).ne', Real.log_rpow hτ,
    Real.log_exp, Real.log_exp] at hlog
  have hf := hy
  unfold kernelPotential at hf
  rw [Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne' hτ.ne'] at hf
  have hdistquot : (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 /
      (9 * (T - t)) ≤ Z := by
    have hneg : -(riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 / (9 * (T - t)) =
        -((riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 / (9 * (T - t))) :=
      neg_div _ _
    rw [hneg] at hlog
    dsimp only [Z, C, nn] at hf hNt hlog ⊢
    linear_combination hf + hlog + hNt
  have hdistSq : (riemannianEDistOf (S.base.metric t) z y).toReal ^ 2 ≤ 36 * max 1 Z := by
    have hh := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 9) hτ)).mp hdistquot
    have hscale : 9 * (T - t) ≤ 36 := by linarith only [hτ4]
    have hm : 0 ≤ max 1 Z := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
    have hh' := hh.trans ((mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Z)
      (mul_pos (by norm_num : (0 : ℝ) < 9) hτ).le).trans
      (mul_le_mul_of_nonneg_left hscale hm))
    simpa only [mul_comm] using hh'
  refine ⟨z, hz, ?_⟩
  simpa only [bandCenterDistance, Z, C, nn] using Real.le_sqrt_of_sq_le hdistSq

/-- **The transport bound at a point of bounded potential**: at every earlier time the two
conjugate kernels of the pole and of the point are `W₁`-close. -/
theorem ClosedUnitRicciSource.wassersteinOne_le_of_band
    (hn : 0 < Module.finrank ℝ E) (Y F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (ha : X.kernelStart ≤ X.time - 4)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) (hN : -Y ≤ X.entropy)
    {t : ℝ} (ht : t ∈ Ico (X.time - 4) X.time)
    (hR4 : ∀ y, (-1 : ℝ) ≤ X.data.S.scalar (X.time - 4) y)
    (hRt : ∀ y, (-1 : ℝ) ≤ metricScalarAt (X.data.S.base.metric t) y) (y : X.data.M)
    (hy : kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint y ≤ F)
    {w : ℝ} (hw : X.kernelStart ≤ w) (hwt : w ≤ t) :
    (riemannianWassersteinOne (X.data.S.base.metric w)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hw
        (hwt.trans ht.2.le) le_rfl X.data.basepoint)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hw hwt
        ht.2.le y)).toReal ≤ bandTransportBound (Module.finrank ℝ E) Y F := by
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let T := X.time
  have hK : IsEvolvingHeatKernel g a T K := X.isKernel
  have hflow : Ioo a T ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo a T, ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun q => (g q).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hat : a ≤ t := hw.trans hwt
  have hmono := hK.wassersteinOne_two_poles_toReal_mono hg hw hwt ht.2.le le_rfl le_rfl
    ht.2.le (fun r hr => hSR r ⟨hw.trans_lt hr.1, hr.2.trans_le ht.2.le⟩) p y
  rw [conjugateKernelProbability_self g K hK hat ht.2.le y] at hmono
  obtain ⟨z, hz, hdist⟩ := X.exists_isHnCenter_near_band_potential hn Y F ha hJ hN ht hR4
    hRt y hy
  let μ := conjugateKernelProbability g K hK hat ht.2.le le_rfl p
  have htri := riemannianWassersteinOne_toReal_triangle (g t) μ
    (Measure.dirac z).toProbabilityMeasure (Measure.dirac y).toProbabilityMeasure
  rw [riemannianWassersteinOne_dirac_dirac] at htri
  have hcenter := hz.wassersteinOne_dirac_le hK hat le_rfl
  rw [riemannianWassersteinOne_comm] at hcenter
  have hroot : Real.sqrt (Hn (Module.finrank ℝ E) * (T - t)) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * 4) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith only [ht.1])
      (Hn_pos (Module.finrank ℝ E)).le)
  unfold bandTransportBound
  exact hmono.trans (htri.trans (add_le_add (hcenter.trans hroot) hdist))

/-! ## The rows -/

/-- **Late rows have the inputs of `wassersteinOne_le_of_band` at every band point.** -/
theorem weakBckwdsDevRow_band_inputs [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (t₂ B : ℝ) (ht₂ : t₂ < 0) :
    ∀ᶠ j in atTop, (X (L.subsequence (ξ j))).kernelStart ≤ (X (L.subsequence (ξ j))).time - B ∧
      ∀ s ∈ Icc (-4 : ℝ) t₂, ∀ z,
        (-1 : ℝ) ≤ metricScalarAt ((X (L.subsequence (ξ j))).data.S.base.metric
          ((X (L.subsequence (ξ j))).time + s)) z := by
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hδ : (0 : ℝ) < min (1 / 4) (-t₂) := lt_min (by norm_num) (by linarith)
  filter_upwards [(h.window_tendsto.comp hσ).eventually_ge_atTop B,
    (h.tolerance_tendsto.comp hσ).eventually (gt_mem_nhds hδ)] with j hDj hεj
  have hDj' : B ≤ D (L.subsequence (ξ j)) := hDj
  have hεj' : ε (L.subsequence (ξ j)) < min (1 / 4) (-t₂) := hεj
  refine ⟨by linarith [h.kernel_start (L.subsequence (ξ j))], fun s hs z => ?_⟩
  have hεpos := h.tolerance_pos (L.subsequence (ξ j))
  have hε4 : ε (L.subsequence (ξ j)) < 1 / 4 := hεj'.trans_le (min_le_left _ _)
  have hεt : ε (L.subsequence (ξ j)) < -t₂ := hεj'.trans_le (min_le_right _ _)
  have hinv : 4 ≤ (ε (L.subsequence (ξ j)))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hεpos]
    linarith
  have hst := (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp
    (h.static (L.subsequence (ξ j)))
  have hh := hst.scalar_lower ((X (L.subsequence (ξ j))).time + s) (by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith [hs.1, hs.2]) z
  simp only [inv_one, one_pow, mul_one] at hh
  linarith

variable (E) in
/-- **Child (Sp-T) is proved.** Band points lie in `P*(pⱼ, Tⱼ; A)` with
`A = bandTransportBound n Y (G + 1) + 2`, eventually. -/
theorem weakBckwdsDevRowRadialTransportBall :
    WeakBckwdsDevRowRadialTransportBallStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂
  have hn0 : 0 < Module.finrank ℝ E := NeZero.pos _
  set A := bandTransportBound (Module.finrank ℝ E) Y (G + 1) + 2 with hAdef
  have hA2 : 2 ≤ A := by
    have := bandTransportBound_nonneg (Module.finrank ℝ E) Y (G + 1)
    linarith
  refine ⟨A, by linarith, ?_⟩
  filter_upwards [weakBckwdsDevRow_band_inputs h L hξ t₂ (A ^ 2) ht₂] with j hj
  intro x s hb h₀ h₁
  obtain ⟨ha, hR⟩ := hj
  set Xj := X (L.subsequence (ξ j)) with hXj
  have hA4 : (4 : ℝ) ≤ A ^ 2 := by nlinarith
  have ha4 : Xj.kernelStart ≤ Xj.time - 4 := by linarith
  have hs := hb.1
  have ht : Xj.time + s ∈ Ico (Xj.time - 4) Xj.time :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hR4 : ∀ z, (-1 : ℝ) ≤ Xj.data.S.scalar (Xj.time - 4) z := by
    intro z
    have hh := hR (-4) ⟨le_rfl, hs.1.trans hs.2⟩ z
    rw [show Xj.time + -4 = Xj.time - 4 by ring] at hh
    exact hh
  have hw : Xj.kernelStart ≤ Xj.time - A ^ 2 := ha
  have hwt : Xj.time - A ^ 2 ≤ Xj.time + s := by linarith [hs.1]
  have hbound := Xj.wassersteinOne_le_of_band hn0 Y (G + 1) ha4 (h.regular _)
    (h.entropy _) ht hR4 (hR s hs) x hb.2.2 hw hwt
  refine ⟨hw, by nlinarith, hwt, by linarith [hs.2], ?_⟩
  unfold distanceAt conjugateKernelDistance
  exact hbound.trans_lt (by linarith)

variable (E) in
/-- **Child (E) is proved.** `Y' = parabolicNeighborhoodNashLowerBudget n Y 1 A 4 0 2` with the
transport radius `A` of the band points. -/
theorem weakBckwdsDevRowRadialEntropyFloor :
    WeakBckwdsDevRowRadialEntropyFloorStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂
  have hn0 : 0 < Module.finrank ℝ E := NeZero.pos _
  set B := bandTransportBound (Module.finrank ℝ E) Y (G + 1) with hBdef
  have hB := bandTransportBound_nonneg (Module.finrank ℝ E) Y (G + 1)
  set A : ℝ≥0 := Real.toNNReal (B + 1) with hAdef
  have hA : (A : ℝ) = B + 1 := Real.coe_toNNReal _ (by linarith)
  refine ⟨parabolicNeighborhoodNashLowerBudget (Module.finrank ℝ E) Y 1 A 4 0 2,
    fun r hr => ?_⟩
  filter_upwards [weakBckwdsDevRow_band_inputs h L hξ t₂ 16 ht₂] with j hj
  intro x s hb
  obtain ⟨ha, hR⟩ := hj
  set Xj := X (L.subsequence (ξ j)) with hXj
  have h4c : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
  have h0c : ((0 : ℝ≥0) : ℝ) = 0 := by norm_num
  have ha4 : Xj.kernelStart ≤ Xj.time - 4 := by linarith
  have hs := hb.1
  have ht : Xj.time + s ∈ Ico (Xj.time - 4) Xj.time :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hR4 : ∀ z, (-1 : ℝ) ≤ Xj.data.S.scalar (Xj.time - 4) z := by
    intro z
    have hh := hR (-4) ⟨le_rfl, hs.1.trans hs.2⟩ z
    rw [show Xj.time + -4 = Xj.time - 4 by ring] at hh
    exact hh
  have hK := Xj.isKernel
  have hJ := h.regular (L.subsequence (ξ j))
  have hflow : Ioo Xj.kernelStart Xj.time ⊆ Xj.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc Xj.kernelStart Xj.time ⊆ Xj.domain.carrier :=
    hJ.trans Xj.domain.regular_subset
  have hg := Xj.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hw : Xj.kernelStart ≤ Xj.time - ((4 : ℝ≥0) : ℝ) := by rw [h4c]; exact ha4
  have hwt : Xj.time - ((4 : ℝ≥0) : ℝ) ≤ Xj.time + s := by rw [h4c]; linarith [hs.1]
  have hbound := Xj.wassersteinOne_le_of_band hn0 Y (G + 1) ha4 hJ (h.entropy _) ht hR4
    (hR s hs) x hb.2.2 hw hwt
  have hz : ((x, Xj.time + s) : Xj.data.M × ℝ) ∈
      kernelParabolicNeighborhood hK (Xj.data.basepoint, Xj.time) A 4 0 :=
    ⟨hw, le_rfl, hwt, ht.2.le, by rw [h0c]; linarith [hs.2],
      hbound.trans_lt (by rw [hA]; linarith)⟩
  have hres := pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood Xj.data.S
    Xj.data.isSolution hK hg hflow hcarrier (Xj.data.basepoint, Xj.time)
    (x, Xj.time + s) A 4 0 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    (by linarith) (by rw [h4c]; linarith) hz
    ⟨hr.1, by linarith [hr.2]⟩ (h.entropy _)
  exact hres

/-- **b1-i over the two remaining children**: staticity at band points and the radial mass at
band points. The entropy floor and the transport ball are proved above. -/
theorem weakBckwdsDevRowRadialRadiusFloor_of_static_mass
    (hst : WeakBckwdsDevRowRadialStaticStatement.{u} E)
    (hmass : WeakBckwdsDevRowRadialMassStatement.{u} E) :
    WeakBckwdsDevRowRadialRadiusFloorStatement.{u} E :=
  weakBckwdsDevRowRadialRadiusFloor_of_children (weakBckwdsDevRowRadialEntropyFloor E) hst
    (weakBckwdsDevRowRadialSplit_of_children (weakBckwdsDevRowRadialTransportBall E) hmass)

end RicciFlow.Bamler.Structure
