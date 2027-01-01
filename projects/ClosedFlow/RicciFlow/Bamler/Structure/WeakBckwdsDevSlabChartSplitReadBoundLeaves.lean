/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabChartSplitReadBoundChildren

/-! # (pt-L²) of (Q2a-bd), proved (J699)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199. Bamler II Theorem 9.31 strong splitting maps (zero mean, Gram error), the gradient
energy monotonicity along the conjugate kernel, and the sharp kernel Poincaré inequality.

* `weakBckwdsRow_splitL2_le` (one row): if `ε < 1/134` and `D ≥ 134`, then for every coordinate
  `a` and `s ∈ [T - 132, T - 1/2]`, `∫ yₐ(s)² dν_s ≤ 528`. Steps:
  - Gram: for `r ∈ J = [T - 134, T - 133]` (inside the band `[T - ε⁻¹, T - ε]`),
    `G(s) - 1 ≤ G(r) - 1 ≤ ∫ ||∇yₐ|²(r) - 1| dν_r` (`G(r) = ∫ |∇yₐ|²(r) dν_r` is nonincreasing,
    `weakBckwdsDevPoleGradEnergyAntitone`); integrating over `J` (length `1`) against the Gram
    error gives `G(s) ≤ 1 + ε ≤ 2`.
  - Poincaré (`kernelEvolution_two_poincare`) and zero mean at `s` (in the band):
    `∫ yₐ(s)² dν_s = Var ≤ 2 (T - s) G(s) ≤ 2 · 132 · 2`.
* `weakBckwdsRowSplitL2Bound`: (pt-L²) `WeakBckwdsRowSplitL2BoundStatement`, with `C = 528`.
* `weakBckwdsDevSlabChartSplitReadBound_of_mv_fderiv`: (Q2a-bd) over the two remaining leaves
  (pt-mv) and (gr-∇).

Guard: no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, (g) statement, SC, SC-a, FX, WC1,
WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo` or `CurvBall` lemma, the Box 2.16 bridge
transport module, hDevWA, spine box, `d_s|ℛ = d_g`, single-circle link or time-shift invariance
is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **One row of (pt-L²).** A strong `ε`-splitting map at scale `1` whose components solve the
heat equation on `[T - D, T]`, with `ε < 1/134` and `D ≥ 134`, has
`∫ yₐ(s)² dν_{p, T; s} ≤ 528` for every `s ∈ [T - 132, T - 1/2]`. -/
theorem weakBckwdsRow_splitL2_le (X : ClosedUnitRicciSource.{u} E) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ) {D ε : ℝ}
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hks : X.kernelStart ≤ X.time - D)
    (hsm : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (X.time - D) X.time ×ˢ univ))
    (hheat : ∀ j, ∀ s ∈ Icc (X.time - D) X.time, ∀ x,
      HasDerivWithinAt (fun s => y j s x)
        (sliceLaplacian X.data.S.base.metric s (y j s) x) (Icc (X.time - D) X.time) s)
    (hsplit : IsStrongSplittingMap X.data.S.base.metric X.kernel X.time ε 1
      X.data.basepoint y)
    (hε0 : 0 < ε) (hε : ε < 1 / 134) (hD : 134 ≤ D) (a : Fin k) :
    ∀ s ∈ Icc (X.time - 132) (X.time - 1 / 2),
      ∫ x, y a s x ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
        X.data.basepoint s ≤ 528 := by
  intro s hs
  have hK := X.isKernel
  have hinv : (134 : ℝ) < ε⁻¹ := by
    have h1 : (134 : ℝ) = (1 / 134)⁻¹ := by norm_num
    rw [h1]
    exact inv_strictAnti₀ hε0 hε
  have hband : Icc (X.time - 134) (X.time - 1 / 2) ⊆
      Icc (splittingStart X.time ε 1) (splittingEnd X.time ε 1) := by
    apply Icc_subset_Icc
    · simp only [splittingStart, one_pow, mul_one]
      linarith
    · simp only [splittingEnd, one_pow, mul_one]
      linarith
  have hsub : ∀ r, X.time - D ≤ r → Icc r X.time ⊆ Icc (X.time - D) X.time :=
    fun r hr => Icc_subset_Icc hr le_rfl
  -- The gradient energy at `s` is at most `1 + ε`.
  have hGs : ∫ z, (X.data.S.base.metric s).inner z
        (gradientFun (X.data.S.base.metric s) (y a s) z)
        (gradientFun (X.data.S.base.metric s) (y a s) z)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s ≤
      1 + ε := by
    have hpt : ∀ r ∈ Icc (X.time - 134) (X.time - 133),
        ENNReal.ofReal ((∫ z, (X.data.S.base.metric s).inner z
          (gradientFun (X.data.S.base.metric s) (y a s) z)
          (gradientFun (X.data.S.base.metric s) (y a s) z)
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s) - 1) ≤
        ∫⁻ x, ENNReal.ofReal |(X.data.S.base.metric r).inner x
          (gradientFun (X.data.S.base.metric r) (y a r) x)
          (gradientFun (X.data.S.base.metric r) (y a r) x) - 1|
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint r := by
      intro r hr
      have hrD : X.time - D ≤ r := by linarith [hr.1]
      have hmono := weakBckwdsDevPoleGradEnergyAntitone X (y a) r s X.time
        (hks.trans hrD) (by linarith [hr.2, hs.1]) (by linarith [hs.2]) le_rfl hreg
        ((hsm a).mono (prod_mono (hsub r hrD) Subset.rfl))
        (fun q hq x => (hheat a q (hsub r hrD hq) x).mono (hsub r hrD)) X.data.basepoint
      by_cases hi : Integrable (fun x => (X.data.S.base.metric r).inner x
          (gradientFun (X.data.S.base.metric r) (y a r) x)
          (gradientFun (X.data.S.base.metric r) (y a r) x))
          (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint r)
      · have : IsProbabilityMeasure (conjugateKernelMeasure X.data.S.base.metric X.kernel
            X.time X.data.basepoint r) :=
          hK.isProbabilityMeasure_conjugate (hks.trans hrD) (by linarith [hr.2]) le_rfl _
        have hi1 := hi.sub (integrable_const (1 : ℝ))
        have heq := integral_sub hi (integrable_const (1 : ℝ))
        rw [integral_const, probReal_univ, one_smul] at heq
        calc
          _ ≤ ENNReal.ofReal (∫ x, ((X.data.S.base.metric r).inner x
              (gradientFun (X.data.S.base.metric r) (y a r) x)
              (gradientFun (X.data.S.base.metric r) (y a r) x) - 1)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
                X.data.basepoint r) := by
            apply ENNReal.ofReal_le_ofReal
            rw [heq]
            linarith
          _ ≤ ENNReal.ofReal (∫ x, |(X.data.S.base.metric r).inner x
              (gradientFun (X.data.S.base.metric r) (y a r) x)
              (gradientFun (X.data.S.base.metric r) (y a r) x) - 1|
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
                X.data.basepoint r) :=
            ENNReal.ofReal_le_ofReal (integral_mono hi1 hi1.abs fun x => le_abs_self _)
          _ = _ := ofReal_integral_eq_lintegral_ofReal hi1.abs
              (ae_of_all _ fun x => abs_nonneg _)
      · rw [integral_undef hi] at hmono
        rw [ENNReal.ofReal_eq_zero.2 (by linarith)]
        exact zero_le
    have hgram := hsplit.gram a a
    simp only [splittingGramError, inv_one, one_pow, ENNReal.ofReal_one, one_mul,
      ↓reduceIte] at hgram
    have key : ENNReal.ofReal ((∫ z, (X.data.S.base.metric s).inner z
          (gradientFun (X.data.S.base.metric s) (y a s) z)
          (gradientFun (X.data.S.base.metric s) (y a s) z)
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s) - 1) ≤
        ENNReal.ofReal ε := by
      refine le_trans ?_ hgram
      calc
        _ = ∫⁻ _ in Icc (X.time - 134) (X.time - 133),
            ENNReal.ofReal ((∫ z, (X.data.S.base.metric s).inner z
              (gradientFun (X.data.S.base.metric s) (y a s) z)
              (gradientFun (X.data.S.base.metric s) (y a s) z)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
                X.data.basepoint s) - 1) := by
          rw [setLIntegral_const, Real.volume_Icc]
          norm_num
        _ ≤ _ := setLIntegral_mono' measurableSet_Icc hpt
        _ ≤ _ := lintegral_mono_set ((Icc_subset_Icc le_rfl (by linarith)).trans hband)
    have := (ENNReal.ofReal_le_ofReal_iff hε0.le).1 key
    linarith
  -- Poincaré at `s` with zero mean.
  have hsD : X.time - D ≤ s := by linarith [hs.1]
  have hsT : s < X.time := by linarith [hs.2]
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (y a s) := contMDiffOn_univ.mp
    ((hsm a).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨⟨hsD, hsT.le⟩, mem_univ x⟩))
  have hSR : ∀ r ∈ Ioo s X.time, ∀ (x : X.data.M) (V : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric r) x V V ≤
        deriv (fun r => (X.data.S.base.metric r).inner x V V) r := by
    intro r hr x V
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hflow ⟨(hks.trans hsD).trans_lt hr.1, hr.2⟩⟩ x V V).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hp := (kernelEvolution_two_poincare hK hg (hks.trans hsD) hsT le_rfl (y a s) hφ hSR
    X.data.basepoint).2
  have : IsProbabilityMeasure (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
      X.data.basepoint s) := hK.isProbabilityMeasure_conjugate (hks.trans hsD) hsT.le le_rfl _
  have hLp : MemLp (y a s) 2 (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
      X.data.basepoint s) :=
    hφ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ProbabilityTheory.variance_eq_sub hLp] at hp
  change (∫ x, y a s x ^ 2 ∂_) - (∫ x, y a s x ∂_) ^ 2 ≤ _ at hp
  rw [hsplit.mean a s (hband ⟨by linarith [hs.1], hs.2⟩)] at hp
  have hm := mul_le_mul_of_nonneg_left (hGs.trans (by linarith : 1 + ε ≤ 2))
    (by linarith [hs.2] : (0 : ℝ) ≤ 2 * (X.time - s))
  nlinarith [hs.1]

/-- **(pt-L²) proved**, with `C = 528`: eventually `ε < 1/134` and `D ≥ 134`. -/
theorem weakBckwdsRowSplitL2Bound : WeakBckwdsRowSplitL2BoundStatement.{u} E := by
  intro n hn h2 Y X D ε y U ψ h a
  refine ⟨528, ?_⟩
  filter_upwards [h.window_tendsto.eventually_ge_atTop 134,
    h.tolerance_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 134))]
    with i hD hε
  exact weakBckwdsRow_splitL2_le (X i) (y i) (h.regular i) (h.kernel_start i) (h.smooth i)
    (h.heat i) (h.split i) (h.tolerance_pos i) hε hD a

/-- **(Q2a-bd) over the two remaining leaves** (pt-mv) and (gr-∇), (pt-L²) and (gr-sm) being
proved. -/
theorem weakBckwdsDevSlabChartSplitReadBound_of_mv_fderiv
    (hMV : WeakBckwdsDevSlabStarSplitMeanValueStatement.{u} E)
    (hB : WeakBckwdsDevSlabChartSplitReadFderivBoundStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadBoundStatement.{u} E :=
  weakBckwdsDevSlabChartSplitReadBound_of_open_leaves weakBckwdsRowSplitL2Bound hMV hB

end RicciFlow.Bamler.Structure
