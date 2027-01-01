/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabRowDriftProof

/-! # (D-R-F) `WeakBckwdsDevWideSlabRowDriftFutureStatement`, and (D-R) with no children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, line 7268;
Bamler HK (arXiv:2008.07093v3), `Prop_Var_location_Ric_bound`, `Cor_P_sub_Pvar`(b).

Proof of (D-R-F), `τ ∈ [120, 125]`, `s = T - τ`, `b = T - 125`, `s⁻ = s - 5 ∈ [b - 5, b]`,
`N = n²`, `L = localKernelLocationConstant n 1 (5 N)`, `Q = √(125 H_n)`:

1. (Cap-D) on `[s', t₀]` for `t₀ ∈ [T - 125, T - 120]`, `s' ∈ [t₀ - 5, t₀]`: with
   `q = e^{-5 K}` and `2ρ ≤ q² R₀`, `|Rm| ≤ 1`, hence `|Ric| ≤ N`, on `B_{t₀}(c, ρ) × [s', t₀]`.
2. The worldline moment bound (`r² = t₀ - s' ≤ 5`) gives `W₁^{s'}(ν_{c, t₀; s'}, δ_c) ≤ 3 L`.
3. At `s⁻`: `W₁(ν_{c,s}, δ_c) ≤ 3L`, `W₁(δ_c, ν_{c,b}) ≤ 3L`, `W₁(ν_{c,b}, ν_{x,T}) ≤ Q` and
   `W₁(ν_{x,T}, ν_{z,s}) ≤ Q` (monotonicity from `b` and from `s`, `H_n`-centre bounds), so
   `(z, s)` lies in the transport neighbourhood `P*(c, s; A, 5, 0)`, `A = 6 L + 2 Q + 1`.
4. `ordinary_transport_neighborhoods_of_continuous_threshold` (reverse inclusion, `r = 1`,
   `K = N`, `T⁻ = 5`, `T⁺ = 0`) with `A'` the continuous threshold and `ρ = max A' 3` gives
   `d_s(c, z) < A'`; `R₀ = 2ρ / q² + 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **(D-R-F) is proved**: (Cap-D) caps `|Ric|` near `c` on `[s - 5, s]`, the worldline moment
bound and `W₁` monotonicity put `(z, s)` in the transport neighbourhood `P*(c, s; A, 5, 0)`, and
the reverse transport/ordinary comparison turns this into `d_s(c, z) < A'`. -/
theorem weakBckwdsDevWideSlabRowDriftFuture :
    WeakBckwdsDevWideSlabRowDriftFutureStatement.{u} E := by
  intro n hdim h2n
  have hn : 0 < Module.finrank ℝ E := by omega
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  obtain ⟨KD, hKD, hDs⟩ := weakBckwdsDevWideSlabBackwardDistortion.{u} (E := E) n hdim h2n
  set N : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set L : ℝ := localKernelLocationConstant (Module.finrank ℝ E) 1 (5 * N) with hL
  have hL0 : 0 ≤ L := (localKernelLocationConstant_pos _ one_pos).le
  have hH0 : 0 ≤ Hn (Module.finrank ℝ E) := (Hn_pos _).le
  set Q : ℝ := Real.sqrt (Hn (Module.finrank ℝ E) * 125) with hQ
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  set A : ℝ := L * 3 + (L * 3 + Q) + Q + 1 with hA
  have hA1 : 1 ≤ A := by linarith [mul_nonneg hL0 (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨-, hmain⟩ := ordinary_transport_neighborhoods_of_continuous_threshold.{uE, uE, u}
    (Module.finrank ℝ E) hn 1 A N 5 0 one_pos hA1 hN0 (by norm_num) le_rfl
  set A' : ℝ := ordinaryComparisonContinuousThreshold (Module.finrank ℝ E) 1 A N 5 0 with hA'
  set ρ : ℝ := max A' 3 with hρ
  have hρ3 : 3 ≤ ρ := le_max_right _ _
  set q : ℝ := Real.exp (-(KD * 5)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  set R₀ : ℝ := 2 * ρ / (q * q) + 1 with hR₀
  have hR₀0 : 0 < R₀ := by
    have : 0 ≤ 2 * ρ / (q * q) := div_nonneg (by linarith) (mul_self_nonneg q)
    linarith
  have hqq : 2 * ρ ≤ q * q * R₀ := by
    have : q * q * (2 * ρ / (q * q)) = 2 * ρ := by field_simp
    nlinarith [mul_pos hq0 hq0]
  refine ⟨A', R₀, hR₀0, fun X x c hks hreg hmov hc τ hτ z hz => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = X.time - 125 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = X.time - τ := ⟨_, rfl⟩
  rw [← hb] at hc
  rw [← hs] at hz ⊢
  have hsT : s ≤ X.time := by linarith [hτ.1]
  have hbT : b ≤ X.time := by linarith
  have hreg' : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  -- Step 1: `|Rm| ≤ 1`, hence `|Ric| ≤ N`, on `B_{t₀}(c, ρ) × [t₀ - 5, t₀]`, by (Cap-D).
  have hcurv : ∀ t₀ ∈ Icc (X.time - 125) (X.time - 120), ∀ s' ∈ Icc (t₀ - 5) t₀,
      ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric t₀) c y < ENNReal.ofReal ρ →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s') y ≤ 1 := by
    intro t₀ ht₀ s' hs' y hy
    have he1 : Real.exp (-(KD * (t₀ - s'))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hKD (by linarith [hs'.2])))
    have hqe : q ≤ Real.exp (-(KD * (t₀ - s'))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hs'.1]) hKD))
    have hsq := mul_le_mul_of_nonneg_right (mul_le_mul hqe hqe hq0.le (hq0.le.trans hqe))
      hR₀0.le
    have hin : ρ ≤ Real.exp (-(KD * (t₀ - s'))) *
        (Real.exp (-(KD * (t₀ - s'))) * (R₀ / 2)) := by nlinarith
    have hout : Real.exp (-(KD * (t₀ - s'))) * (R₀ / 2) ≤ R₀ := by
      nlinarith [mul_le_mul_of_nonneg_right he1 hR₀0.le]
    have hys := hDs X s' t₀ R₀ c y hs'.2 hR₀0
      ((Icc_subset_Icc (hks.trans (by linarith [hs'.1, ht₀.1])) (by linarith [ht₀.2])).trans
        hreg)
      (fun s'' hs'' w hw => hmov s'' ⟨by linarith [hs''.1, hs'.1, ht₀.1],
        by linarith [hs''.2, ht₀.2]⟩ w hw)
      (hy.trans_le (ENNReal.ofReal_le_ofReal hin))
    exact hmov s' ⟨by linarith [hs'.1, ht₀.1], by linarith [hs'.2, ht₀.2]⟩ y
      (hys.trans_le (ENNReal.ofReal_le_ofReal hout))
  have hcn : ∀ t (y : X.data.M), RicciFlow.Pseudolocality.curvatureNorm
      (X.data.S.base.metric t) y =
        Real.sqrt (normSq0S (X.data.S.base.metric t) y 4 (X.data.S.base.rm04 t y)) := by
    intro t y
    simp only [RicciFlow.Pseudolocality.curvatureNorm, SolutionFamily.rm04, metricRm04_apply]
  have hric : ∀ t₀ ∈ Icc (X.time - 125) (X.time - 120), ∀ s' ∈ Icc (t₀ - 5) t₀,
      ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric t₀) c y < ENNReal.ofReal ρ →
      Real.sqrt (normSq0S (X.data.S.base.metric s') y 2 (X.data.S.ricciAt s' y)) ≤ N := by
    intro t₀ ht₀ s' hs' y hy
    have h3 : Real.sqrt (normSq0S (X.data.S.base.metric s') y 2 (X.data.S.ricciAt s' y)) ≤
        N * Real.sqrt (normSq0S (X.data.S.base.metric s') y 4 (X.data.S.base.rm04 s' y)) :=
      RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
        X.data.S.base.metric X.domain s' y
    have h4 := hcurv t₀ ht₀ s' hs' y hy
    rw [hcn] at h4
    calc _ ≤ _ := h3
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left h4 hN0
      _ = N := mul_one N
  -- Step 2: the kernel based at `(c, t₀)` is located near `c` at time `s' ∈ [t₀ - 5, t₀]`.
  have hloc : ∀ t₀ ∈ Icc (X.time - 125) (X.time - 120), ∀ (s' : ℝ)
      (has' : X.kernelStart ≤ s') (hst : s' ≤ t₀) (htT : t₀ ≤ X.time), t₀ - 5 ≤ s' →
      (riemannianWassersteinOne (X.data.S.base.metric s')
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has' hst htT c)
        (Measure.dirac c).toProbabilityMeasure).toReal ≤ L * 3 := by
    intro t₀ ht₀ s' has' hst htT h5
    rcases hst.eq_or_lt with heq | hlt
    · subst heq
      rw [conjugateKernelProbability_self, riemannianWassersteinOne_dirac_dirac,
        riemannianEDistOf_self, ENNReal.toReal_zero]
      exact mul_nonneg hL0 (by norm_num)
    · have hpos : 0 < t₀ - s' := sub_pos.mpr hlt
      have h5' : t₀ - s' ≤ 5 := by linarith
      set r : ℝ := Real.sqrt (t₀ - s') with hr
      have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 = t₀ - s' := Real.sq_sqrt hpos.le
      have hr3 : r ≤ 3 := by nlinarith
      have hRicK : ∀ s'' ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : X.data.M,
          riemannianEDistOf (X.data.S.base.metric t₀) c y < ENNReal.ofReal (1 * r) →
            Real.sqrt (normSq0S (X.data.S.base.metric s'') y 2 (X.data.S.ricciAt s'' y)) ≤
              5 * N / r ^ 2 := by
        intro s'' hs'' y hy
        rw [hr2] at hs'' ⊢
        refine (hric t₀ ht₀ s'' ⟨by linarith [hs''.1], hs''.2⟩ y
          (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))).trans ?_
        rw [le_div_iff₀ hpos]
        nlinarith [mul_le_mul_of_nonneg_left h5' hN0]
      have key : ∀ (s'' : ℝ) (has'' : X.kernelStart ≤ s'') (hst' : s'' ≤ t₀),
          s'' = t₀ - r ^ 2 →
          (riemannianWassersteinOne (X.data.S.base.metric s'')
            (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has'' hst' htT
              c)
            (Measure.dirac c).toProbabilityMeasure).toReal ≤ L * r := by
        intro s'' has'' hst' hs''
        subst hs''
        exact kernel_worldline_moment_le_on_subinterval X.data.S X.data.isSolution hr0 one_pos
          (mul_nonneg (by norm_num) hN0) hcarrier hreg' hg has'' htT c hRicK X.kernel
          X.isKernel
      exact (key s' has' hst (by linarith)).trans (mul_le_mul_of_nonneg_left hr3 hL0)
  -- The Ricci flow equation gives the super-Ricci inequality used by `W₁` monotonicity.
  have hSR : ∀ v ∈ Ioo X.kernelStart X.time, ∀ (y : X.data.M) (w : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (X.data.S.base.metric v) y w w ≤
        deriv (fun u => (X.data.S.base.metric u).inner y w w) v := by
    intro v hv y w
    have hh := (metricDerivAt X.data.S X.data.isSolution ⟨v, hreg' hv⟩ y w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  -- Step 3: the transport distance of `(c, s)` and `(z, s)` at `s - 5`.
  have hbound : ∀ sm : ℝ, sm = s - 5 → ∀ (hasm : X.kernelStart ≤ sm) (hsms : sm ≤ s),
      (riemannianWassersteinOne (X.data.S.base.metric sm)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsms hsT c)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsms hsT
          z)).toReal ≤ L * 3 + (L * 3 + Q) + Q := by
    intro sm hsm hasm hsms
    have hsmb : sm ≤ b := by linarith [hτ.1]
    have hsI : s ∈ Icc (X.time - 125) (X.time - 120) :=
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hbI : b ∈ Icc (X.time - 125) (X.time - 120) := ⟨by linarith, by linarith⟩
    have e1 := hloc s hsI sm hasm hsms hsT (by linarith)
    have e2 := hloc b hbI sm hasm hsmb hbT (by linarith [hτ.2])
    -- monotonicity from `b` down to `sm`
    have hm := X.isKernel.wassersteinOne_mixture_le hg hasm hsmb hbT
      (fun v hv => hSR v ⟨hasm.trans_lt hv.1, hv.2.trans_le hbT⟩)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel (hasm.trans hsmb) hbT
        le_rfl x) (Measure.dirac c).toProbabilityMeasure
    rw [show conjugateKernelMixture X.data.S.base.metric X.kernel X.isKernel hasm hsmb hbT
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel (hasm.trans hsmb)
          hbT le_rfl x) =
        conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm
          (hsmb.trans hbT) le_rfl x from
        X.isKernel.conjugateKernelMixture_conjugate hasm hsmb hbT le_rfl x,
      conjugateKernelMixture_dirac] at hm
    have hm' := ENNReal.toReal_mono (riemannianWassersteinOne_ne_top _ _ _) hm
    have hcb := hc.wassersteinOne_dirac_le X.isKernel (hasm.trans hsmb) le_rfl
    rw [riemannianWassersteinOne_comm] at hcb
    have hTb : Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - b)) = Q := by
      rw [show X.time - b = 125 by linarith]
    -- monotonicity from `s` down to `sm`
    have hm2 := X.isKernel.wassersteinOne_mixture_le hg hasm hsms hsT
      (fun v hv => hSR v ⟨hasm.trans_lt hv.1, hv.2.trans_le hsT⟩)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel (hasm.trans hsms) hsT
        le_rfl x) (Measure.dirac z).toProbabilityMeasure
    rw [show conjugateKernelMixture X.data.S.base.metric X.kernel X.isKernel hasm hsms hsT
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel (hasm.trans hsms)
          hsT le_rfl x) =
        conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm
          (hsms.trans hsT) le_rfl x from
        X.isKernel.conjugateKernelMixture_conjugate hasm hsms hsT le_rfl x,
      conjugateKernelMixture_dirac] at hm2
    have hm2' := ENNReal.toReal_mono (riemannianWassersteinOne_ne_top _ _ _) hm2
    have hzs := hz.wassersteinOne_dirac_le X.isKernel (hasm.trans hsms) le_rfl
    rw [riemannianWassersteinOne_comm] at hzs
    have hzs' : Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) ≤ Q :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hH0)
    -- the `W₁` triangles
    have t1 := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric sm)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsms hsT c)
      (Measure.dirac c).toProbabilityMeasure
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsms hsT z)
    have t2 := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric sm)
      (Measure.dirac c).toProbabilityMeasure
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsmb hbT c)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsms hsT z)
    have t3 := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric sm)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsmb hbT c)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm
        (hsms.trans hsT) le_rfl x)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsms hsT z)
    have c1 := congrArg ENNReal.toReal (riemannianWassersteinOne_comm
      (X.data.S.base.metric sm) (Measure.dirac c).toProbabilityMeasure
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsmb hbT c))
    have c2 := congrArg ENNReal.toReal (riemannianWassersteinOne_comm
      (X.data.S.base.metric sm)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm hsmb hbT c)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hasm
        (hsms.trans hsT) le_rfl x))
    linarith
  -- Step 4: `(z, s)` lies in `P*(c, s; A, 5, 0)`, and the reverse comparison closes.
  have hs5 : s - 5 * 1 ^ 2 = s - 5 := by norm_num
  have hsI : s ∈ Icc X.kernelStart X.time := ⟨hks.trans (by linarith [hτ.2]), hsT⟩
  let p : SlabPoint X.data.M X.kernelStart X.time := (c, ⟨s, hsI⟩)
  let qz : SlabPoint X.data.M X.kernelStart X.time := (z, ⟨s, hsI⟩)
  have hstart : X.kernelStart ≤ p.2.1 - 5 * 1 ^ 2 := by
    change X.kernelStart ≤ s - 5 * 1 ^ 2
    rw [hs5]
    exact hks.trans (by linarith [hτ.2])
  have hsp : p.2.1 - 5 * 1 ^ 2 ≤ p.2.1 := by
    change s - 5 * 1 ^ 2 ≤ s
    norm_num
  have hsq : p.2.1 - 5 * 1 ^ 2 ≤ qz.2.1 := hsp
  have hdist : distanceAt X.data.S.base.metric X.kernel X.isKernel p qz hstart hsp hsq ≤
      L * 3 + (L * 3 + Q) + Q :=
    hbound (s - 5 * 1 ^ 2) hs5 hstart hsp
  have hqz : qz ∈ transportNeighborhood X.data.S.base.metric X.kernel X.isKernel p (A * 1)
      (5 * 1 ^ 2) (0 * 1 ^ 2) := by
    refine ⟨hstart, hsp, hsq, ?_, ?_⟩
    · change s ≤ s + 0 * 1 ^ 2
      norm_num
    · rw [mul_one]
      linarith
  have hRicO : ∀ w ∈ ordinaryNeighborhood X.data.S.base.metric p (A' * 1) (5 * 1 ^ 2)
      (0 * 1 ^ 2),
      Real.sqrt (normSq0S (X.data.S.base.metric w.2.1) w.1 2 (X.data.S.ricciAt w.2.1 w.1)) ≤
        N / 1 ^ 2 := by
    rintro ⟨w, t, ht⟩ ⟨h1, h2, h3⟩
    rw [one_pow, div_one]
    have h1' : s - 5 * 1 ^ 2 ≤ t := h1
    have h2' : t ≤ s + 0 * 1 ^ 2 := h2
    have h3' : (riemannianEDistOf (X.data.S.base.metric s) c w).toReal < A' * 1 := h3
    refine hric s ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ t ⟨by linarith, by linarith⟩ w ?_
    refine (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr ?_
    exact h3'.trans_le (by rw [mul_one]; exact le_max_left _ _)
  have hord := (hmain A' le_rfl rfl X.data.S X.data.isSolution hcarrier hreg' hg X.kernel
    X.isKernel p 1 one_pos hstart).2 hRicO hqz
  obtain ⟨-, -, hd⟩ := hord
  have hd' : (riemannianEDistOf (X.data.S.base.metric s) c z).toReal < A' * 1 := hd
  rw [mul_one] at hd'
  exact hd'.le

/-- **(D-R) with no children**: (D-R-P) and (D-R-F) are both proved. -/
theorem weakBckwdsDevWideSlabRowDrift : WeakBckwdsDevWideSlabRowDriftStatement.{u} E :=
  weakBckwdsDevWideSlabRowDrift_of_future weakBckwdsDevWideSlabRowDriftFuture

end RicciFlow.Bamler.Structure
