/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCaptureProof
import RicciFlow.Bamler.Transport.KernelLocation
import RicciFlow.Bamler.Transport.OrdinaryComparisonContinuous
import RicciFlow.Geometry.Metric.DiracMoment
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # (Cap-L) `WeakBckwdsDevWideSlabCentreLocateStatement`, and (S3) with no children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, line 7286;
Bamler HK (arXiv:2008.07093v3), `Prop_Var_location_Ric_bound` and `Cor_P_sub_Pvar`(b).

Proof of (Cap-L), constants depending on `n` and `C₀` only (`N = n²`, `r_K = √124`):

1. (Cap-D) on `[s, T]` for each `s ∈ [T - 124, T]`: with `q = e^{-124 K}` and `2ρ ≤ q² R`,
   the time-`T` ball `B_T(c, ρ)` lies in `B_s(c, R)`, so `|Rm| ≤ 1` and `|Ric| ≤ N` on the
   conventional cylinder `B_T(c, ρ) × [T - 124, T]`.
2. `kernel_worldline_moment_le_on_subinterval` (`r = √124`, `α = 1`, `K = 124 N`):
   `W₁^{T-124}(ν_{c,T}, δ_c) ≤ L`.
3. Triangle with `W₁^{T-124}(δ_c, ν_{x,T}) = ∫ d_{T-124}(c, ·) dν_{x,T} ≤ C₀`: `(x, T)` lies in the
   transport neighbourhood `P*(c, T; A, 124, 0)`, `A = max C₀ 0 + L + 1`.
4. `ordinary_transport_neighborhoods_of_continuous_threshold` (reverse inclusion, `r = 1`,
   `K = N`) with `A' = ordinaryComparisonContinuousThreshold n 1 A N 124 0` and `ρ = max A' 12`:
   `d_T(c, x) < A' =: D₁`; `R₀ = 2ρ / q² + 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **(Cap-L) is proved**: the backward distortion (Cap-D) caps `|Ric|` on the conventional
cylinder about `(c, T)`, the worldline moment bound locates `ν_{c, T; T - 124}` near `c`, and the
reverse transport/ordinary comparison turns the resulting `W₁` bound into `d_T(c, x) < D₁`. -/
theorem weakBckwdsDevWideSlabCentreLocate :
    WeakBckwdsDevWideSlabCentreLocateStatement.{u} E := by
  intro n hdim h2n C₀
  have hn : 0 < Module.finrank ℝ E := by omega
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  obtain ⟨KD, hKD, hDs⟩ := weakBckwdsDevWideSlabBackwardDistortion.{u} (E := E) n hdim h2n
  set N : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set rK : ℝ := Real.sqrt 124 with hrK
  have hrK0 : 0 < rK := by positivity
  have hrK2 : rK ^ 2 = 124 := Real.sq_sqrt (by norm_num)
  have hrK12 : rK ≤ 12 := by nlinarith
  set L : ℝ := localKernelLocationConstant (Module.finrank ℝ E) 1 (124 * N) * rK with hL
  have hL0 : 0 ≤ L := mul_nonneg (localKernelLocationConstant_pos _ one_pos).le hrK0.le
  set A : ℝ := max C₀ 0 + L + 1 with hA
  have hA1 : 1 ≤ A := by have := le_max_right C₀ 0; linarith
  obtain ⟨-, hmain⟩ := ordinary_transport_neighborhoods_of_continuous_threshold.{uE, uE, u}
    (Module.finrank ℝ E) hn 1 A N 124 0 one_pos hA1 hN0 (by norm_num) le_rfl
  set A' : ℝ := ordinaryComparisonContinuousThreshold (Module.finrank ℝ E) 1 A N 124 0
    with hA'
  set ρ : ℝ := max A' 12 with hρ
  have hρ12 : 12 ≤ ρ := le_max_right _ _
  set q : ℝ := Real.exp (-(KD * 124)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  refine ⟨A', 2 * ρ / (q * q) + 1, fun R hR X x c hks hreg hmov hint => ?_⟩
  have hqq : 2 * ρ ≤ q * q * R := by
    have h := (div_le_iff₀ (mul_pos hq0 hq0)).mp (show 2 * ρ / (q * q) ≤ R by linarith)
    linarith
  have hR0 : 0 < R := by
    have : 0 ≤ 2 * ρ / (q * q) := div_nonneg (by linarith) (mul_self_nonneg q)
    linarith
  have hT124 : X.time - 124 ≤ X.time := by linarith
  have hab : X.kernelStart ≤ X.time := hks.trans hT124
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  have hIoo : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hS := X.data.isSolution
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  -- Step 1: `|Rm| ≤ 1`, hence `|Ric| ≤ N`, on `B_T(c, ρ) × [T - 124, T]`.
  have hcurv : ∀ s ∈ Icc (X.time - 124) X.time, ∀ z : X.data.M,
      riemannianEDistOf (X.data.S.base.metric X.time) c z < ENNReal.ofReal ρ →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s) z ≤ 1 := by
    intro s hs z hz
    have hqs1 : Real.exp (-(KD * (X.time - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hKD (by linarith [hs.2])))
    have hqqs : q ≤ Real.exp (-(KD * (X.time - s))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hKD))
    have hsq : q * q ≤ Real.exp (-(KD * (X.time - s))) * Real.exp (-(KD * (X.time - s))) :=
      mul_le_mul hqqs hqqs hq0.le (hq0.le.trans hqqs)
    have hin : ρ ≤ Real.exp (-(KD * (X.time - s))) *
        (Real.exp (-(KD * (X.time - s))) * (R / 2)) := by nlinarith
    have hout : Real.exp (-(KD * (X.time - s))) * (R / 2) ≤ R := by nlinarith
    have hzs := hDs X s X.time R c z hs.2 hR0
      ((Icc_subset_Icc (hks.trans hs.1) le_rfl).trans hreg)
      (fun s' hs' w hw => hmov s' ⟨hs.1.trans hs'.1, hs'.2⟩ w hw)
      (hz.trans_le (ENNReal.ofReal_le_ofReal hin))
    exact hmov s hs z (hzs.trans_le (ENNReal.ofReal_le_ofReal hout))
  have hcn : ∀ t (y : X.data.M), RicciFlow.Pseudolocality.curvatureNorm
      (X.data.S.base.metric t) y =
        Real.sqrt (normSq0S (X.data.S.base.metric t) y 4 (X.data.S.base.rm04 t y)) := by
    intro t y
    simp only [RicciFlow.Pseudolocality.curvatureNorm, SolutionFamily.rm04, metricRm04_apply]
  have hric : ∀ s ∈ Icc (X.time - 124) X.time, ∀ z : X.data.M,
      riemannianEDistOf (X.data.S.base.metric X.time) c z < ENNReal.ofReal ρ →
      Real.sqrt (normSq0S (X.data.S.base.metric s) z 2 (X.data.S.ricciAt s z)) ≤ N := by
    intro s hs z hz
    have h3 : Real.sqrt (normSq0S (X.data.S.base.metric s) z 2 (X.data.S.ricciAt s z)) ≤
        N * Real.sqrt (normSq0S (X.data.S.base.metric s) z 4 (X.data.S.base.rm04 s z)) :=
      RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
        X.data.S.base.metric X.domain s z
    have h4 := hcurv s hs z hz
    rw [hcn] at h4
    calc _ ≤ _ := h3
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left h4 hN0
      _ = N := mul_one N
  -- Step 2: the kernel based at `(c, T)` is located near `c` at time `T - 124`.
  have hRicK : ∀ s ∈ Icc (X.time - rK ^ 2) X.time, ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric X.time) c y < ENNReal.ofReal (1 * rK) →
        Real.sqrt (normSq0S (X.data.S.base.metric s) y 2 (X.data.S.ricciAt s y)) ≤
          124 * N / rK ^ 2 := by
    intro s hs y hy
    rw [hrK2] at hs ⊢
    rw [mul_div_cancel_left₀ _ (by norm_num : (124 : ℝ) ≠ 0)]
    refine hric s hs y (hy.trans_le (ENNReal.ofReal_le_ofReal ?_))
    rw [one_mul]
    exact hrK12.trans hρ12
  have hloc : ∀ (s : ℝ) (has : X.kernelStart ≤ s) (hsT : s ≤ X.time), s = X.time - 124 →
      (riemannianWassersteinOne (X.data.S.base.metric s)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hsT le_rfl c)
        (Measure.dirac c).toProbabilityMeasure).toReal ≤ L := by
    intro s has hsT hs
    have hs' : s = X.time - rK ^ 2 := by rw [hrK2]; exact hs
    subst hs'
    exact kernel_worldline_moment_le_on_subinterval X.data.S hS hrK0 one_pos
      (mul_nonneg (by norm_num) hN0) hcarrier hIoo hg has le_rfl c hRicK X.kernel X.isKernel
  -- Step 3: `(x, T)` lies in the transport neighbourhood `P*(c, T; A, 124, 0)`.
  have h124 : X.time - 124 * 1 ^ 2 = X.time - 124 := by norm_num
  let p : SlabPoint X.data.M X.kernelStart X.time := (c, ⟨X.time, hab, le_rfl⟩)
  let qx : SlabPoint X.data.M X.kernelStart X.time := (x, ⟨X.time, hab, le_rfl⟩)
  have hstart : X.kernelStart ≤ p.2.1 - 124 * 1 ^ 2 := by
    change X.kernelStart ≤ X.time - 124 * 1 ^ 2
    rw [h124]
    exact hks
  have hsp : p.2.1 - 124 * 1 ^ 2 ≤ p.2.1 := by
    change X.time - 124 * 1 ^ 2 ≤ X.time
    rw [h124]
    exact hT124
  have hsq : p.2.1 - 124 * 1 ^ 2 ≤ qx.2.1 := hsp
  have hdist : distanceAt X.data.S.base.metric X.kernel X.isKernel p qx hstart hsp hsq ≤
      L + C₀ := by
    have htri := riemannianWassersteinOne_toReal_triangle
      (X.data.S.base.metric (X.time - 124 * 1 ^ 2))
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hstart hsp le_rfl c)
      (Measure.dirac c).toProbabilityMeasure
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hstart hsq le_rfl x)
    have h1 := hloc _ hstart hsp h124
    have h2 := riemannianWassersteinOne_dirac_toReal_eq_integral
      (X.data.S.base.metric (X.time - 124 * 1 ^ 2)) c
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hstart hsq le_rfl x)
    rw [← h124] at hint
    have h3 : ∫ w, (riemannianEDistOf (X.data.S.base.metric (X.time - 124 * 1 ^ 2)) c w).toReal
        ∂((conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hstart hsq le_rfl
          x : ProbabilityMeasure X.data.M) : Measure X.data.M) ≤ C₀ := hint
    change (riemannianWassersteinOne (X.data.S.base.metric (X.time - 124 * 1 ^ 2))
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hstart hsp le_rfl c)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hstart hsq le_rfl
        x)).toReal ≤ L + C₀
    linarith
  have hqx : qx ∈ transportNeighborhood X.data.S.base.metric X.kernel X.isKernel p (A * 1)
      (124 * 1 ^ 2) (0 * 1 ^ 2) := by
    refine ⟨hstart, hsp, hsq, ?_, ?_⟩
    · change X.time ≤ X.time + 0 * 1 ^ 2
      norm_num
    · rw [mul_one]
      have := le_max_left C₀ 0
      linarith
  -- Step 4: the reverse comparison puts `(x, T)` in the ordinary neighbourhood.
  have hRicO : ∀ z ∈ ordinaryNeighborhood X.data.S.base.metric p (A' * 1) (124 * 1 ^ 2)
      (0 * 1 ^ 2),
      Real.sqrt (normSq0S (X.data.S.base.metric z.2.1) z.1 2 (X.data.S.ricciAt z.2.1 z.1)) ≤
        N / 1 ^ 2 := by
    rintro ⟨z, s, hs⟩ ⟨h1, h2, h3⟩
    rw [one_pow, div_one]
    have h1' : X.time - 124 * 1 ^ 2 ≤ s := h1
    have h2' : s ≤ X.time + 0 * 1 ^ 2 := h2
    have h3' : (riemannianEDistOf (X.data.S.base.metric X.time) c z).toReal < A' * 1 := h3
    refine hric s ⟨by linarith, by linarith⟩ z ?_
    refine (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr ?_
    exact h3'.trans_le (by rw [mul_one]; exact le_max_left _ _)
  have hord := (hmain A' le_rfl rfl X.data.S hS hcarrier hIoo hg X.kernel X.isKernel p 1
    one_pos hstart).2 hRicO hqx
  obtain ⟨-, -, hd⟩ := hord
  have hd' : (riemannianEDistOf (X.data.S.base.metric X.time) c x).toReal < A' * 1 := hd
  rw [mul_one] at hd'
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (X.data.S.base.metric X.time) c x)]
  exact ENNReal.ofReal_le_ofReal hd'.le

/-- **(S3) with no children**: (Cap-P), (Cap-L) and (Cap-D) are all proved. -/
theorem weakBckwdsDevWideSlabCapture : WeakBckwdsDevWideSlabCaptureStatement.{u} E :=
  weakBckwdsDevWideSlabCapture_of_locate weakBckwdsDevWideSlabCentreLocate

end RicciFlow.Bamler.Structure
