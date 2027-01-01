/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassDistortion
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassNoncollapse

/-! # Volume distortion and noncollapsing near `(x, t)`, general dimension

Bamler III, arXiv:2009.03243v2, `Lem_almost_eucl_slice_loc` (b). General-dimension ports of
`sliceChartGramPointVolumeDistortion` and `sliceChartGramPointNoncollapse`, with `n = dim`,
`N = n²`, under `h ≤ r_Rm(x, t)`:

* **Distortion** (`prop173GenVolumeDistortion`): for `t' ∈ [t - h²/2, t]` and Borel
  `U ⊆ B_t(x, 37h/40)`, `vol_{t'} U ≥ e^{-2nN} vol_t U`. With `r = 19h/20`, `|Ric| ≤ N r⁻²`
  there, so `g(t) ≤ e^{2N} g(t')` and `vol_t ≤ e^{nN} vol_{t'}`.
* **Noncollapsing** (`prop173GenNoncollapse`): for `z ∈ B_t(x, .9h)` and `ρ ≤ 1/40`,
  `vol_t B_t(z, ρh) ≥ c(n, Y, ρ) hⁿ`. Here `r_Rm(z, t) > 4ρh`, so the scalar curvature is at
  most `(ρh/n)⁻²` on `B_t(z, ρh/n)`; `(z, t) ∈ P*(x, t; h)` transfers the entropy bound, and
  Bamler's scalar-controlled noncollapsing applies at radius `ρh/n`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Transport RicciFlow.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The distortion coefficient `c₀(n) = e^{-2n · n²}`. -/
def prop173GenVolumeDistortionConstant (n : ℕ) : ℝ :=
  Real.exp (-(2 * (n : ℝ) * (n : ℝ) ^ 2))

/-- **Volume distortion, general dimension.** For `t' ∈ [t - h²/2, t]` the time-`t'` volume of
a Borel subset of `B_t(x, 37h/40)` is at least `c₀(n)` times its time-`t` volume. -/
theorem prop173GenVolumeDistortion {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart 0 ⊆ X.domain.regular) (x : X.data.M) {t h : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) (-1)) (hh : 0 < h) (hks : X.kernelStart ≤ t - h ^ 2)
    (hcurv : ENNReal.ofReal h ≤ curvatureRadius X.data.S x t)
    (U : Set X.data.M) (hU : MeasurableSet[borel X.data.M] U)
    (hUsub : U ⊆ {y | riemannianEDistOf (X.data.S.base.metric t) x y <
      ENNReal.ofReal (37 * h / 40)})
    {t' : ℝ} (ht' : t' ∈ Icc (t - h ^ 2 / 2) t) :
    ENNReal.ofReal (prop173GenVolumeDistortionConstant (Module.finrank ℝ E)) *
        sliceVolume X.data.S.base.metric t U ≤ sliceVolume X.data.S.base.metric t' U := by
  let S := X.data.S
  let g := S.base.metric
  have hS : IsSolutionOn S := X.data.isSolution
  have hslabR : Icc (t - h ^ 2 / 2) t ⊆ X.domain.regular := fun r hr =>
    hreg ⟨by nlinarith only [hr.1, hks, sq_nonneg h], by linarith only [hr.2, ht.2]⟩
  have hslab : Icc (t - h ^ 2 / 2) t ⊆ X.domain.carrier :=
    hslabR.trans X.domain.regular_subset
  have hreg' : Ioo (t - h ^ 2 / 2) t ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hslabR
  set r : ℝ := 19 * h / 20 with hrdef
  have hr0 : 0 < r := by positivity
  have hrad : IsCurvatureRadius S x t r :=
    isCurvatureRadius_of_lt S hr0 (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff hh).mpr (by linarith only [hh, hrdef])) hcurv)
  set n := Module.finrank ℝ E with hndef
  set N : ℝ := ((n : ℕ) : ℝ) ^ 2 with hNdef
  have hN0 : 0 ≤ N := by positivity
  set K : ℝ := 2 * (N * (r⁻¹ ^ 2)) with hKdef
  have hderiv (y : X.data.M) (hy : y ∈ U) (v : TangentSpace 𝓘(ℝ, E) y) :
      ∀ w ∈ Icc (t - h ^ 2 / 2) t, ∃ d : ℝ,
        HasDerivWithinAt (fun z => (g z).inner y v v) d (Icc (t - h ^ 2 / 2) t) w ∧
          |d| ≤ K * (g w).inner y v v := by
    intro w hw
    refine ⟨_, metricPDE_Icc S hS hslab hreg' w hw y v v, ?_⟩
    have htime : |w - t| ≤ r ^ 2 := by
      rw [abs_of_nonpos (by linarith only [hw.2]), hrdef]
      nlinarith only [hw.1, sq_nonneg h]
    have hyr : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r :=
      (hUsub hy).trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hh, hrdef]))
    have hRm := hrad.2 w (hslab hw) htime y hyr
    have hRic := ricci_quadratic_form_le_dim_sq_rm S w y v
    have hin := metric_inner_self_nonneg (S.base.metric w) y v
    have hRic' : |ricciTensor (S.base.metric w) y v v| ≤
        N * (r⁻¹ ^ 2) * (S.base.metric w).inner y v v :=
      hRic.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRm hN0) hin)
    rw [abs_mul, abs_neg, abs_two]
    change 2 * |ricciTensor (S.base.metric w) y v v| ≤ K * (S.base.metric w).inner y v v
    rw [hKdef]
    nlinarith only [hRic']
  set Q : ℝ := Real.exp (K * |t - t'|) with hQdef
  have hQ : 0 < Q := Real.exp_pos _
  have hcomp : ∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      (g t).inner y v v ≤ Q * (g t').inner y v v := fun y hy v =>
    inner_le_exp_mul_inner_of_abs_deriv_le g y v (hderiv y hy v)
      ⟨by nlinarith only [ht'.1, sq_nonneg h], le_rfl⟩ ht'
  have hle := volumeMeasure_restrict_le (g t') (g t) hQ hU hcomp
  have hm := Measure.le_iff'.mp hle univ
  simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at hm
  have hx : K * |t - t'| ≤ 2 * N := by
    rw [abs_of_nonneg (by linarith only [ht'.2])]
    have hd : t - t' ≤ h ^ 2 / 2 := by linarith only [ht'.1]
    have hK0 : 0 ≤ K := by positivity
    have hrs : (r⁻¹ * h) ^ 2 = 400 / 361 := by rw [hrdef]; field_simp; norm_num
    calc K * (t - t') ≤ K * (h ^ 2 / 2) := mul_le_mul_of_nonneg_left hd hK0
      _ = N * (r⁻¹ * h) ^ 2 := by rw [hKdef]; ring
      _ ≤ 2 * N := by rw [hrs]; nlinarith only [hN0]
  have hQ1 : 1 ≤ Q := Real.one_le_exp (by positivity)
  have hQL : Q ≤ Real.exp (2 * N) := Real.exp_le_exp.mpr hx
  have hsq : Real.sqrt (Q ^ n) ≤ Real.exp (2 * N) ^ n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hL1 : 1 ≤ Real.exp (2 * N) ^ n := one_le_pow₀ (hQ1.trans hQL)
    calc Q ^ n ≤ Real.exp (2 * N) ^ n := pow_le_pow_left₀ hQ.le hQL n
      _ ≤ (Real.exp (2 * N) ^ n) ^ 2 := by nlinarith only [hL1]
  have hpow : Real.exp (2 * N) ^ n = Real.exp (2 * (n : ℝ) * N) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hcoef : prop173GenVolumeDistortionConstant n * Real.sqrt (Q ^ n) ≤ 1 := by
    unfold prop173GenVolumeDistortionConstant
    calc Real.exp (-(2 * (n : ℝ) * (n : ℝ) ^ 2)) * Real.sqrt (Q ^ n)
        ≤ Real.exp (-(2 * (n : ℝ) * (n : ℝ) ^ 2)) * Real.exp (2 * N) ^ n :=
          mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = 1 := by rw [hpow, ← Real.exp_add, hNdef]; simp
  have hc0 : 0 ≤ prop173GenVolumeDistortionConstant n := (Real.exp_pos _).le
  change ENNReal.ofReal (prop173GenVolumeDistortionConstant n) *
      riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t) U ≤
    riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t') U
  calc ENNReal.ofReal (prop173GenVolumeDistortionConstant n) *
        riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t) U
      ≤ ENNReal.ofReal (prop173GenVolumeDistortionConstant n) *
          (ENNReal.ofReal (Real.sqrt (Q ^ n)) *
            riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t') U) := by gcongr
    _ = ENNReal.ofReal (prop173GenVolumeDistortionConstant n * Real.sqrt (Q ^ n)) *
          riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t') U := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc0]
    _ ≤ 1 * riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t') U := by
        gcongr
        exact ENNReal.ofReal_le_one.mpr hcoef
    _ = _ := one_mul _

/-- The noncollapsing coefficient `c(n, Y, ρ) = κ(n) e^{-B(n, Y)} (ρ/n)ⁿ`. -/
def prop173GenNoncollapseConstant (n : ℕ) (Y ρ : ℝ) : ℝ :=
  noncollapseVolumeConstant n * Real.exp (-parabolicBallNashLowerBudget n Y) * (ρ / n) ^ n

theorem prop173GenNoncollapseConstant_pos (n : ℕ) (Y : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hn : 0 < n) :
    0 < prop173GenNoncollapseConstant n Y ρ := by
  unfold prop173GenNoncollapseConstant
  have := noncollapseVolumeConstant_pos n
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- **Entropy noncollapsing, general dimension.** Under `h ≤ r_Rm(x, t)` and
`N_{x,t}(η⁻¹h²) ≥ -Y` with `η ≤ 1/2`, every ball `B_t(z, ρh)` with `z ∈ B_t(x, .9h)` and
`ρ ≤ 1/40` has time-`t` volume at least `c(n, Y, ρ) hⁿ`. -/
theorem prop173GenNoncollapse {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdimpos : 0 < Module.finrank ℝ E)
    (X : ClosedUnitRicciSource.{u} E) (hX : X.time = 0)
    (hreg : Icc X.kernelStart 0 ⊆ X.domain.regular) (Y : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 40)) (x : X.data.M) {t η h : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) (-1)) (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hh : 0 < h)
    (hks : X.kernelStart ≤ splittingStart t η h)
    (hcurv : ENNReal.ofReal h ≤ curvatureRadius X.data.S x t)
    (hent : -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η h) t x)
    (z : X.data.M)
    (hz : riemannianEDistOf (X.data.S.base.metric t) x z < ENNReal.ofReal (9 * h / 10)) :
    ENNReal.ofReal (prop173GenNoncollapseConstant (Module.finrank ℝ E) Y ρ *
        h ^ Module.finrank ℝ E) ≤
      sliceVolume X.data.S.base.metric t
        {w | riemannianEDistOf (X.data.S.base.metric t) z w < ENNReal.ofReal (ρ * h)} := by
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  have hηpos : 0 < η := hη.1
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hdimpos⟩
  have hS : IsSolutionOn S := X.data.isSolution
  have hJ : Icc a X.time ⊆ X.domain.regular := by rw [hX]; exact hreg
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo a X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc a X.time ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have htb : t ≤ X.time := by rw [hX]; linarith only [ht.2]
  have hinv : 2 ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hηpos]
    linarith only [hη.2]
  have hks' : a ≤ t - η⁻¹ * h ^ 2 := hks
  have hmul : 2 * h ^ 2 ≤ η⁻¹ * h ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg h)
  have hs2 : 0 < h ^ 2 := by positivity
  have hks2 : a ≤ t - 2 * h ^ 2 := by linarith only [hks', hmul]
  have hat : a ≤ t := by linarith only [hks2, hs2]
  -- The central entropy bound at scale `h²`.
  have hm := pointedNashEntropy_antitoneOn_scale S hS X.isKernel hg htb
    (fun r hr => hflow ⟨hr.1, hr.2.trans_le htb⟩)
    (fun r hr => hcarrier ⟨hr.1, hr.2.trans htb⟩) hdimpos x
  have hNx : -Y ≤ pointedNashEntropy g K (t - h ^ 2) t x := by
    have h1 : h ^ 2 ∈ Ioc (0 : ℝ) (t - a) := ⟨hs2, by linarith only [hks2, hs2]⟩
    have h2 : η⁻¹ * h ^ 2 ∈ Ioc (0 : ℝ) (t - a) :=
      ⟨by linarith only [hmul, hs2], by linarith only [hks']⟩
    have hh' : pointedNashEntropy g K (t - η⁻¹ * h ^ 2) t x ≤
        pointedNashEntropy g K (t - h ^ 2) t x :=
      hm h1 h2 (by linarith only [hmul, hs2])
    have hent' : -Y ≤ pointedNashEntropy g K (t - η⁻¹ * h ^ 2) t x := hent
    exact hent'.trans hh'
  -- `(z, t)` lies in the P-star ball `P*(x, t; h)`.
  have hSR : ∀ r ∈ Ioo a X.time, ∀ (y : X.data.M) (w : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (S.base.metric r) y w w ≤
        deriv (fun s => (S.base.metric s).inner y w w) r := by
    intro r hr y w
    have hh' := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ y w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh'.symm.le
  let p : SlabPoint X.data.M a X.time := (x, ⟨t, hat, htb⟩)
  let p' : SlabPoint X.data.M a X.time := (z, ⟨t, hat, htb⟩)
  have hbase : a ≤ t - h ^ 2 := by linarith only [hks2, hs2]
  have hcontract := distanceAt_mono g K X.isKernel hg hSR p p' hbase
    (sub_le_self t hs2.le) le_rfl le_rfl
  have hsame := distanceAt_same_time g K X.isKernel p p' rfl
  have hdx : (riemannianEDistOf (g t) x z).toReal < 9 * h / 10 :=
    ENNReal.toReal_lt_of_lt_ofReal hz
  let R : ℝ≥0 := ⟨h, hh.le⟩
  have hR2 : R ^ 2 = ⟨h ^ 2, sq_nonneg h⟩ := NNReal.eq (by simp only [NNReal.coe_pow]; rfl)
  have hzP : (z, t) ∈ kernelParabolicBall X.isKernel (x, t) R := by
    unfold kernelParabolicBall
    rw [hR2]
    refine ⟨hbase, htb, sub_le_self t hs2.le, htb, le_add_of_nonneg_right hs2.le, ?_⟩
    exact (hcontract.trans_eq hsame).trans_lt
      (hdx.trans (by change 9 * h / 10 < h; linarith only [hh]))
  set n := Module.finrank ℝ E with hndef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hdimpos
  set r : ℝ := ρ * h / n with hrdef
  have hρh : 0 < ρ * h := mul_pos hρ.1 hh
  have hr0 : 0 < r := by positivity
  have hrle : r ≤ ρ * h := by
    rw [hrdef, div_le_iff₀ (by linarith only [hn1])]
    nlinarith only [hρh, hn1]
  have hrρ : r ∈ Ioc (0 : ℝ) ((R : ℝ) / 2) := by
    refine ⟨hr0, hrle.trans ?_⟩
    change ρ * h ≤ h / 2
    nlinarith only [hρ.2, hh]
  have hNz := pointedNashEntropy_ge_of_mem_kernelParabolicBall S hS X.isKernel hg hflow
    hcarrier (x, t) (z, t) R hh hks2 hzP hrρ hNx
  -- The curvature radius at `(z, t)` exceeds `4 ρ h`.
  have htri : ∀ (u : ℝ) (y₁ y₂ y₃ : X.data.M),
      riemannianEDistOf (g u) y₁ y₃ ≤
        riemannianEDistOf (g u) y₁ y₂ + riemannianEDistOf (g u) y₂ y₃ :=
    fun u => riemannianEDistOf_triangle (g u)
  have hrad : curvatureRadius S x t ≤ curvatureRadius S z t + riemannianEDistOf (g t) x z :=
    parabolicBoundRadius_le_add_dist htri x z t
  have hradius : ENNReal.ofReal (4 * (ρ * h)) < curvatureRadius S z t := by
    by_contra hle'
    have hle := not_lt.mp hle'
    have hlt : ENNReal.ofReal h < ENNReal.ofReal (4 * (ρ * h) + 9 * h / 10) := by
      calc ENNReal.ofReal h ≤ curvatureRadius S z t + riemannianEDistOf (g t) x z :=
            hcurv.trans hrad
        _ < ENNReal.ofReal (4 * (ρ * h)) + ENNReal.ofReal (9 * h / 10) :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) hle hz
        _ = ENNReal.ofReal (4 * (ρ * h) + 9 * h / 10) :=
            (ENNReal.ofReal_add (by linarith only [hρh]) (by linarith only [hh])).symm
    have hh' := (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hρh, hh])).mp hlt
    nlinarith only [hh', hρ.2, hh]
  have hb := isCurvatureRadius_of_lt S (by linarith only [hρh] : 0 < 4 * (ρ * h)) hradius
  have hscalar (y : X.data.M) (hy : y ∈ riemannianBallOf (g t) z r) :
      metricScalarAt (g t) y ≤ r⁻¹ ^ 2 := by
    have hyR : y ∈ riemannianBallOf (g t) z (4 * (ρ * h)) :=
      lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (by linarith only [hrle, hρh]))
    have hc : curvDerivNorm 0 (g t) y ≤ (4 * (ρ * h))⁻¹ ^ 2 := by
      change Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) y 4 (S.base.rm04 t y)) ≤ _
      have htime : |t - t| ≤ (4 * (ρ * h)) ^ 2 := by
        simpa only [sub_self, abs_zero] using sq_nonneg (4 * (ρ * h))
      exact hb.2 t (hcarrier ⟨hat, htb⟩) htime y hyR
    have hn0 : (0 : ℝ) < n := by linarith only [hn1]
    have hfin : ((n : ℕ) : ℝ) ^ 2 * (4 * (ρ * h))⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := by
      rw [hrdef, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [inv_div, div_eq_mul_inv, mul_inv (4 : ℝ) (ρ * h)]
      apply mul_le_mul_of_nonneg_left _ hn0.le
      have := inv_nonneg.mpr hρh.le
      linarith only [this]
    calc metricScalarAt (g t) y ≤ |metricScalarAt (g t) y| := le_abs_self _
      _ ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 * curvDerivNorm 0 (g t) y :=
        abs_scalar_le_curvDerivNorm _ _
      _ ≤ ((n : ℕ) : ℝ) ^ 2 * (4 * (ρ * h))⁻¹ ^ 2 := by gcongr
      _ ≤ r⁻¹ ^ 2 := hfin
  have hrsq : r ^ 2 ≤ h ^ 2 := by
    have hle : r ≤ h := hrle.trans (by nlinarith only [hρ.2, hh])
    exact pow_le_pow_left₀ hr0.le hle 2
  have hv := volume_ball_ge_entropy_of_scalar_le S hS X.isKernel hg hflow hcarrier
    hr0 (le_trans hbase (by linarith only [hrsq])) htb hdimpos z hscalar
  -- Compare the small ball with `B_t(z, ρ h)`.
  have hsub : riemannianBallOf (g t) z r ⊆
      {w | riemannianEDistOf (g t) z w < ENNReal.ofReal (ρ * h)} := fun w hw =>
    lt_of_lt_of_le hw (ENNReal.ofReal_le_ofReal hrle)
  refine le_trans ?_ (measure_mono hsub)
  refine le_trans ?_ ENNReal.ofReal_toReal_le
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ hv
  unfold prop173GenNoncollapseConstant
  have hexp : Real.exp (-parabolicBallNashLowerBudget n Y) ≤
      Real.exp (pointedNashEntropy S.family.metric X.kernel (t - r ^ 2) t z) :=
    Real.exp_le_exp.mpr hNz
  have hnc := noncollapseVolumeConstant_pos n
  have hreq : ρ / n * h = r := by rw [hrdef]; ring
  calc noncollapseVolumeConstant n * Real.exp (-parabolicBallNashLowerBudget n Y) *
        (ρ / n) ^ n * h ^ n
      = noncollapseVolumeConstant n * Real.exp (-parabolicBallNashLowerBudget n Y) *
          r ^ n := by rw [← hreq, mul_pow]; ring
    _ ≤ _ := by gcongr

end RicciFlow.Bamler.Structure
