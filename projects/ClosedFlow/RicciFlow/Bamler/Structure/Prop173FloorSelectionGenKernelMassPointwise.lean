/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartKernelPointwiseLower

/-! # Local Gaussian lower bound for the conjugate kernel, general dimension

Bamler III, arXiv:2009.03243v2, `Lem_almost_eucl_slice_loc` (b) (positivity of the kernel).
The general-dimension port of `sliceChartGramPointKernelPointwiseLower`, on the ball
`B_t(x, 37h/40)` instead of `B_t(q, s/4)`. Write `n = dim`, `N = n²`, `τ = t - t'` with
`τ ∈ [θh²/2, θh²]`, `θ ≤ 1/2`, and `r = 19h/20 < h ≤ r_Rm(x, t)`:

* `|Rm| ≤ r⁻²` on `B_t(x, r)` at times `[t - h²/2, t]`, so `R ≤ N r⁻²`, `|Ric| ≤ N r⁻² g`;
* `g(t - σ) ≤ e^{2N} g(t)` there, by integrating `∂_t g = -2 Ric`;
* the diagonal bound at `x` and Perelman's Harnack inequality along a constant-speed time-`t`
  minimizer (inside the closed ball of radius `37h/40`) give `f(τ, y) ≤ N + 2 e^{2N} / θ`;
* hence `K(x, t; y, t') ≥ (4πθ)^{-n/2} e^{-(N + 2e^{2N}/θ)} h⁻ⁿ`.

No volume or entropy input is used.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The lower-bound coefficient `c(n, θ) = (4πθ)^{-n/2} e^{-(n² + 2 e^{2n²} / θ)}`. -/
def prop173GenKernelPointwiseConstant (n : ℕ) (θ : ℝ) : ℝ :=
  (4 * Real.pi * θ) ^ (-(n : ℝ) / 2) *
    Real.exp (-((n : ℝ) ^ 2 + 2 * Real.exp (2 * (n : ℝ) ^ 2) / θ))

theorem prop173GenKernelPointwiseConstant_pos (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    0 < prop173GenKernelPointwiseConstant n θ := by
  unfold prop173GenKernelPointwiseConstant
  have := Real.pi_pos
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- **Local Gaussian lower bound, general dimension.** Under `h ≤ r_Rm(x, t)`, for
`τ = t - t' ∈ [θh²/2, θh²]` the conjugate kernel `K(x, t; y, t')` is at least `c(n, θ) h⁻ⁿ` on
`B_t(x, 37h/40)`. -/
theorem prop173GenKernelPointwiseLower {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    (X : ClosedUnitRicciSource.{u} E) (hX : X.time = 0)
    (hreg : Icc X.kernelStart 0 ⊆ X.domain.regular)
    {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (x : X.data.M) {t h : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) (-1)) (hh : 0 < h) (hks : X.kernelStart ≤ t - h ^ 2)
    (hcurv : ENNReal.ofReal h ≤ curvatureRadius X.data.S x t) (y : X.data.M)
    (hy : riemannianEDistOf (X.data.S.base.metric t) x y < ENNReal.ofReal (37 * h / 40))
    {t' : ℝ} (ht' : t' ∈ Icc (t - θ * h ^ 2) (t - θ * h ^ 2 / 2)) :
    prop173GenKernelPointwiseConstant (Module.finrank ℝ E) θ / h ^ Module.finrank ℝ E ≤
      X.kernel x t y t' := by
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  have hθ0 : 0 < θ := hθ.1
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hdim⟩
  have hS : IsSolutionOn S := X.data.isSolution
  have hJ : Icc a X.time ⊆ X.domain.regular := by rw [hX]; exact hreg
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo a X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc a X.time ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hK : IsEvolvingHeatKernel g a X.time K := X.isKernel
  have hEnt := hK.weightedTerminalEntropyLaw hg
  have hdiag := hK.diagonalBoundaryLaw hg
  have htb : t ≤ X.time := by rw [hX]; linarith only [ht.2]
  have hs2 : 0 < h ^ 2 := by positivity
  have hks' : a ≤ t - h ^ 2 := hks
  have hT : t ∈ Ioc a X.time := ⟨by linarith only [hks', hs2], htb⟩
  set τ := t - t' with hτdef
  have hτ1 : θ * h ^ 2 / 2 ≤ τ := by linarith only [ht'.2]
  have hτ2 : τ ≤ θ * h ^ 2 := by linarith only [ht'.1]
  have hhs : θ * h ^ 2 ≤ h ^ 2 / 2 := by nlinarith only [hθ.2, hs2]
  have hτpos : 0 < τ := lt_of_lt_of_le (by positivity) hτ1
  have hτlt : τ < t - a := by linarith only [hτ2, hhs, hks', hs2]
  -- curvature control on `B_t(x, 19h/20)` for times `t - σ`, `σ ∈ [0, h²/2]`
  set r : ℝ := 19 * h / 20 with hrdef
  have hr0 : 0 < r := by positivity
  have hrad : IsCurvatureRadius S x t r :=
    isCurvatureRadius_of_lt S hr0 (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff hh).mpr (by linarith only [hh, hrdef])) hcurv)
  have hwin (σ : ℝ) (hσ : σ ∈ Icc 0 (h ^ 2 / 2)) : t - σ ∈ Icc a X.time :=
    ⟨by linarith only [hσ.2, hks', hs2], by linarith only [hσ.1, htb]⟩
  have hRm (σ : ℝ) (hσ : σ ∈ Icc 0 (h ^ 2 / 2)) (z : X.data.M)
      (hz : riemannianEDistOf (g t) x z < ENNReal.ofReal r) :
      Real.sqrt (normSq0S (g (t - σ)) z 4 (S.base.rm04 (t - σ) z)) ≤ r⁻¹ ^ 2 := by
    refine hrad.2 (t - σ) (hcarrier (hwin σ hσ)) ?_ z hz
    rw [show t - σ - t = -σ by ring, abs_neg, abs_of_nonneg hσ.1, hrdef]
    nlinarith only [hσ.2, hs2]
  set N : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hscal (σ : ℝ) (hσ : σ ∈ Icc 0 (h ^ 2 / 2)) (z : X.data.M)
      (hz : riemannianEDistOf (g t) x z < ENNReal.ofReal r) :
      S.scalar (t - σ) z ≤ N * r⁻¹ ^ 2 := by
    have hab := scalar_abs_le_rm (g (t - σ)) z
    change |S.scalar (t - σ) z| ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 *
      Real.sqrt (normSq0S (g (t - σ)) z 4 (S.base.rm04 (t - σ) z)) at hab
    exact (le_abs_self _).trans (hab.trans
      (mul_le_mul_of_nonneg_left (hRm σ hσ z hz) hN0))
  -- metric distortion `g(t - σ) ≤ e^{2N} g(t)` on the same ball
  have hslabR : Icc (t - h ^ 2 / 2) t ⊆ X.domain.regular := fun w hw =>
    hJ ⟨by linarith only [hw.1, hks', hs2], hw.2.trans htb⟩
  have hslab : Icc (t - h ^ 2 / 2) t ⊆ X.domain.carrier :=
    hslabR.trans X.domain.regular_subset
  have hreg' : Ioo (t - h ^ 2 / 2) t ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hslabR
  set Km : ℝ := 2 * (N * (r⁻¹ ^ 2)) with hKmdef
  set L : ℝ := Real.exp (2 * N) with hLdef
  have hmet (σ : ℝ) (hσ : σ ∈ Icc 0 (h ^ 2 / 2)) (z : X.data.M)
      (hz : riemannianEDistOf (g t) x z < ENNReal.ofReal r) (v : TangentSpace 𝓘(ℝ, E) z) :
      (g (t - σ)).inner z v v ≤ L * (g t).inner z v v := by
    have hderiv : ∀ w ∈ Icc (t - h ^ 2 / 2) t, ∃ d : ℝ,
        HasDerivWithinAt (fun w' => (g w').inner z v v) d (Icc (t - h ^ 2 / 2) t) w ∧
          |d| ≤ Km * (g w).inner z v v := by
      intro w hw
      refine ⟨_, metricPDE_Icc S hS hslab hreg' w hw z v v, ?_⟩
      have hwσ : t - w ∈ Icc 0 (h ^ 2 / 2) := ⟨by linarith only [hw.2], by linarith only [hw.1]⟩
      have hRm' := hRm (t - w) hwσ z hz
      rw [sub_sub_cancel] at hRm'
      have hRic := ricci_quadratic_form_le_dim_sq_rm S w z v
      have hin := metric_inner_self_nonneg (S.base.metric w) z v
      have hRic' : |ricciTensor (S.base.metric w) z v v| ≤
          N * (r⁻¹ ^ 2) * (S.base.metric w).inner z v v :=
        hRic.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRm' hN0) hin)
      rw [abs_mul, abs_neg, abs_two]
      change 2 * |ricciTensor (S.base.metric w) z v v| ≤ Km * (S.base.metric w).inner z v v
      rw [hKmdef]
      nlinarith only [hRic']
    have hc := inner_le_exp_mul_inner_of_abs_deriv_le g z v hderiv
      (s := t - σ) (t := t) ⟨by linarith only [hσ.2], by linarith only [hσ.1]⟩
      ⟨by linarith only [hs2], le_rfl⟩
    refine hc.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (metric_inner_self_nonneg _ z v))
    rw [show t - σ - t = -σ by ring, abs_neg, abs_of_nonneg hσ.1]
    have hrs : (r⁻¹ * h) ^ 2 = 400 / 361 := by rw [hrdef]; field_simp; norm_num
    have hK0 : 0 ≤ Km := by positivity
    calc Km * σ ≤ Km * (h ^ 2 / 2) := mul_le_mul_of_nonneg_left hσ.2 hK0
      _ = N * (r⁻¹ * h) ^ 2 := by rw [hKmdef]; ring
      _ ≤ 2 * N := by rw [hrs]; nlinarith only [hN0]
  -- the constant-speed time-`t` minimizer from `x` to `y`
  set d : ℝ := (riemannianEDistOf (g t) x y).toReal with hddef
  have hd : d < 37 * h / 40 := ENNReal.toReal_lt_of_lt_ofReal hy
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  obtain ⟨α, hα, hα0, hα1, hstay, hspeed⟩ :=
    exists_contMDiff_curve_speed_eq_of_isCompact_riemannianClosedBall (g t) x y
      (a := τ / 2) (b := τ) (by linarith only [hτpos]) hy
      (Geometry.Metric.isClosed_riemannianClosedBallOf (g t) x (37 * h / 40)).isCompact
  have hball (σ : ℝ) (hσ : σ ∈ Icc (τ / 2) τ) :
      riemannianEDistOf (g t) x (α σ) < ENNReal.ofReal r :=
    (hstay hσ).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr0).mpr (by linarith only [hh, hrdef]))
  have hσwin (σ : ℝ) (hσ : σ ∈ Icc (τ / 2) τ) : σ ∈ Icc 0 (h ^ 2 / 2) :=
    ⟨by linarith only [hσ.1, hτpos], by linarith only [hσ.2, hτ2, hhs]⟩
  set Rb : ℝ := N * r⁻¹ ^ 2 with hRbdef
  set A : ℝ := Rb + L * (d ^ 2 / (τ - τ / 2) ^ 2) with hAdef
  have hL0 : 0 < L := Real.exp_pos _
  have hA : 0 ≤ A := by positivity
  have hbound : ∀ σ ∈ Icc (τ / 2) τ, S.scalar (t - σ) (α σ) +
      (S.base.metric (t - σ)).inner (α σ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) α σ 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) α σ 1) ≤ A := by
    intro σ hσ
    have h1 := hscal σ (hσwin σ hσ) (α σ) (hball σ hσ)
    have h2 := hmet σ (hσwin σ hσ) (α σ) (hball σ hσ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) α σ 1)
    rw [hspeed σ hσ] at h2
    change S.scalar (t - σ) (α σ) + (g (t - σ)).inner (α σ) _ _ ≤ A
    rw [hAdef]
    linarith only [h1, h2]
  have hc := terminalPotential_curve_bound S hS hflow hg hK hEnt hT
    (τ₀ := τ / 2) (τ₁ := τ) (by linarith only [hτpos]) (by linarith only [hτpos]) hτlt
    x α hα hA hbound
  rw [hα0, hα1] at hc
  -- the diagonal value at `x`
  have hxx : riemannianEDistOf (g t) x x < ENNReal.ofReal r := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr0
  have hdg := (terminalDensity_diagonal_lower S hS hflow hg hK hEnt hdiag hT
    (τ := τ / 2) ⟨by linarith only [hτpos], by linarith only [hτpos, hτlt]⟩ x Rb
    (fun ρ hρ => hscal ρ ⟨hρ.1.le, by linarith only [hρ.2, hτpos, hτ2, hhs]⟩ x hxx)).1
  -- the potential bound `f(τ, y) ≤ N + 2 e^{2N} / θ`
  set n := Module.finrank ℝ E with hndef
  set F0 := terminalPotential n K x t (τ / 2) x with hF0
  set F1 := terminalPotential n K x t τ y with hF1
  have hRb0 : 0 ≤ Rb := by positivity
  have hsq : Real.sqrt (τ / 2) ≤ Real.sqrt τ := Real.sqrt_le_sqrt (by linarith only [hτpos])
  have h1 : Real.sqrt (τ / 2) * F0 ≤ Real.sqrt τ * (Rb * τ / 6) := by
    calc Real.sqrt (τ / 2) * F0 ≤ Real.sqrt (τ / 2) * (Rb * (τ / 2) / 3) :=
          mul_le_mul_of_nonneg_left hdg (Real.sqrt_nonneg _)
      _ = Real.sqrt (τ / 2) * (Rb * τ / 6) := by ring
      _ ≤ Real.sqrt τ * (Rb * τ / 6) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
  have h2 : Real.sqrt τ * F1 ≤ Real.sqrt τ * (Rb * τ / 6 + A * τ / 4) := by
    have hc' : Real.sqrt τ * F1 ≤ Real.sqrt (τ / 2) * F0 + A / 2 * Real.sqrt τ * (τ - τ / 2) :=
      hc
    linarith only [hc', h1]
  have h3 : F1 ≤ Rb * τ / 6 + A * τ / 4 :=
    le_of_mul_le_mul_left h2 (Real.sqrt_pos.mpr hτpos)
  have hRbs : Rb * h ^ 2 = N * (400 / 361) := by rw [hRbdef, hrdef]; field_simp; ring
  have h4 : Rb * τ ≤ N := by
    calc Rb * τ ≤ Rb * (h ^ 2 / 2) := mul_le_mul_of_nonneg_left (hτ2.trans hhs) hRb0
      _ = Rb * h ^ 2 / 2 := by ring
      _ ≤ N := by rw [hRbs]; nlinarith only [hN0]
  have h5 : d ^ 2 / τ ≤ 2 / θ := by
    rw [div_le_iff₀ hτpos]
    have hd2 : d ^ 2 ≤ h ^ 2 := by nlinarith only [hd, hd0, hh]
    have he : 2 / θ * (θ * h ^ 2 / 2) = h ^ 2 := by field_simp
    have hm : 2 / θ * (θ * h ^ 2 / 2) ≤ 2 / θ * τ :=
      mul_le_mul_of_nonneg_left hτ1 (by positivity)
    linarith only [hd2, he, hm]
  have hAτ : A * τ / 4 = Rb * τ / 4 + L * (d ^ 2 / τ) := by
    rw [hAdef]
    field_simp
    ring
  have hf : F1 ≤ N + 2 * L / θ := by
    have hL : L * (d ^ 2 / τ) ≤ 2 * L / θ := by
      calc L * (d ^ 2 / τ) ≤ L * (2 / θ) := mul_le_mul_of_nonneg_left h5 hL0.le
        _ = 2 * L / θ := by ring
    have hRbτ : 0 ≤ Rb * τ := mul_nonneg hRb0 hτpos.le
    linarith only [h3, hAτ, h4, hL, hRbτ]
  -- the kernel value
  have hKeq : X.kernel x t y t' = terminalDensity K x t τ y := by
    simp only [terminalDensity, hτdef, sub_sub_cancel]
    rfl
  have he := congrFun (density_potential n (terminalDensity K x t τ) hτpos
    (fun z => terminalDensity_pos hK htb ⟨hτpos, hτlt.le⟩ x z)) y
  change perelmanDensityPrefactor n τ * Real.exp (-F1) = terminalDensity K x t τ y at he
  rw [hKeq, ← he]
  have hpi := Real.pi_pos
  have hpref : (4 * Real.pi * θ) ^ (-(n : ℝ) / 2) / h ^ n ≤ perelmanDensityPrefactor n τ := by
    have hz : -(n : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [this]
    have hb : 0 < 4 * Real.pi * τ := by positivity
    have hle : 4 * Real.pi * τ ≤ 4 * Real.pi * θ * h ^ 2 := by
      have := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      linarith only [this]
    have hmono := Real.rpow_le_rpow_of_nonpos hb hle hz
    have hsplit : (4 * Real.pi * θ * h ^ 2) ^ (-(n : ℝ) / 2) =
        (4 * Real.pi * θ) ^ (-(n : ℝ) / 2) / h ^ n := by
      have hhn : (h ^ 2) ^ (-(n : ℝ) / 2) = (h ^ n)⁻¹ := by
        rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le,
          show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
          Real.rpow_neg hh.le, Real.rpow_natCast]
      rw [Real.mul_rpow (by positivity) (by positivity), hhn]
      exact (div_eq_mul_inv _ _).symm
    unfold perelmanDensityPrefactor
    change _ ≤ (4 * Real.pi * τ) ^ (-(n : ℝ) / 2)
    rw [← hsplit]
    exact hmono
  have hexp : Real.exp (-(N + 2 * L / θ)) ≤ Real.exp (-F1) :=
    Real.exp_le_exp.mpr (by linarith only [hf])
  have hcs : prop173GenKernelPointwiseConstant n θ / h ^ n =
      (4 * Real.pi * θ) ^ (-(n : ℝ) / 2) / h ^ n * Real.exp (-(N + 2 * L / θ)) := by
    unfold prop173GenKernelPointwiseConstant
    rw [hNdef, hLdef]
    ring
  rw [hcs]
  exact mul_le_mul hpref hexp (Real.exp_pos _).le (prefactor_pos n hτpos).le

end RicciFlow.Bamler.Structure
