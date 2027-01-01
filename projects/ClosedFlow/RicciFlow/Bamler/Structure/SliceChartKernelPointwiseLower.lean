/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassChildren
import RicciFlow.Analysis.Heat.Evolving.TerminalPotentialCurveBound
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelDiagonal
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedEntropy
import RicciFlow.Geometry.Flow.RicciFlow.MovingBall
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import DifferentialGeometry.Geometry.Metric.Family.Comparison
import DifferentialGeometry.Geometry.Metric.CurveEnergy.CompactBall
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Local Gaussian lower bound for the pole kernel

Proof of `SliceChartGramPointKernelPointwiseLowerStatement`. No volume or entropy
input is used. With `τ = t - t' ∈ [h s²/2, h s²]` and `f` the potential of
`K(q, t; ·, t - τ)`:

* the diagonal bound gives `f(τ/2, q) ≤ R₀ τ / 6`, `R₀ = 16 (4/(3s))²`;
* Perelman's Harnack inequality integrated along a constant-speed time-`t`
  minimizer from `q` (at `τ/2`) to `y` (at `τ`), which stays in `B_t(q, s/4)`,
  gives `f(τ, y) ≤ R₀ τ (1/6 + 1/4) + e²⁹ d_t(q, y)² / τ ≤ 6 + e²⁹ / (8 h)`;
  the metric distortion `g(t - σ) ≤ e²⁹ g(t)` comes from `|Ric| ≤ 16 |Rm|`;
* hence `K = (4πτ)⁻² e^{-f} ≥ c(h) s⁻⁴`.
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

section Curve
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A smooth constant-speed curve on `[a, b]` from `p` to `q` inside the closed
ball, with squared speed `d(p, q)² / (b - a)²`. -/
theorem exists_contMDiff_curve_speed_eq_of_isCompact_riemannianClosedBall
    (g : SmoothRiemannianMetric I M) (p q : M) {R a b : ℝ} (hab : a < b)
    (hR : riemannianEDistOf g p q < ENNReal.ofReal R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R)) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧ α a = p ∧ α b = q ∧
      MapsTo α (Icc a b) (riemannianClosedBallOf g p R) ∧
      ∀ t ∈ Icc a b, g.inner (α t) (mfderiv 𝓘(ℝ, ℝ) I α t 1) (mfderiv 𝓘(ℝ, ℝ) I α t 1) =
        (riemannianEDistOf g p q).toReal ^ 2 / (b - a) ^ 2 := by
  obtain ⟨γ, hγ, hzero, hone, hstay, hspeed⟩ :=
    exists_contMDiff_minimizer_in_riemannianClosedBall g p q hR hcompact
  let τ : ℝ → ℝ := fun t => (t - a) / (b - a)
  let α : ℝ → M := γ ∘ τ
  have hτ : ContDiff ℝ ∞ τ := (contDiff_id.sub contDiff_const).div_const _
  have hα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α := hγ.comp hτ.contMDiff
  have hτmap : MapsTo τ (Icc a b) (Icc 0 1) := by
    intro t ht
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)⟩
  refine ⟨α, hα, ?_, ?_, (fun t ht => hstay (hτmap ht)), ?_⟩
  · simpa only [α, τ, Function.comp_apply, sub_self, zero_div] using hzero
  · simpa only [α, τ, Function.comp_apply, div_self (sub_ne_zero.mpr hab.ne')] using hone
  have hvel (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) I α t 1 =
      (b - a)⁻¹ • mfderiv 𝓘(ℝ, ℝ) I γ (τ t) 1 := by
    have haff : τ = fun s : ℝ => (b - a)⁻¹ * s + (-(b - a)⁻¹ * a) := by
      funext s
      dsimp only [τ]
      ring
    have hh := DifferentialGeometry.Geometry.mfderiv_comp_affine_apply_one t (b - a)⁻¹
      (-(b - a)⁻¹ * a) (hγ.mdifferentiable (by simp) _)
    have heq : α = fun s : ℝ => γ ((b - a)⁻¹ * s + (-(b - a)⁻¹ * a)) := by
      rw [show α = γ ∘ τ from rfl, haff]
      rfl
    rw [heq, haff]
    exact hh
  intro t ht
  rw [hvel, Exponential.gInner_smul_self]
  change (b - a)⁻¹ ^ 2 * g.inner (γ (τ t))
    (mfderiv 𝓘(ℝ, ℝ) I γ (τ t) 1) (mfderiv 𝓘(ℝ, ℝ) I γ (τ t) 1) = _
  rw [hspeed (τ t) (hτmap ht)]
  simp only [div_eq_mul_inv, inv_pow, mul_comm]

end Curve

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The lower-bound coefficient `c(h) = e^{-(6 + e²⁹/(8h))} / (16 π² h²)`. -/
def sliceChartKernelPointwiseLowerConstant (h : ℝ) : ℝ :=
  Real.exp (-(6 + Real.exp 29 / (8 * h))) / (16 * Real.pi ^ 2 * h ^ 2)

theorem sliceChartKernelPointwiseLowerConstant_pos {h : ℝ} (hh : 0 < h) :
    0 < sliceChartKernelPointwiseLowerConstant h := by
  unfold sliceChartKernelPointwiseLowerConstant
  have := Real.pi_pos
  positivity

/-- Local Gaussian lower bound for the pole kernel, with no volume or entropy input. -/
theorem sliceChartGramPointKernelPointwiseLower :
    SliceChartGramPointKernelPointwiseLowerStatement.{u, uE} := by
  intro h hh
  refine ⟨sliceChartKernelPointwiseLowerConstant h,
    sliceChartKernelPointwiseLowerConstant_pos hh.1, ?_⟩
  intro E _ _ _ hE X hX hreg q t s ht hs hks hcurv y hy t' ht'
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  have hs0 : 0 < s := hs.1
  have hh0 : 0 < h := hh.1
  have hdimpos : 0 < Module.finrank ℝ E := by omega
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hdimpos⟩
  have hS : IsSolutionOn S := X.data.isSolution
  have hJ : Icc a X.time ⊆ X.domain.regular := by rw [hX]; exact hreg
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo a X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc a X.time ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hK : IsEvolvingHeatKernel g a X.time K := X.isKernel
  have hEnt := hK.weightedTerminalEntropyLaw hg
  have hdiag := hK.diagonalBoundaryLaw hg
  have htb : t ≤ X.time := by rw [hX]; linarith only [ht.2]
  have hs2 : 0 < s ^ 2 := by positivity
  have hks' : a ≤ t - s ^ 2 := hks
  have hT : t ∈ Ioc a X.time := ⟨by linarith only [hks', hs2], htb⟩
  set τ := t - t' with hτdef
  have hτ1 : h * s ^ 2 / 2 ≤ τ := by linarith only [ht'.2]
  have hτ2 : τ ≤ h * s ^ 2 := by linarith only [ht'.1]
  have hhs : h * s ^ 2 ≤ s ^ 2 / 2 := by nlinarith only [hh.2, hs2]
  have hτpos : 0 < τ := lt_of_lt_of_le (by positivity) hτ1
  have hτlt : τ < t - a := by linarith only [hτ2, hhs, hks', hs2]
  -- curvature control on `B_t(q, 3s/4)` for times `t - σ`, `σ ∈ [0, s²/2]`
  set r : ℝ := 3 * s / 4 with hrdef
  have hr0 : 0 < r := by positivity
  have hrad : IsCurvatureRadius S q t r :=
    isCurvatureRadius_of_lt S hr0 (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr (by linarith only [hs0, hrdef])) hcurv)
  have hwin (σ : ℝ) (hσ : σ ∈ Icc 0 (s ^ 2 / 2)) : t - σ ∈ Icc a X.time :=
    ⟨by linarith only [hσ.2, hks', hs2], by linarith only [hσ.1, htb]⟩
  have hRm (σ : ℝ) (hσ : σ ∈ Icc 0 (s ^ 2 / 2)) (z : X.data.M)
      (hz : riemannianEDistOf (g t) q z < ENNReal.ofReal r) :
      Real.sqrt (normSq0S (g (t - σ)) z 4 (S.base.rm04 (t - σ) z)) ≤ r⁻¹ ^ 2 := by
    refine hrad.2 (t - σ) (hcarrier (hwin σ hσ)) ?_ z hz
    rw [show t - σ - t = -σ by ring, abs_neg, abs_of_nonneg hσ.1, hrdef]
    nlinarith only [hσ.2, hs2]
  have hn : ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 = 16 := by rw [hE]; norm_num
  have hscal (σ : ℝ) (hσ : σ ∈ Icc 0 (s ^ 2 / 2)) (z : X.data.M)
      (hz : riemannianEDistOf (g t) q z < ENNReal.ofReal r) :
      S.scalar (t - σ) z ≤ 16 * r⁻¹ ^ 2 := by
    have hab := scalar_abs_le_rm (g (t - σ)) z
    change |S.scalar (t - σ) z| ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 *
      Real.sqrt (normSq0S (g (t - σ)) z 4 (S.base.rm04 (t - σ) z)) at hab
    rw [hn] at hab
    exact (le_abs_self _).trans (hab.trans (by linarith only [hRm σ hσ z hz]))
  -- metric distortion `g(t - σ) ≤ e²⁹ g(t)` on the same ball
  have hslabR : Icc (t - s ^ 2 / 2) t ⊆ X.domain.regular := fun w hw =>
    hJ ⟨by linarith only [hw.1, hks', hs2], hw.2.trans htb⟩
  have hslab : Icc (t - s ^ 2 / 2) t ⊆ X.domain.carrier :=
    hslabR.trans X.domain.regular_subset
  have hreg' : Ioo (t - s ^ 2 / 2) t ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hslabR
  set Km : ℝ := 2 * (16 * (r⁻¹ ^ 2)) with hKmdef
  have hmet (σ : ℝ) (hσ : σ ∈ Icc 0 (s ^ 2 / 2)) (z : X.data.M)
      (hz : riemannianEDistOf (g t) q z < ENNReal.ofReal r) (v : TangentSpace 𝓘(ℝ, E) z) :
      (g (t - σ)).inner z v v ≤ Real.exp 29 * (g t).inner z v v := by
    have hderiv : ∀ w ∈ Icc (t - s ^ 2 / 2) t, ∃ d : ℝ,
        HasDerivWithinAt (fun w' => (g w').inner z v v) d (Icc (t - s ^ 2 / 2) t) w ∧
          |d| ≤ Km * (g w).inner z v v := by
      intro w hw
      refine ⟨_, metricPDE_Icc S hS hslab hreg' w hw z v v, ?_⟩
      have hwσ : t - w ∈ Icc 0 (s ^ 2 / 2) := ⟨by linarith only [hw.2], by linarith only [hw.1]⟩
      have hRm' := hRm (t - w) hwσ z hz
      rw [sub_sub_cancel] at hRm'
      have hRic := ricci_quadratic_form_le_dim_sq_rm S w z v
      rw [hn] at hRic
      have hin := metric_inner_self_nonneg (S.base.metric w) z v
      have hRic' : |ricciTensor (S.base.metric w) z v v| ≤
          16 * (r⁻¹ ^ 2) * (S.base.metric w).inner z v v :=
        hRic.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRm' (by norm_num)) hin)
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
    have hrs : r⁻¹ * s = 4 / 3 := by rw [hrdef]; field_simp
    have hK0 : 0 ≤ Km := by positivity
    calc Km * σ ≤ Km * (s ^ 2 / 2) := mul_le_mul_of_nonneg_left hσ.2 hK0
      _ = 16 * (r⁻¹ * s) ^ 2 := by rw [hKmdef]; ring
      _ ≤ 29 := by rw [hrs]; norm_num
  -- the constant-speed time-`t` minimizer from `q` to `y`
  set d : ℝ := (riemannianEDistOf (g t) q y).toReal with hddef
  have hd : d < s / 4 := ENNReal.toReal_lt_of_lt_ofReal hy
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  obtain ⟨α, hα, hα0, hα1, hstay, hspeed⟩ :=
    exists_contMDiff_curve_speed_eq_of_isCompact_riemannianClosedBall (g t) q y
      (a := τ / 2) (b := τ) (by linarith only [hτpos]) hy
      (Geometry.Metric.isClosed_riemannianClosedBallOf (g t) q (s / 4)).isCompact
  have hball (σ : ℝ) (hσ : σ ∈ Icc (τ / 2) τ) :
      riemannianEDistOf (g t) q (α σ) < ENNReal.ofReal r :=
    (hstay hσ).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr0).mpr (by linarith only [hs0, hrdef]))
  have hσwin (σ : ℝ) (hσ : σ ∈ Icc (τ / 2) τ) : σ ∈ Icc 0 (s ^ 2 / 2) :=
    ⟨by linarith only [hσ.1, hτpos], by linarith only [hσ.2, hτ2, hhs]⟩
  set Rb : ℝ := 16 * r⁻¹ ^ 2 with hRbdef
  set A : ℝ := Rb + Real.exp 29 * (d ^ 2 / (τ - τ / 2) ^ 2) with hAdef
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
    q α hα hA hbound
  rw [hα0, hα1] at hc
  -- the diagonal value at the pole
  have hqq : riemannianEDistOf (g t) q q < ENNReal.ofReal r := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr0
  have hdg := (terminalDensity_diagonal_lower S hS hflow hg hK hEnt hdiag hT
    (τ := τ / 2) ⟨by linarith only [hτpos], by linarith only [hτpos, hτlt]⟩ q Rb
    (fun ρ hρ => hscal ρ ⟨hρ.1.le, by linarith only [hρ.2, hτpos, hτ2, hhs]⟩ q hqq)).1
  -- the potential bound `f(τ, y) ≤ 6 + e²⁹ / (8 h)`
  set n := Module.finrank ℝ E with hndef
  set F0 := terminalPotential n K q t (τ / 2) q with hF0
  set F1 := terminalPotential n K q t τ y with hF1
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
  have hRbs : Rb * s ^ 2 = 256 / 9 := by rw [hRbdef, hrdef]; field_simp; norm_num
  have h4 : Rb * τ ≤ 128 / 9 := by
    calc Rb * τ ≤ Rb * (h * s ^ 2) := mul_le_mul_of_nonneg_left hτ2 hRb0
      _ = h * (Rb * s ^ 2) := by ring
      _ ≤ 128 / 9 := by rw [hRbs]; nlinarith only [hh.2]
  have h5 : d ^ 2 / τ ≤ 1 / (8 * h) := by
    rw [div_le_iff₀ hτpos]
    have hd2 : d ^ 2 ≤ s ^ 2 / 16 := by nlinarith only [hd, hd0]
    have he : 1 / (8 * h) * (h * s ^ 2 / 2) = s ^ 2 / 16 := by field_simp; ring
    have hm : 1 / (8 * h) * (h * s ^ 2 / 2) ≤ 1 / (8 * h) * τ :=
      mul_le_mul_of_nonneg_left hτ1 (by positivity)
    linarith only [hd2, he, hm]
  have hAτ : A * τ / 4 = Rb * τ / 4 + Real.exp 29 * (d ^ 2 / τ) := by
    rw [hAdef]
    field_simp
    ring
  have hf : F1 ≤ 6 + Real.exp 29 / (8 * h) := by
    have he29 : Real.exp 29 * (d ^ 2 / τ) ≤ Real.exp 29 / (8 * h) := by
      rw [div_eq_mul_one_div (Real.exp 29)]
      exact mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    linarith only [h3, hAτ, h4, he29, hRb0, hτpos]
  -- the kernel value
  have hKeq : X.kernel q t y t' = terminalDensity K q t τ y := by
    simp only [terminalDensity, hτdef, sub_sub_cancel]
    rfl
  have he := congrFun (density_potential n (terminalDensity K q t τ) hτpos
    (fun z => terminalDensity_pos hK htb ⟨hτpos, hτlt.le⟩ q z)) y
  change perelmanDensityPrefactor n τ * Real.exp (-F1) = terminalDensity K q t τ y at he
  rw [hKeq, ← he]
  have hpref : 1 / (16 * Real.pi ^ 2 * h ^ 2 * s ^ 4) ≤ perelmanDensityPrefactor n τ := by
    have hpi := Real.pi_pos
    have hb : 0 < 4 * Real.pi * τ := by positivity
    have hp : perelmanDensityPrefactor n τ = ((4 * Real.pi * τ) ^ 2)⁻¹ := by
      unfold perelmanDensityPrefactor
      rw [hE, show -((4 : ℕ) : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num]
      change (4 * Real.pi * τ) ^ (-((2 : ℕ) : ℝ)) = _
      rw [Real.rpow_neg hb.le, Real.rpow_natCast]
    rw [hp]
    have hle : (4 * Real.pi * τ) ^ 2 ≤ 16 * Real.pi ^ 2 * h ^ 2 * s ^ 4 := by
      have hτ' : 4 * Real.pi * τ ≤ 4 * Real.pi * (h * s ^ 2) :=
        mul_le_mul_of_nonneg_left hτ2 (by positivity)
      calc (4 * Real.pi * τ) ^ 2 ≤ (4 * Real.pi * (h * s ^ 2)) ^ 2 :=
            pow_le_pow_left₀ hb.le hτ' 2
        _ = 16 * Real.pi ^ 2 * h ^ 2 * s ^ 4 := by ring
    rw [one_div]
    exact inv_anti₀ (by positivity) hle
  have hexp : Real.exp (-(6 + Real.exp 29 / (8 * h))) ≤ Real.exp (-F1) :=
    Real.exp_le_exp.mpr (by linarith only [hf])
  have hcs : sliceChartKernelPointwiseLowerConstant h / s ^ 4 =
      1 / (16 * Real.pi ^ 2 * h ^ 2 * s ^ 4) * Real.exp (-(6 + Real.exp 29 / (8 * h))) := by
    unfold sliceChartKernelPointwiseLowerConstant
    ring
  rw [hcs]
  exact mul_le_mul hpref hexp (Real.exp_pos _).le (prefactor_pos n hτpos).le

end RicciFlow.Bamler.Structure
