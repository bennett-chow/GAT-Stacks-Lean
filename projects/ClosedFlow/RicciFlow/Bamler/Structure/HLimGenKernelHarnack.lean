/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenChartArea
import RicciFlow.Bamler.Structure.HLimGenKernelFloor
import RicciFlow.Bamler.Structure.HLimGenFlatWindowLocalGeometry

/-! # hLim general-`n` port, row 9: the local Harnack bound on the flat window, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7104–7121). Plan `the project notes`, §2 row 9.

`centredChartKernelHarnackGen n` proves `CentredChartKernelHarnackStatementGen E n` outright.
The proof is the n=4 proof `centredChartKernelHarnack` (Perelman's differential Harnack
inequality along chart curves, `terminalPotential_curve_bound`, and the diagonal bound
`terminalDensity_diagonal_lower`), with the dimension entering honestly in three constants:

* **scalar curvature.** `R² / n ≤ |Ric|² ≤ 1` gives `R ≤ n` (for `n = 4`: `R ≤ 2`); the row
  lemma `kernel_chart_lower_of_rowGen` takes a general bound `R ≤ Λ`, `Λ ≥ 0`, and the
  diagonal bound then gives `f(τ₀, χ 0) ≤ Λ τ₀ / 3`, so `f(τ₁, χ x) ≤ 2Λ + 2 (π/η)² ρ²`;
* **Gaussian normalisation.** `(4π τ₁)^{-n/2} ≥ 2^{-n/2}` since `4π τ₁ ≤ π/2 ≤ 2` (for
  `n = 4` the proof used `(4π τ₁)^{-2} ≥ 1/10`); the floor is
  `c₀ = 2^{-n/2} e^{-(2Λ + 2 (π/η)² ρ²)}` (`kernelHarnackRowConstantGen`);
* **chart mass.** The reverse area inequality `lintegral_le_image_of_le_pullbackGen` with
  `χᵢ^* g ≥ δ/2` gives `(1/2)^{n/2} ∫_{B(0,1)} K ≤ 1`, so `c = c₀ (1/2)^{n/2}` works.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer, limit-flow or `hBoot` input is used. The n=4
files are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

set_option hygiene false in
/-- The model space `ℝⁿ` (local notation; `n` is the ambient variable). -/
local notation "En" => EuclideanSpace ℝ (Fin n)

universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The pointwise floor on one row -/

/-- The floor `c₀(n, Λ, η, ρ) = 2^{-n/2} e^{-(2Λ + 2 (π/η)² ρ²)}`. -/
def kernelHarnackRowConstantGen (n : ℕ) (Λ η ρ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℝ) / 2) * Real.exp (-(2 * Λ + 2 * (Real.pi / η) ^ 2 * ρ ^ 2))

theorem kernelHarnackRowConstantGen_pos (n : ℕ) (Λ η ρ : ℝ) :
    0 < kernelHarnackRowConstantGen n Λ η ρ := by
  unfold kernelHarnackRowConstantGen
  positivity

/-- **Pointwise kernel floor on one row, in dimension `n`** (Perelman's Harnack inequality
along a chart curve; general-`n` sibling of `kernel_chart_lower_of_row`). With the rows regular
on `[T - 1, T + 1]`, `R ≤ Λ` (`Λ ≥ 0`) and `χ^* g ≤ 2 δ` on `B̄(0, ρ)` for times in
`[T - 1/8, T]`, the kernel based at `(χ 0, T)` is at least `c₀(n, Λ, η, ρ)` at `(χ x, T + σ)`
for `σ ∈ [-1/8, -η]` and `|x| ≤ ρ`. -/
theorem kernel_chart_lower_of_rowGen {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 0 < n)
    (X : ClosedUnitRicciSource.{u} E) {T : ℝ}
    (hreg : Icc (T - 1) (T + 1) ⊆ X.domain.regular) (hks : X.kernelStart ≤ T - 1)
    (htime : T + 1 ≤ X.time) {U : Set En} {χ : En → X.data.M} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, En) 𝓘(ℝ, E) ∞ χ U) {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hρU : closedBall (0 : En) ρ ⊆ U)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hscal : ∀ s ∈ Icc (T - 1 / 8) T, ∀ z ∈ closedBall (0 : En) ρ,
      X.data.S.scalar s (χ z) ≤ Λ)
    (hup : ∀ s ∈ Icc (T - 1 / 8) T, ∀ z ∈ closedBall (0 : En) ρ, ∀ v : En,
      (X.data.S.base.metric s).inner (χ z) (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ z v)
        (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ z v) ≤ 2 * ‖v‖ ^ 2)
    {σ : ℝ} (hσ : σ ∈ Icc (-1 / 8 : ℝ) (-η)) {x : En} (hx : x ∈ closedBall (0 : En) ρ) :
    kernelHarnackRowConstantGen n Λ η ρ ≤ X.kernel (χ 0) T (χ x) (T + σ) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hS : IsSolutionOn X.data.S := X.data.isSolution
  have hgT := hS.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (T - 1 / 2) (T + 1) X.kernel :=
    X.isKernel.restrict_of_collar hgT hks (by linarith) (by linarith) htime
  have hreg2 : Icc (T - 1 / 2) (T + 1) ⊆ X.domain.regular :=
    fun s hs => hreg ⟨by linarith [hs.1], hs.2⟩
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (T - 1 / 2) (T + 1) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular hreg2
  have hflow : Ioo (T - 1 / 2) (T + 1) ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg2
  have hEnt := hK.weightedTerminalEntropyLaw hg
  have hdiag := hK.diagonalBoundaryLaw hg
  have hT : T ∈ Ioc (T - 1 / 2) (T + 1) := ⟨by linarith, by linarith⟩
  set τ₁ : ℝ := -σ with hτ₁
  set τ₀ : ℝ := η / 2 with hτ₀
  have hτ₁η : η ≤ τ₁ := by linarith [hσ.2]
  have hτ₁8 : τ₁ ≤ 1 / 8 := by linarith [hσ.1]
  have hτ₀0 : 0 < τ₀ := by positivity
  have hτ01 : τ₀ < τ₁ := by linarith
  have hτ₁0 : 0 < τ₁ := by linarith
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := exists_chart_sinSq_curveGen hU hχ hρU hx hτ01
  set A : ℝ := Λ + 2 * (Real.pi / η) ^ 2 * ρ ^ 2 with hA
  have hA0 : 0 ≤ A := add_nonneg hΛ (by positivity)
  have hbound : ∀ s ∈ Icc τ₀ τ₁, X.data.S.scalar (T - s) (γ s) +
      (X.data.S.base.metric (T - s)).inner (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1) ≤ A := by
    intro s hs
    obtain ⟨z, hz, c, hc, hγz, hγd'⟩ := hγd s
    have hsw : T - s ∈ Icc (T - 1 / 8) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hγd', hγz]
    have h1 := hscal (T - s) hsw z hz
    have h2 := hup (T - s) hsw z hz (c • x)
    have hc' : |c| ≤ Real.pi / η :=
      hc.trans (div_le_div_of_nonneg_left Real.pi_pos.le hη (by linarith))
    have h3 : c ^ 2 ≤ (Real.pi / η) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg c) hc' 2
    have h4 : ‖x‖ ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
    have hcx : ‖c • x‖ ^ 2 ≤ (Real.pi / η) ^ 2 * ρ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    rw [hA]
    linarith
  have hc := terminalPotential_curve_bound X.data.S hS hflow hg hK hEnt hT hτ₀0 hτ01.le
    (by linarith) (χ 0) γ hγ hA0 hbound
  rw [hγ0, hγ1] at hc
  have hdg := (terminalDensity_diagonal_lower X.data.S hS hflow hg hK hEnt hdiag hT
    (τ := τ₀) ⟨hτ₀0, by linarith⟩ (χ 0) Λ
    (fun r hr => hscal (T - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ 0
      (mem_closedBall_self hρ))).1
  set nE := Module.finrank ℝ E with hndef
  set F0 := terminalPotential nE X.kernel (χ 0) T τ₀ (χ 0) with hF0
  set F1 := terminalPotential nE X.kernel (χ 0) T τ₁ (χ x) with hF1
  have hsq : Real.sqrt τ₀ ≤ Real.sqrt τ₁ := Real.sqrt_le_sqrt hτ01.le
  have hs1 : 0 < Real.sqrt τ₁ := Real.sqrt_pos.mpr hτ₁0
  have hΛτ : Λ * τ₀ / 3 ≤ Λ := by nlinarith [mul_nonneg hΛ (show 0 ≤ 3 - τ₀ by linarith)]
  have k1 : Real.sqrt τ₀ * F0 ≤ Real.sqrt τ₁ * Λ := by
    calc Real.sqrt τ₀ * F0 ≤ Real.sqrt τ₀ * (Λ * τ₀ / 3) :=
          mul_le_mul_of_nonneg_left hdg (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt τ₁ * (Λ * τ₀ / 3) :=
          mul_le_mul_of_nonneg_right hsq (by have := mul_nonneg hΛ hτ₀0.le; linarith)
      _ ≤ Real.sqrt τ₁ * Λ := mul_le_mul_of_nonneg_left hΛτ hs1.le
  have k2 : A / 2 * Real.sqrt τ₁ * (τ₁ - τ₀) ≤ Real.sqrt τ₁ * A := by
    have : A * ((τ₁ - τ₀) / 2) ≤ A := mul_le_of_le_one_right hA0 (by linarith)
    calc A / 2 * Real.sqrt τ₁ * (τ₁ - τ₀) = Real.sqrt τ₁ * (A * ((τ₁ - τ₀) / 2)) := by ring
      _ ≤ Real.sqrt τ₁ * A := mul_le_mul_of_nonneg_left this hs1.le
  have k3 : Real.sqrt τ₁ * F1 ≤ Real.sqrt τ₁ * (Λ + A) := by linarith
  have hF : F1 ≤ Λ + A := le_of_mul_le_mul_left k3 hs1
  have hKeq : X.kernel (χ 0) T (χ x) (T + σ) = terminalDensity X.kernel (χ 0) T τ₁ (χ x) := by
    rw [show T + σ = T - τ₁ by rw [hτ₁]; ring]
    rfl
  have he := congrFun (density_potential nE (terminalDensity X.kernel (χ 0) T τ₁) hτ₁0
    (fun z => terminalDensity_pos hK hT.2 ⟨hτ₁0, by linarith⟩ (χ 0) z)) (χ x)
  change perelmanDensityPrefactor nE τ₁ * Real.exp (-F1) =
    terminalDensity X.kernel (χ 0) T τ₁ (χ x) at he
  rw [hKeq, ← he]
  have hpref : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ perelmanDensityPrefactor nE τ₁ := by
    have hpi := Real.pi_pos
    have hb : 0 < 4 * Real.pi * τ₁ := by positivity
    have hpt : Real.pi * τ₁ ≤ 4 * (1 / 8) :=
      mul_le_mul Real.pi_le_four hτ₁8 hτ₁0.le (by norm_num)
    have h2 : 4 * Real.pi * τ₁ ≤ 2 := by linarith
    have hz : -(n : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    unfold perelmanDensityPrefactor
    rw [hdim]
    exact Real.rpow_le_rpow_of_nonpos hb h2 hz
  have hexp : Real.exp (-(2 * Λ + 2 * (Real.pi / η) ^ 2 * ρ ^ 2)) ≤ Real.exp (-F1) :=
    Real.exp_le_exp.mpr (by rw [hA] at hF; linarith)
  unfold kernelHarnackRowConstantGen
  exact mul_le_mul hpref hexp (Real.exp_pos _).le (prefactor_pos nE hτ₁0).le

/-! ## The assembly -/

/-- **The local Harnack bound for the kernel column on the flat window, in dimension `n`**,
proved, with `c = 2^{-n/2} e^{-(2n + 2 (π/η)² ρ²)} (1/2)^{n/2}`, `ρ = max R 1`. -/
theorem centredChartKernelHarnackGen (n : ℕ) :
    CentredChartKernelHarnackStatementGen.{u} E n := by
  intro hdim hn X T p hreg hks htime U χ hch hflat η R θ hθ hθη
  have hη : 0 < η := hθ.trans hθη
  by_cases hη8 : η ≤ 1 / 8
  swap
  · refine ⟨1, one_pos, Eventually.of_forall fun i σ hσ x _ => ?_⟩
    exfalso
    linarith [hσ.1, hσ.2, not_le.mp hη8]
  set ρ : ℝ := max R 1 with hρdef
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ0 : 0 ≤ ρ := by linarith
  set c₀ : ℝ := kernelHarnackRowConstantGen n n η ρ with hc₀def
  have hc0 : 0 < c₀ := kernelHarnackRowConstantGen_pos n n η ρ
  set L : ℝ := (1 / 2 : ℝ) ^ ((n : ℝ) / 2) with hLdef
  have hL : 0 < L := by positivity
  refine ⟨c₀ * L, mul_pos hc0 hL, ?_⟩
  have hgeo := centredFlatWindowLocalGeometryGen n hdim X T p U χ hreg hch hflat ρ
  have hsl := hflat.uniform_slice hreg hch (by norm_num) (by norm_num)
    (isCompact_closedBall (0 : En) ρ) 0 (by norm_num : (0 : ℝ) < 1 / 5)
  filter_upwards [hgeo, hsl] with i hgi hsi σ hσ x hx
  obtain ⟨hKU, hsl⟩ := hsi
  have hp0 : χ i 0 = p i := (hch.1 i).2.2
  have hC0' : ∀ s ∈ Icc (T i + -1 / 8) (T i + 1 / 8), ∀ z ∈ closedBall (0 : En) ρ,
      ∀ u : En, ‖u‖ ≤ 1 →
        |pullbackMetricCoefficients ((X i).data.S.base.metric s) (χ i) z u u - ‖u‖ ^ 2| ≤
          1 / 5 := by
    intro s hs z hz u hu
    have h := hsl s hs z hz u u hu hu
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, real_inner_self_eq_norm_sq] at h
    rw [pullbackMetricCoefficients_apply]
    exact h
  have hlow : ∀ s ∈ Icc (T i + -1 / 8) (T i + 1 / 8), ∀ z ∈ closedBall (0 : En) ρ,
      ∀ v : En, 1 / 2 * ‖v‖ ^ 2 ≤
        pullbackMetricCoefficients ((X i).data.S.base.metric s) (χ i) z v v := by
    intro s hs z hz v
    refine le_bilin_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0' s hs z hz u hu.le)).1
    rw [hu] at h
    linarith
  have hupw : ∀ s ∈ Icc (T i + -1 / 8) (T i + 1 / 8), ∀ z ∈ closedBall (0 : En) ρ,
      ∀ v : En, pullbackMetricCoefficients ((X i).data.S.base.metric s) (χ i) z v v ≤
        6 / 5 * ‖v‖ ^ 2 := by
    intro s hs z hz v
    refine RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0' s hs z hz u hu)).2
    have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
    linarith
  -- curvature and metric bounds on `[Tᵢ - 1/8, Tᵢ]`
  have hscal : ∀ s ∈ Icc (T i - 1 / 8) (T i), ∀ z ∈ closedBall (0 : En) ρ,
      (X i).data.S.scalar s (χ i z) ≤ n := by
    intro s hs z hz
    have hR := (hgi z hz).2 (T i) ⟨by linarith, by linarith⟩ s ⟨hs.1, by linarith [hs.2]⟩
      (χ i z) (by rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    have htr := scalar_sq_div_finrank_le_ricciNormSq (X i).data.S s (χ i z)
    simp only [SolutionOn.ricci, SolutionOn.ricciAt, SolutionFamily.ricci_apply,
      SolutionOn.family_metric] at htr hR
    rw [hdim] at htr
    set N := normSq0S ((X i).data.S.base.metric s) (χ i z) 2
      ((X i).data.S.base.ricciAt s (χ i z)) with hN
    have hN1 : N ≤ 1 := by
      by_cases hN0 : 0 ≤ N
      · have := Real.sq_sqrt hN0
        nlinarith [Real.sqrt_nonneg N]
      · linarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hsq : (X i).data.S.scalar s (χ i z) ^ 2 ≤ n := by
      have h := mul_le_mul_of_nonneg_left (htr.trans hN1) (by linarith : (0 : ℝ) ≤ n)
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt (by linarith)), one_mul,
        mul_one] at h
    by_contra hc
    rw [not_le] at hc
    have h0 : (0 : ℝ) ≤ n := by linarith
    have hlt := mul_lt_mul'' hc hc h0 h0
    nlinarith
  have hup : ∀ s ∈ Icc (T i - 1 / 8) (T i), ∀ z ∈ closedBall (0 : En) ρ, ∀ v : En,
      ((X i).data.S.base.metric s).inner (χ i z) (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) (χ i) z v)
        (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) (χ i) z v) ≤ 2 * ‖v‖ ^ 2 := by
    intro s hs z hz v
    rw [← pullbackMetricCoefficients_apply]
    have := hupw s ⟨by linarith [hs.1], by linarith [hs.2]⟩ z hz v
    nlinarith [sq_nonneg ‖v‖]
  -- the pointwise floor
  have hlower := kernel_chart_lower_of_rowGen hdim (by omega) (X i) (hreg i) (hks i)
    (htime i) (hch.1 i).1 (hch.2.2 i).1 hρ0 hη hKU (Nat.cast_nonneg n) hscal hup hσ
    (closedBall_subset_closedBall (le_max_left R 1) hx)
  rw [hp0] at hlower
  -- the chart mass at time `Tᵢ - θ`
  set s : ℝ := T i - θ with hsdef
  have hθ8 : θ < 1 / 8 := by linarith
  have hs : s ∈ Icc (T i + -1 / 8) (T i + 1 / 8) := ⟨by linarith, by linarith⟩
  have hsT : s < T i := by linarith
  have hks' : (X i).kernelStart ≤ s := by linarith [hks i]
  have htT : T i ≤ (X i).time := by linarith [htime i]
  have h1ρ : closedBall (0 : En) 1 ⊆ closedBall (0 : En) ρ := closedBall_subset_closedBall hρ1
  have hKc : Continuous fun y => (X i).kernel (p i) (T i) y s :=
    ((X i).isKernel.smooth.contMDiff_spatial hks' hsT htT).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hKpos : ∀ y, 0 < (X i).kernel (p i) (T i) y s :=
    fun y => (X i).isKernel.positive s (T i) hks' hsT htT (p i) y
  have hχc : ContinuousOn (χ i) (closedBall (0 : En) 1) :=
    (hch.2.2 i).1.continuousOn.mono (h1ρ.trans hKU)
  have hint : IntegrableOn (fun z => (X i).kernel (p i) (T i) (χ i z) s) (ball (0 : En) 1) :=
    ((hKc.comp_continuousOn hχc).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have : IsFiniteMeasure (sliceVolume (X i).data.S.base.metric s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hintM : Integrable (fun y => (X i).kernel (p i) (T i) y s)
      (sliceVolume (X i).data.S.base.metric s) :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass := (X i).isKernel.mass s (T i) hks' hsT htT (p i)
  have hball : ball (0 : En) 1 ⊆ U i := ball_subset_closedBall.trans (h1ρ.trans hKU)
  have hrev := lintegral_le_image_of_le_pullbackGen hdim ((X i).data.S.base.metric s)
    (hch.1 i).1 measurableSet_ball hball ((hch.2.2 i).1.of_le (by exact_mod_cast le_top))
    ((hch.2.2 i).2.1.mono hball) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun z hz v => by
      rw [← pullbackMetricCoefficients_apply]
      exact hlow s hs z (h1ρ (ball_subset_closedBall hz)) v)
    (φ := fun y => ENNReal.ofReal ((X i).kernel (p i) (T i) y s))
    hKc.measurable.ennreal_ofReal
  have htot : ∫⁻ y in χ i '' ball (0 : En) 1, ENNReal.ofReal ((X i).kernel (p i) (T i) y s)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X i).data.M ((X i).data.S.base.metric s) ≤
      ENNReal.ofReal 1 := by
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    rw [← hmass]
    exact (ofReal_integral_eq_lintegral_ofReal hintM
      (ae_of_all _ fun y => (hKpos y).le)).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => (hKpos (χ i z)).le), ← ENNReal.ofReal_mul hL.le] at hrev
  have hfin := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hrev.trans htot)
  calc c₀ * L * ∫ z in ball (0 : En) 1, (X i).kernel (p i) (T i) (χ i z) s
      = c₀ * (L * ∫ z in ball (0 : En) 1, (X i).kernel (p i) (T i) (χ i z) s) := by ring
    _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hfin hc0.le
    _ = c₀ := mul_one _
    _ ≤ _ := hlower

end RicciFlow.Bamler.Structure
