/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenOscWeighted
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenLocalOscChain
import RicciFlow.Analysis.Sobolev.LocalFourthEnergyMorrey
import RicciFlow.Bamler.Entropy.NashBasepoint

/-! # Two-dimensional Morrey on a fiber ball, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, lines
6954–6975, with `Lem_almost_eucl_slice_loc`.

This file proves the frozen `SplitFiberLocalOscillationStatementGen E n`
(`Prop173FloorSelectionGenOscWeighted`) from two named children
(`splitFiberLocalOscillationGen_of_children`):

* `SplitFiberLocalChartStatementGen` (the fiber chart): at each fiber point `z` within
  intrinsic distance `h/10` of `x`, a plane chart `Φ` of the fiber at scale `ρ h`, with
  two-sided metric bounds, covering the intrinsic `ρ h`-ball of `z` and landing in
  `B^Σ(x, .9h)` (`Lem_almost_eucl_slice_loc`);
* `SplitFiberChartEnergyStatementGen` (the coarea energy localization): for any injective
  plane chart of `Σ ∩ U` with lower metric bound `Q`, the plane integral of `|∇f|⁴ e^{-f}`
  is at most `Q (8π)^{n/2}` times `splitFiberEnergyOnGen` on `U`.

Proved here (the Morrey application): the intrinsic path from `x` to `x'` is cut into
`m = ⌊1/(10ρ)⌋ + 1` hops of path length `< ρ h`, each starting within `h/10` of `x`
(`exists_short_subsetPath_chain_near`). At each hop the chart child gives a chart; the
pulled-back derivative bound (`norm_fderiv_exp_neg_quarter_comp_pow_four_le`) and the energy
child give `∫_{B(0,ρh)} ‖D(e^{-f/4} ∘ Φ)‖⁴ ≤ P² Q (8π)^{n/2} L' / 256`, and the Euclidean
Morrey inequality with `p = 4` (`local_two_dimensional_oscillation_le_of_fourth_energy`)
bounds the hop by `C_M (ρ h)^{1/2} (P² Q (8π)^{n/2} L' / 256)^{1/4}`. Summing the hops gives
`C L'^{1/4} h^{1/2}` with `C = m C_M ρ^{1/2} (P² Q (8π)^{n/2} / 256)^{1/4}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The two children -/

/-- **Child: uniform plane charts of the fiber at scale `h`.** Bamler III,
`Lem_almost_eucl_slice_loc`, in chart form. For an entropy floor `Y` there are `η₀ > 0`, a hop
constant `ρ > 0` and metric constants `P ≥ 0`, `Q > 0` such that for every `η ≤ η₀`, under the
hypotheses of `SplitFiberLocalOscillationStatementGen` (passing data at `η` and scale `h`), at
every point `z` of the fiber `Σ = y(t, ·)⁻¹(a)` within intrinsic distance `h/10` of `x` there
is a map `Φ` from the plane with `Φ 0 = z`, smooth on `B(0, 2ρh)`, injective on `B(0, ρh)`
with `Φ(B(0, ρh)) ⊆ B^Σ(x, .9h)`, whose image contains every fiber point at intrinsic
distance `< ρ h` from `z`, and with `‖e‖² ≤ Q |dΦ e|²_{g(t)}`, `|dΦ e|²_{g(t)} ≤ P ‖e‖²` on
`B(0, ρh)`.

Why true: `Lem_almost_eucl_slice_loc` (`η ≤ η̄(Y)`) makes `B^Σ(x, .9h)` a disk with principal
curvatures `≤ 10⁻³ h⁻¹` and injectivity radius `≥ c(Y) h`; with `r_Rm(x, t) ≥ h` and the
Gauss equation its curvature is `≤ C h⁻²`. Take `Φ = exp^Σ_z ∘ ι` for a linear isometry
`ι : ℝ² → T_zΣ` and `ρ ≤ c(Y)/4` small. Rauch comparison gives `P = 2`, `Q = 2` on
`B(0, 2ρh)`; `exp^Σ_z` is injective below the injectivity radius; a fiber point at intrinsic
distance `d < ρh` is `exp^Σ_z v` with `|v| = d` (Hopf–Rinow on the compact fiber); and
`Φ(B(0, ρh)) ⊆ B^Σ(z, ρh) ⊆ B^Σ(x, h/10 + ρh) ⊆ B^Σ(x, .9h)`.

Size: 1–2.5k lines (the `k`-scalar fiber atlas from DG `regularFiberChartedSpace`, the
general-`n` form of `SliceChartAmbientApproximationStatement`, and the fiber exponential
chart; dimension four: `SliceChart*`, ~5k lines). -/
def SplitFiberLocalChartStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y : ℝ,
  ∃ η₀ ρ P Q : ℝ, 0 < η₀ ∧ 0 < ρ ∧ 0 ≤ P ∧ 0 < Q ∧ ∀ η ∈ Ioc (0 : ℝ) η₀,
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    X.time = 0 → δ ∈ Ioc (0 : ℝ) (1 / 4) → X.kernelStart ≤ splittingStart 0 δ 1 →
    Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    X.almostStatic δ →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ a : Fin (n - 2) → ℝ,
    RegularSplitFiber X y t a →
    ∀ x ∈ splitFiber y t a, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    X.kernelStart ≤ splittingStart t η h →
    splittingStart 0 δ 1 ≤ splittingStart t η h →
    t + h ^ 2 ≤ splittingEnd 0 δ 1 →
    h ≤ (curvatureRadius X.data.S x t).toReal →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η h) t x →
    SplitPassingAtScaleGen X y t x η h →
    ∀ z ∈ splitFiber y t a,
    subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) x z <
      ENNReal.ofReal (h / 10) →
    ∃ Φ : EuclideanSpace ℝ (Fin 2) → X.data.M, Φ 0 = z ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ
        (Metric.ball 0 (2 * (ρ * h))) ∧
      InjOn Φ (Metric.ball 0 (ρ * h)) ∧
      MapsTo Φ (Metric.ball 0 (ρ * h)) (splitFiberIntrinsicBallGen X y t a x (9 * h / 10)) ∧
      (∀ z' ∈ splitFiber y t a,
        subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) z z' <
          ENNReal.ofReal (ρ * h) →
        ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ * h), Φ v = z') ∧
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ * h),
        ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ ^ 2 ≤ Q * (X.data.S.base.metric t).inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)) ∧
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ * h),
        ∀ e : EuclideanSpace ℝ (Fin 2), (X.data.S.base.metric t).inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e) ≤ P * ‖e‖ ^ 2)

/-- **Child: the coarea energy localization through a plane chart.** Bamler III, proof of
`Prop_Slicing`, lines 6942–6975. On a normalized source, at `t ∈ [-2,-1]` and a regular value
`a`, for an open `U` and a map `Φ` from the plane that is smooth and injective on `B(0, R)`,
maps `B(0, R)` into `Σ ∩ U` (`Σ = y(t, ·)⁻¹(a)`) and satisfies `‖e‖² ≤ Q |dΦ e|²_{g(t)}`
there, `∫_{B(0,R)} |∇f|⁴ e^{-f} ∘ Φ ≤ Q (8π)^{n/2} · splitFiberEnergyOnGen(U)`.

Why true: the conjugate kernel density is `(4π|t|)^{-n/2} e^{-f} ≥ (8π)^{-n/2} e^{-f}`
(`kernelPotential`, `|t| ≤ 2`, kernel positivity). Near the compact regular fiber `y(t, ·)` is
a submersion, so the coarea formula with Jacobian `|ω_k|` writes the cube integral in
`splitFiberEnergyOnGen` as `∫_{|b - a|_∞ < ρ} ∫_{Σ_b ∩ U} |∇f|⁴ dν_t/dg dH² db`; the fibers
`Σ_b` converge smoothly to `Σ_a` and `U` is open, so the inner integral is lower
semicontinuous at `a` and the lower density is at least `∫_{Σ ∩ U} |∇f|⁴ dν_t/dg dH²`. By the
area formula for the injective `Φ`, whose area element is `≥ Q⁻¹`,
`∫_{B(0,R)} F ∘ Φ ≤ Q ∫_{Φ(B(0,R))} F dH² ≤ Q ∫_{Σ ∩ U} F dH²` for `F = |∇f|⁴ e^{-f}`.

Size: 600–1200 lines (a `k`-scalar coarea formula on a submersion neighbourhood, the lower
semicontinuity, and the two-dimensional area formula; the scalar and two-scalar cases are in
`RicciFlow/Analysis/Manifold/Coarea`). -/
def SplitFiberChartEnergyStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    X.time = 0 → δ ∈ Ioc (0 : ℝ) (1 / 4) → X.kernelStart ≤ splittingStart 0 δ 1 →
    Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ a : Fin (n - 2) → ℝ,
    RegularSplitFiber X y t a →
    ∀ U : Set X.data.M, IsOpen U →
    ∀ (Φ : EuclideanSpace ℝ (Fin 2) → X.data.M) (R Q : ℝ), 0 < Q →
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ (Metric.ball 0 R) →
      InjOn Φ (Metric.ball 0 R) → MapsTo Φ (Metric.ball 0 R) (splitFiber y t a ∩ U) →
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ ^ 2 ≤ Q * (X.data.S.base.metric t).inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)) →
      ∫⁻ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ENNReal.ofReal
        (normGradSqFun (X.data.S.base.metric t)
          (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) (Φ v) ^ 2 *
          Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint
            (Φ v))) ≤
        ENNReal.ofReal (Q * (8 * Real.pi) ^ ((n : ℝ) / 2)) * splitFiberEnergyOnGen X y t a U

/-! ## Assembly -/

/-- **Two-dimensional Morrey on the fiber ball over its two children.** -/
theorem splitFiberLocalOscillationGen_of_children {n : ℕ}
    (hA : SplitFiberLocalChartStatementGen.{u} E n)
    (hB : SplitFiberChartEnergyStatementGen.{u} E n) :
    SplitFiberLocalOscillationStatementGen.{u} E n := by
  intro hdim hn Y
  obtain ⟨η₀, ρ, P, Q, hη₀, hρ, hP, hQ, hchart⟩ := hA hdim hn Y
  have hc8 : 0 ≤ Q * (8 * Real.pi) ^ ((n : ℝ) / 2) :=
    mul_nonneg hQ.le (Real.rpow_nonneg (by positivity) _)
  set K : ℝ := P ^ 2 / 256 * (Q * (8 * Real.pi) ^ ((n : ℝ) / 2)) with hKdef
  have hK : 0 ≤ K := mul_nonneg (by positivity) hc8
  set m : ℕ := Nat.floor (1 / (10 * ρ)) + 1 with hmdef
  have hCM : 0 ≤ RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant :=
    RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant_nonneg
  refine ⟨η₀, (m : ℝ) * RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant *
    ρ ^ (1 / 2 : ℝ) * K ^ (1 / 4 : ℝ), hη₀,
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCM) (Real.rpow_nonneg hρ.le _))
      (Real.rpow_nonneg hK _), ?_⟩
  intro η hη X δ y htime hδ hks hJ hsplit hst t ht a hreg x hx x' hx' h hh hW1 hW2 hW3 hr
    hN hpass U hUo hUball L' hL' hen hd
  set f : X.data.M → ℝ := kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint
    with hfdef
  -- the potential is smooth at time `t`
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hks4 : X.kernelStart ≤ -4 := by
    have hh' := hks
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh'
    linarith only [hh', hinv]
  have hKer : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    have hh' := X.isKernel
    rwa [htime] at hh'
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f :=
    kernelPotential_contMDiff hKer (show X.kernelStart ≤ t by linarith only [hks4, ht.1])
      (show t < 0 by linarith only [ht.2]) (le_refl (0 : ℝ)) X.data.basepoint
  -- the chain
  have hr0 : 0 < ρ * h := mul_pos hρ hh.1
  set H : ℝ := K * L' with hHdef
  have hH : 0 ≤ H := mul_nonneg hK hL'
  set B : ℝ := RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant *
    (ρ * h) ^ (1 / 2 : ℝ) * H ^ (1 / 4 : ℝ) with hBdef
  have hD : 0 < 1 / (200 * ρ) := one_div_pos.mpr (mul_pos (by norm_num) hρ)
  have hR : 0 < 20 * ρ * h := mul_pos (mul_pos (by norm_num) hρ) hh.1
  have hDR : 1 / (200 * ρ) * (20 * ρ * h) = h / 10 := by
    field_simp
    ring
  have hm : 20 * (1 / (200 * ρ)) < (m : ℝ) := by
    have hd' : 20 * (1 / (200 * ρ)) = 1 / (10 * ρ) := by
      field_simp
      ring
    rw [hd', hmdef]
    push_cast
    exact Nat.lt_floor_add_one _
  obtain ⟨p, hp0, hpm, hpS, hpnear, hhop⟩ := exists_short_subsetPath_chain_near
    (X.data.S.base.metric t) (splitFiber y t a) x x' hD hR (by rw [hDR]; exact hd) m hm
  -- one hop
  have hstep : ∀ k < m,
      |Real.exp (-f (p (k + 1)) / 4) - Real.exp (-f (p k) / 4)| ≤ B := by
    intro k hk
    obtain ⟨Φ, hΦ0, hΦs, hΦi, hΦm, hΦc, hΦl, hΦu⟩ := hchart η hη X δ y htime hδ hks hJ
      hsplit hst t ht a hreg x hx h hh hW1 hW2 hW3 hr hN hpass (p k) (hpS k)
      (by rw [← hDR]; exact hpnear k)
    have hhopk : subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) (p k)
        (p (k + 1)) < ENNReal.ofReal (ρ * h) := by
      have h1 := hhop k hk
      rwa [show 20 * ρ * h / 20 = ρ * h by ring] at h1
    obtain ⟨v, hv, hΦv⟩ := hΦc (p (k + 1)) (hpS (k + 1)) hhopk
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ * h) ⊆
        Metric.ball 0 (2 * (ρ * h)) := Metric.ball_subset_ball (by linarith only [hr0])
    have hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Real.exp (-f (Φ w) / 4))
        (Metric.ball 0 (2 * (ρ * h))) := by
      have hc := (hf.comp_contMDiffOn hΦs).contDiffOn
      exact (hc.neg.div_const 4).exp
    have hpt : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ * h),
        ENNReal.ofReal (‖fderiv ℝ (fun w => Real.exp (-f (Φ w) / 4)) w‖ ^ 4) ≤
          ENNReal.ofReal (P ^ 2 / 256) * ENNReal.ofReal
            (normGradSqFun (X.data.S.base.metric t) f (Φ w) ^ 2 * Real.exp (-f (Φ w))) := by
      intro w hw'
      have hΦw : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ w :=
        (hΦs.contMDiffAt (Metric.isOpen_ball.mem_nhds (hball hw'))).mdifferentiableAt
          (by simp)
      have h1 := norm_fderiv_exp_neg_quarter_comp_pow_four_le (X.data.S.base.metric t) hΦw
        (hf.mdifferentiable (by simp) (Φ w)) hP (hΦu w hw')
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h1
    have hEB := hB hdim hn X δ y htime hδ hks hJ hsplit t ht a hreg U hUo Φ (ρ * h) Q hQ
      (hΦs.mono hball) hΦi (fun w hw' => ⟨(hΦm hw').1, hUball (hΦm hw')⟩) hΦl
    have henergy : (∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ * h),
        ENNReal.ofReal (‖fderiv ℝ (fun w => Real.exp (-f (Φ w) / 4)) w‖ ^ 4)) ≤
          ENNReal.ofReal H := by
      calc (∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ * h),
            ENNReal.ofReal (‖fderiv ℝ (fun w => Real.exp (-f (Φ w) / 4)) w‖ ^ 4))
          ≤ ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ * h),
              ENNReal.ofReal (P ^ 2 / 256) * ENNReal.ofReal
                (normGradSqFun (X.data.S.base.metric t) f (Φ w) ^ 2 * Real.exp (-f (Φ w))) :=
            setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
        _ = ENNReal.ofReal (P ^ 2 / 256) *
            ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ * h), ENNReal.ofReal
              (normGradSqFun (X.data.S.base.metric t) f (Φ w) ^ 2 * Real.exp (-f (Φ w))) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (P ^ 2 / 256) *
            (ENNReal.ofReal (Q * (8 * Real.pi) ^ ((n : ℝ) / 2)) * ENNReal.ofReal L') := by
            gcongr
            exact hEB.trans (by gcongr)
        _ = ENNReal.ofReal H := by
            rw [← ENNReal.ofReal_mul hc8, ← ENNReal.ofReal_mul (by positivity), hHdef, hKdef]
            congr 1
            ring
    have hmor := RicciFlow.Analysis.Sobolev.local_two_dimensional_oscillation_le_of_fourth_energy
      (0 : EuclideanSpace ℝ (Fin 2)) hr0 hw hH henergy (Metric.mem_ball_self hr0) hv
    simp only [hΦ0, hΦv] at hmor
    rw [abs_sub_comm]
    exact hmor
  -- summing the hops
  have hsum : ∀ k ≤ m, |Real.exp (-f (p k) / 4) - Real.exp (-f x / 4)| ≤ (k : ℝ) * B := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [hp0, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
    | succ k ih =>
      intro hk
      have hkm : k < m := Nat.lt_of_succ_le hk
      calc |Real.exp (-f (p (k + 1)) / 4) - Real.exp (-f x / 4)|
          ≤ |Real.exp (-f (p (k + 1)) / 4) - Real.exp (-f (p k) / 4)| +
            |Real.exp (-f (p k) / 4) - Real.exp (-f x / 4)| := abs_sub_le _ _ _
        _ ≤ B + (k : ℝ) * B := add_le_add (hstep k hkm) (ih hkm.le)
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring
  have he := hsum m le_rfl
  rw [hpm] at he
  calc |Real.exp (-f x / 4) - Real.exp (-f x' / 4)|
      = |Real.exp (-f x' / 4) - Real.exp (-f x / 4)| := abs_sub_comm _ _
    _ ≤ (m : ℝ) * B := he
    _ = (m : ℝ) * RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant *
          ρ ^ (1 / 2 : ℝ) * K ^ (1 / 4 : ℝ) * L' ^ (1 / 4 : ℝ) * h ^ (1 / 2 : ℝ) := by
        rw [hBdef, hHdef, Real.mul_rpow hρ.le hh.1.le, Real.mul_rpow hK hL']
        ring

end RicciFlow.Bamler.Structure
