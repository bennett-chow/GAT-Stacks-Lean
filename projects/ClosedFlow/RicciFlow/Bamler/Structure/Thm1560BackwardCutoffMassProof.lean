/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560BackwardNonSurvivorProof

/-! # The cutoff mass bound of Claim 15.65, over three named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65 (l.5553–5566), with
Lemma 15.12 (`{f ≤ F} ⊂ P*(x_∞; A, t₂)`) and Lemma 15.27(a) (`Lem_eta_r_on_RR`, l.4952). This
file proves `Thm1560BackwardCutoffMassStatement` (`Thm1560BackwardNonSurvivorProof.lean`) over
three new named children.

## The children

* `Thm1560SlabKernelBoundStatement` (Bamler's heat kernel upper bound on the limit): for fixed
  `z ∈ ℛ` and `t₂ < 𝔱(z)`, `K(z; ·)` is bounded on `ℛ_{[t₁, t₂]}`.
* `Thm1560KernelSuperlevelPStarStatement` (Lemma 15.12 on the limit): the superlevel sets
  `{K(z; ·) ≥ e^{-L}} ∩ ℛ_{[t₁, t₂]}` lie in one `P*(x₀; A, -Tm)`, `𝔱(x₀) = 0`.
* `Thm1560CutoffTransportStatement` (the worldline/Fubini step): the mass of the cutoff mass set
  is at most `Kmax · C₀ / r²` times `∫_{t₁}^{t₂} |{e^{-(L+1)} < K, 0 < η_r < 1} ∩ ℛ_t| dt`.

## The proof

`∂_𝔱 η_r ≠ 0` only on `{0 < η_r < 1} ⊆ {r ≤ Rad < 2r} ∩ ℛ_{<0}` ((b1), (b2)), and the open
superlevel `{K > e^{-(L+1)}}` lies in `P*` (child (B) at level `L + 1`). So the integrand of the
transport child lies in the set of (a) at radius `2r`, and (a) with `ε = 1/2` gives the bound
`Kmax C₀ r^{-2} Cv (2r)^{Δ - 1/2} ≤ C √r` for `2r ≤ r̄` (`Δ ≥ 3`, real analysis
`rpow_two_mul_div_sq_le`). For `r̄/2 ≤ r < 1` use `ν ≤ 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The real analysis -/

/-- **The power count**: `(2r)^{Δ - 1/2} / r² ≤ 2^Δ √r` for `0 < r < 1`, `Δ ≥ 3`. -/
theorem rpow_two_mul_div_sq_le {r Δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hΔ : 3 ≤ Δ) :
    (2 * r) ^ (Δ - 1 / 2) / r ^ 2 ≤ 2 ^ Δ * Real.sqrt r := by
  have h2 : (2 * r) ^ (Δ - 1 / 2) = 2 ^ (Δ - 1 / 2) * r ^ (Δ - 1 / 2) :=
    Real.mul_rpow (by norm_num) hr.le
  have hsplit : r ^ (Δ - 1 / 2) = r ^ (Δ - 5 / 2) * r ^ 2 := by
    rw [show Δ - 1 / 2 = (Δ - 5 / 2) + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast hr.ne']
  have hle : r ^ (Δ - 5 / 2) ≤ Real.sqrt r := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  have h2le : (2 : ℝ) ^ (Δ - 1 / 2) ≤ 2 ^ Δ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hr2 : 0 < r ^ 2 := by positivity
  rw [h2, hsplit, mul_div_assoc, mul_div_assoc, div_self hr2.ne', mul_one]
  exact mul_le_mul h2le hle (by positivity) (by positivity)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The support of the time derivative of the cutoff -/

/-- **The support set of the cutoff argument** at times `[t₁, t₂]`: the points of `ℛ` with
`K(z; x) > e^{-(L+1)}` and `0 < η_r(x) < 1`. Off it, `∂_𝔱 η_r = 0` (`η_r ∈ [0, 1]` is extremal),
and it is open in each slice (`K`, `η_r` continuous on `ℛ`). -/
def thm1560CutoffSupport {I : Set ℝ} (F : MetricFlow.{u} I) (z : F.regularPart) (t₁ t₂ : ℝ)
    (η : ℝ → F.regularPart → ℝ) (L : ℕ) (r : ℝ) : Set F.regularPart :=
  {x | t₁ ≤ ((x : F.SpaceTime).time : ℝ) ∧ ((x : F.SpaceTime).time : ℝ) ≤ t₂ ∧
    Real.exp (-((L : ℝ) + 1)) < F.regularPartHeatKernel z x ∧ 0 < η r x ∧ η r x < 1}

/-! ## The children -/

variable (E) in
/-- **Child (A): the heat kernel upper bound on a slab** (Bamler III, `Lem_limit_HK_bound`(a),
from Bamler I, Theorem 7.1, passed to the limit). For an `𝔽`-limit `R` of limit rows,
`z ∈ ℛ` and `t₂ < 𝔱(z)`, `K(z; ·)` is bounded on `ℛ_{[t₁, t₂]}`.

*Why true.* `K(z; x) ≤ C(Y) (𝔱(z) - 𝔱(x))^{-n/2} ≤ C(Y) (𝔱(z) - t₂)^{-n/2}` (the Nash entropy
lower bound `-Y` survives in the limit, and `K` on `ℛ` is the limit of the smooth kernels). -/
def Thm1560SlabKernelBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z : R.flow.regularPart) (t₁ t₂ : ℝ), t₂ < ((z : R.flow.SpaceTime).time : ℝ) →
        ∃ Kmax : ℝ, ∀ x : R.flow.regularPart, t₁ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
          ((x : R.flow.SpaceTime).time : ℝ) ≤ t₂ → R.flow.regularPartHeatKernel z x ≤ Kmax

variable (E) in
/-- **Child (B): superlevel sets of the kernel lie in a `P*`-neighbourhood** (Bamler III,
Lemma 15.12 with `Lem_eta_r_on_RR`, used at l.5555–5557: `{f ≤ F} ⊂ P*(x_∞; A, t₂)`). For an
`𝔽`-limit `R` of limit rows, `z ∈ ℛ`, `t₁ ≤ t₂ < 𝔱(z)` and `L ∈ ℕ`, there are a point `x₀` at
time `0` and `A, Tm` with `{x ∈ ℛ_{[t₁, t₂]} : K(z; x) ≥ e^{-L}} ⊆ P*(x₀; A, -Tm)`.

*Why true.* `x₀` is the point of the singleton slice at time `0` (slices are nonempty, since `R`
carries a conjugate heat flow). Take `Tm ≥ -t₁`. By the Gaussian upper bound, `K(z; x) ≥ e^{-L}`
puts `x` at `d_t`-distance `≤ D(L)` from an `H_n`-center of `z` at time `t`; then
`d_{W₁}(ν_{x;s}, ν_{z;s}) ≤ d_{W₁}(δ_x, ν_{z;t}) ≤ D'(L)` at the base time `s = -Tm`, and
`d_{W₁}(ν_{x₀;s}, ν_{z;s}) < ∞` (finite variance, `H_n`-concentration), so a large `A` works. -/
def Thm1560KernelSuperlevelPStarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z : R.flow.regularPart) (t₁ t₂ : ℝ), t₁ ≤ t₂ → t₂ < ((z : R.flow.SpaceTime).time : ℝ) →
        ∀ L : ℕ, ∃ (x₀ : R.flow.SpaceTime) (_ : (x₀.time : ℝ) = 0) (A Tm : ℝ≥0)
          (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times),
          ∀ x : R.flow.regularPart, t₁ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
            ((x : R.flow.SpaceTime).time : ℝ) ≤ t₂ →
            Real.exp (-(L : ℝ)) ≤ R.flow.regularPartHeatKernel z x →
            (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase

variable (E) in
/-- **Child (C): the worldline/Fubini step** (Bamler III, proof of Claim 15.65, l.5559–5566).
In the setting of `Thm1560BackwardCutoffMassStatement`, if `K(z; ·) ≤ Kmax` on `ℛ_{[t₁, t₂]}`,
`t₁ = s' - τ`, `t₂ = 𝔱(z) - τ`, then for `r > 0`
`ν_{z;t₂}(mass set) ≤ Kmax (C₀ / r²) ∫_{t₁}^{t₂} |{e^{-(L+1)} < K, 0 < η_r < 1} ∩ ℛ_t| dt`.

*Why true.* `ν_{z;t₂} = K(z; ·) dg_{t₂}` on `ℛ_{t₂}` (`comap_kernel_eq_withDensity_…`). For `y`
in the mass set, the maximal backward worldline `γ_y` of `y` has domain bounded below by
`t₁ > a` (`y` does not survive until `t₁`), so `η_r ∘ γ_y = 0` near its start ((b6)) and
`1 = η_r(y) ≤ ∫ |∂_𝔱 η_r|(γ_y(t)) dt`, the integrand vanishing unless `0 < η_r(γ_y t) < 1`
(an interior extremum of `η_r ∈ [0, 1]`) and bounded by `C₀/r²` ((b3)). `K(z; γ_y t) = K(z; y)`
(`Thm1560KernelIdentity`), so `γ_y(t)` lies in the support set. By Tonelli, and since for each
`t` the map `y ↦ γ_y(t)` is injective and volume preserving (`Ric = 0`, `Thm1560RicciFlatOn`;
flow boxes as in `thm1560SurvivorTransport`) with image in the support set, which is open in
`ℛ_t`, the mass is at most `Kmax (C₀/r²) ∫_{t₁}^{t₂} |support ∩ ℛ_t| dt`. -/
def Thm1560CutoffTransportStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  Lem1527Statement.{u, u} n Δ → CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → Thm1560KernelIdentity R.flow a →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η →
        ∀ (z : R.flow.regularPart) (τ s' : ℝ) (hτ : 0 < τ),
        s' ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z →
        a < ((z : R.flow.SpaceTime).time : ℝ) - τ → a < s' - τ →
        ((z : R.flow.SpaceTime).time : ℝ) < 0 → s' < 0 →
        s' ≤ ((z : R.flow.SpaceTime).time : ℝ) →
        ∀ hs : ((z : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times, ∀ (L : ℕ) (r : ℝ), 0 < r →
        ∀ Kmax : ℝ, (∀ x : R.flow.regularPart, s' - τ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
            ((x : R.flow.SpaceTime).time : ℝ) ≤ ((z : R.flow.SpaceTime).time : ℝ) - τ →
            R.flow.regularPartHeatKernel z x ≤ Kmax) →
          thm1560NashMeasure R.flow z hτ hs
              (thm1560CutoffMassSet R.flow hI hIn hcompat z τ s' hs η L r) ≤
            ENNReal.ofReal (Kmax * (C₀ / r ^ 2)) *
              ∫⁻ t in Icc (s' - τ) (((z : R.flow.SpaceTime).time : ℝ) - τ),
                (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
                  (thm1560CutoffSupport R.flow z (s' - τ) (((z : R.flow.SpaceTime).time : ℝ) - τ)
                    η L r)

/-! ## The headline -/

/-- **The cutoff mass bound (`Thm1560BackwardCutoffMassStatement`), over children (A)–(C).** -/
theorem thm1560BackwardCutoffMass {n Δ : ℕ}
    (hA : Thm1560SlabKernelBoundStatement.{u} E)
    (hB : Thm1560KernelSuperlevelPStarStatement.{u} E)
    (hC : Thm1560CutoffTransportStatement.{u} E n Δ) :
    Thm1560BackwardCutoffMassStatement.{u} E n Δ := by
  intro _ hn _ hL hCS h3 Y Z hlim hRE φ R C hZ a M hlt hSet hRic hK hI hIn hcompat C₀ Rad η hcd
    z τ s' hτ hsz hza hsa hz0 hs0 hle hs L
  have hI0 : R.times = Iic 0 := hZ.2.1
  have ht₂z : ((z : R.flow.SpaceTime).time : ℝ) - τ < ((z : R.flow.SpaceTime).time : ℝ) := by
    linarith
  have ht12 : s' - τ ≤ ((z : R.flow.SpaceTime).time : ℝ) - τ := by linarith
  have ht20 : ((z : R.flow.SpaceTime).time : ℝ) - τ < 0 := by linarith
  -- child (A): the kernel bound, made nonnegative
  obtain ⟨Kmax, hKmax⟩ := hA Y Z hlim φ R C hZ z (s' - τ) _ ht₂z
  obtain ⟨Kp, hKp0, hKp⟩ : ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ x : R.flow.regularPart,
      s' - τ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
      ((x : R.flow.SpaceTime).time : ℝ) ≤ ((z : R.flow.SpaceTime).time : ℝ) - τ →
      R.flow.regularPartHeatKernel z x ≤ Kp :=
    ⟨max Kmax 0, le_max_right _ _, fun x h1 h2 => (hKmax x h1 h2).trans (le_max_left _ _)⟩
  -- child (B) at level `L + 1`, and (a) with `ε = 1/2`
  obtain ⟨x₀, hx₀, A, Tm, hbase, hPs⟩ := hB Y Z hlim φ R C hZ z (s' - τ) _ ht12 ht₂z (L + 1)
  obtain ⟨rbar, Cv, hrbar, hCv, hvol⟩ := hcd.2.1 x₀ hx₀ A Tm (1 / 2) (by norm_num) hbase
  obtain ⟨C₀', hC₀', hC₀le⟩ : ∃ C₀' : ℝ, 0 ≤ C₀' ∧ C₀ ≤ C₀' :=
    ⟨max C₀ 0, le_max_right _ _, le_max_left _ _⟩
  have hKCC : 0 ≤ Kp * C₀' * Cv := mul_nonneg (mul_nonneg hKp0 hC₀') hCv
  refine ⟨max (Kp * C₀' * Cv * 2 ^ (Δ : ℝ)) (1 / Real.sqrt (rbar / 2)), fun r hr hr1 => ?_⟩
  by_cases hsmall : 2 * r ≤ rbar
  · have hmain := hC hn hL hCS h3 Y Z hlim hRE φ R C hZ a M hlt hSet hRic hK hI hIn hcompat C₀
      Rad η hcd z τ s' hτ hsz hza hsa hz0 hs0 hle hs L r hr Kp hKp
    have hr'pos : 0 < Real.toNNReal (2 * r) := Real.toNNReal_pos.2 (by linarith)
    have hr'coe : ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ) = 2 * r := Real.coe_toNNReal _ (by linarith)
    obtain ⟨hv1, -⟩ := hvol (Real.toNNReal (2 * r)) hr'pos (by rw [hr'coe]; exact hsmall)
    have hsub : thm1560CutoffSupport R.flow z (s' - τ) (((z : R.flow.SpaceTime).time : ℝ) - τ)
        η L r ⊆ {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
          Rad x ≤ ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ≥0∞) ∧
          (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} := by
      rintro x ⟨hx1, hx2, hxK, hη0, hη1⟩
      obtain ⟨hxt, hxR⟩ := (hcd.2.2 r hr).2.1 x hη0
      refine ⟨hxt, lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr) hxR, ?_,
        hPs x hx1 hx2 (by push_cast; exact hxK.le)⟩
      change Rad x ≤ ENNReal.ofReal (2 * r)
      by_contra hc
      exact hη1.ne ((hcd.2.2 r hr).2.2.1 x hxt (not_le.1 hc).le)
    have hIcc : Icc (s' - τ) (((z : R.flow.SpaceTime).time : ℝ) - τ) ⊆ R.times := fun t ht => by
      rw [hI0]
      exact mem_Iic.2 (ht.2.trans ht20.le)
    have hr2 : 0 < r ^ 2 := by positivity
    calc thm1560NashMeasure R.flow z hτ hs
          (thm1560CutoffMassSet R.flow hI hIn hcompat z τ s' hs η L r)
        ≤ ENNReal.ofReal (Kp * (C₀ / r ^ 2)) *
            ∫⁻ t in Icc (s' - τ) (((z : R.flow.SpaceTime).time : ℝ) - τ),
              (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
                (thm1560CutoffSupport R.flow z (s' - τ)
                  (((z : R.flow.SpaceTime).time : ℝ) - τ) η L r) := hmain
      _ ≤ ENNReal.ofReal (Kp * (C₀' / r ^ 2)) *
            ∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
                Rad x ≤ ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ≥0∞) ∧
                (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC₀le hr2.le) hKp0)) ?_
        exact (lintegral_mono fun t => RicciFlow.Geometry.RicciFlowSpacetime.sliceVolume_mono
          hsub).trans (lintegral_mono_set hIcc)
      _ ≤ ENNReal.ofReal (Kp * (C₀' / r ^ 2)) *
            ENNReal.ofReal (Cv * ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ) ^ ((Δ : ℝ) - 1 / 2)) :=
        mul_le_mul' le_rfl hv1
      _ = ENNReal.ofReal (Kp * (C₀' / r ^ 2) * (Cv * (2 * r) ^ ((Δ : ℝ) - 1 / 2))) := by
        rw [hr'coe, ← ENNReal.ofReal_mul (mul_nonneg hKp0 (div_nonneg hC₀' hr2.le))]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc Kp * (C₀' / r ^ 2) * (Cv * (2 * r) ^ ((Δ : ℝ) - 1 / 2))
            = Kp * C₀' * Cv * ((2 * r) ^ ((Δ : ℝ) - 1 / 2) / r ^ 2) := by ring
          _ ≤ Kp * C₀' * Cv * (2 ^ (Δ : ℝ) * Real.sqrt r) :=
            mul_le_mul_of_nonneg_left (rpow_two_mul_div_sq_le hr hr1 (by exact_mod_cast h3)) hKCC
          _ = Kp * C₀' * Cv * 2 ^ (Δ : ℝ) * Real.sqrt r := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · replace hsmall := not_le.1 hsmall
    have hprob : IsProbabilityMeasure (thm1560NashMeasure R.flow (z : R.flow.SpaceTime) hτ hs) :=
      (R.flow.markov _ _ _).isProbabilityMeasure _
    refine (prob_le_one (μ := thm1560NashMeasure R.flow (z : R.flow.SpaceTime) hτ hs)).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : 0 < Real.sqrt (rbar / 2) := Real.sqrt_pos.2 (by linarith)
    have hsq : Real.sqrt (rbar / 2) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
    calc (1 : ℝ) = 1 / Real.sqrt (rbar / 2) * Real.sqrt (rbar / 2) :=
          (one_div_mul_cancel hq.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) hsq hq.le
          ((by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (rbar / 2)).trans (le_max_right _ _))

end RicciFlow.Bamler.Structure
