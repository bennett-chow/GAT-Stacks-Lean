/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabKernelProof

/-! # The cutoff mass bound of Claim 15.65 with the moving base point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5520–5566), with `Lem_limit_HK_bound`(a) (l.4639–4647).

## Why a repair

The source defines `f` by `K(γ(𝔱(x) + τ); x) = (4πτ)^{-n/2} e^{-f(x)}` (l.5525–5528): the base
point **moves** along the worldline `γ` of `z` with the time of `x`. This is the quantity that
is invariant along worldlines (`eq_partial_tf_f_0`; `thm1560_kernel_survivalPoint_eq`). The
child `Thm1560CutoffTransportStatement` of `Thm1560BackwardCutoffMassProof.lean` uses the fixed
base `K(z; x)`, which is not invariant, so it has no proof along this route. On the slice
`t₂ = 𝔱(z) - τ` the two kernels agree (`z(𝔱(z)) = z`), so the frozen mass set is unchanged.

## Contents

* `thm1560CutoffSupportMoving`: the support set with base point `z(𝔱(x) + τ)`.
* Children: `Thm1560CutoffTransportMovingStatement` (the worldline/Fubini step with the moving
  support), `Thm1560LimitGaussianUpperPStarStatement` (`Lem_limit_HK_bound`(a) with `ε = 2`,
  uniform over base points in `P*(x₀; A, -Tm)`, as in the source), and
  `Thm1560WorldlinePStarStatement` (a compact piece of a worldline lies in one `P*`).
* `thm1560KernelSuperlevelPStarMoving`: the source's `{f ≤ F} ⊂ P*(x_∞; A, t₂)` (l.5555), from
  the last two children: the time gap `𝔱(z(𝔱(x) + τ)) - 𝔱(x)` is exactly `τ`, so the Gaussian
  bound at level `e^{-L}` bounds `d_{W₁}(ν_{z(𝔱x+τ);𝔱x}, δ_x)`, and the base points lie in one
  `P*`.
* `thm1560LimitGaussianUpper_of_pStar`: the per-point Gaussian bound follows from the uniform
  one.
* `thm1560BackwardCutoffMass_of_moving`: `Thm1560BackwardCutoffMassStatement` from the moving
  children, by the assembly of `thm1560BackwardCutoffMass`.

The per-point Gaussian bound `Thm1560LimitGaussianUpperStatement` alone does not give the moving
superlevel inclusion: its constant depends on the base point, which here ranges over a
continuum `z(σ)`, `σ ∈ [s', 𝔱(z)]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The moving support set -/

/-- **The support set of the cutoff argument with the moving base point** (Bamler III,
l.5525–5528): the points `x ∈ ℛ_{[t₁, t₂]}` such that `z` survives until `𝔱(x) + τ` and
`K(z(𝔱(x) + τ); x) > e^{-(L+1)}`, and with `0 < η_r(x) < 1`. -/
def thm1560CutoffSupportMoving {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (z : F.regularPart) (τ t₁ t₂ : ℝ) (η : ℝ → F.regularPart → ℝ) (L : ℕ) (r : ℝ) :
    Set F.regularPart :=
  {x | t₁ ≤ ((x : F.SpaceTime).time : ℝ) ∧ ((x : F.SpaceTime).time : ℝ) ≤ t₂ ∧
    ((x : F.SpaceTime).time : ℝ) + τ ∈ (thm1560Spacetime F hI hIn hcompat).survivalTimes z ∧
    Real.exp (-((L : ℝ) + 1)) < F.regularPartHeatKernel
      ((thm1560Spacetime F hI hIn hcompat).survivalPoint z
        (((x : F.SpaceTime).time : ℝ) + τ) : F.SpaceTime) x ∧
    0 < η r x ∧ η r x < 1}

/-! ## The children -/

variable (E) in
/-- **Child: the Gaussian heat kernel upper bound, uniform on `P*`** (Bamler III,
`Lem_limit_HK_bound`(a), l.4641–4645, with `ε = 2`). For an `𝔽`-limit `R` of limit rows, `x₀` at
time `0` and `A, Tm ≥ 0`, there is `C₁` such that for every `z ∈ ℛ ∩ P*(x₀; A, -Tm)`, every
`x ∈ ℛ` with `-Tm ≤ 𝔱(x) < 𝔱(z)` and every `0 ≤ d ≤ d_{W₁}(ν_{z;𝔱(x)}, δ_x)`,
`K(z; x) ≤ C₁ (𝔱(z) - 𝔱(x))^{-n/2} exp(-d² / (10 (𝔱(z) - 𝔱(x))))`.

*Why true.* This is `Lem_limit_HK_bound`(a) verbatim (`C₁ = C(Y₀, τ₀, A, Tm, 2)`), with
`ℛ ⊆ ℛ*` for the point `x`; the source proves it from Bamler I, Theorem 7.2 on the rows, with the
Nash floor of `Prop_NN_variation_bound` uniform on `P*`, passed to the limit. -/
def Thm1560LimitGaussianUpperPStarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0)
        (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), ∃ C₁ : ℝ,
        ∀ z : R.flow.regularPart,
          (z : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase →
        ∀ (x : R.flow.regularPart)
          (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time),
          (x₀.time : ℝ) - (Tm : ℝ) ≤ ((x : R.flow.SpaceTime).time : ℝ) →
          ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
          ∀ d : ℝ, 0 ≤ d →
          ENNReal.ofReal d ≤ wassersteinOnePrimal
              (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
              (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure →
          R.flow.regularPartHeatKernel z x ≤
            C₁ * (((z : R.flow.SpaceTime).time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ)) ^
                (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-(d ^ 2 / (10 * (((z : R.flow.SpaceTime).time : ℝ) -
                ((x : R.flow.SpaceTime).time : ℝ)))))

variable (E) in
/-- **Child: a compact piece of a worldline lies in one `P*`-neighbourhood.** For an `𝔽`-limit
`R` of limit rows, `z ∈ ℛ` surviving until `σ₁` and `σ₂ < 0`, `x₀` at time `0` and a base time
`-Tm ≤ σ₁`, there is `A` with `z(σ) ∈ P*(x₀; A, -Tm)` for all `σ ∈ [σ₁, σ₂]`.

*Why true.* `σ ↦ ν_{z(σ); -Tm}` is `W₁`-continuous on the survival interval: for `σ < σ'`,
`d_{W₁}(ν_{z(σ);-Tm}, ν_{z(σ');-Tm}) ≤ d_{W₁}(δ_{z(σ)}, ν_{z(σ');σ})` (monotonicity under the
backward kernels), which tends to `0` as `σ' - σ → 0` since the heat kernel at the regular point
`z(σ')` concentrates (Bamler II: the `W₁`-topology of kernels agrees with the manifold topology
on `ℛ`). Each value `d_{W₁}(ν_{x₀;-Tm}, ν_{z(σ);-Tm})` is finite (`H_n`-concentration), so it
is bounded on the compact `[σ₁, σ₂]`. -/
def Thm1560WorldlinePStarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (z : R.flow.regularPart) (σ₁ σ₂ : ℝ),
        σ₁ ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z →
        σ₂ ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z → σ₂ < 0 →
        ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (Tm : ℝ≥0)
          (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), (x₀.time : ℝ) - (Tm : ℝ) ≤ σ₁ →
          ∃ A : ℝ≥0, ∀ σ ∈ Icc σ₁ σ₂,
            ((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint z σ : R.flow.SpaceTime) ∈
              R.flow.parabolicNeighborhood x₀ A Tm 0 hbase

variable (E) in
/-- **The moving superlevel inclusion `{f ≤ F} ⊂ P*(x_∞; A, t₂)`** (Bamler III, l.5555–5557,
with `f` of l.5525–5528). For an `𝔽`-limit `R` of limit rows, `z ∈ ℛ`, `τ > 0`, times `t₁, t₂`
with `t₁ + τ, t₂ + τ` survival times of `z`, `t₂ + τ < 0`, and `L ∈ ℕ`, there are `x₀` at time
`0` and `A, Tm` with `{x ∈ ℛ_{[t₁, t₂]} : K(z(𝔱(x) + τ); x) ≥ e^{-L}} ⊆ P*(x₀; A, -Tm)`. -/
def Thm1560KernelSuperlevelPStarMovingStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (z : R.flow.regularPart) (τ t₁ t₂ : ℝ), 0 < τ →
        t₁ + τ ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z →
        t₂ + τ ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z → t₂ + τ < 0 →
        ∀ L : ℕ, ∃ (x₀ : R.flow.SpaceTime) (_ : (x₀.time : ℝ) = 0) (A Tm : ℝ≥0)
          (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times),
          ∀ x : R.flow.regularPart, t₁ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
            ((x : R.flow.SpaceTime).time : ℝ) ≤ t₂ →
            Real.exp (-(L : ℝ)) ≤ R.flow.regularPartHeatKernel
              ((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint z
                (((x : R.flow.SpaceTime).time : ℝ) + τ) : R.flow.SpaceTime) x →
            (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase

variable (E) in
/-- **Child: the worldline/Fubini step with the moving base point** (Bamler III, proof of
Claim 15.65, l.5559–5566). As `Thm1560CutoffTransportStatement`, with the support set
`thm1560CutoffSupportMoving`:
`ν_{z;t₂}(mass set) ≤ Kmax (C₀ / r²) ∫_{t₁}^{t₂} |{e^{-(L+1)} < K(z(𝔱 + τ); ·), 0 < η_r < 1}_t| dt`.

*Why true.* For `y` in the mass set and `t` in the survival interval `W` of `y`,
`K(z(t + τ); y(t)) = K(z; y)` (`thm1560_kernel_survivalPoint_eq`), so `y(t)` lies in the moving
support set whenever `0 < η_r(y(t)) < 1`. `W` starts after `t₁ > a` (`y` is a non-survivor), so
`η_r ∘ y = 0` near `inf W` ((b6)) and `1 = η_r(y) ≤ ∫_W |∂_𝔱 η_r|(y(t)) dt`, the integrand
vanishing off `{0 < η_r < 1}` and bounded by `C₀/r²` ((b3)). On `ℛ_{t₂}`, `ν = K(z; ·) dg` with
`K(z; ·) ≤ Kmax`; Tonelli (`measure_le_of_section_bound`) and the injective, volume preserving
maps `y ↦ y(t)` (`Ric = 0`, flow boxes) give the bound. -/
def Thm1560CutoffTransportMovingStatement (n Δ : ℕ) : Prop :=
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
                  (thm1560CutoffSupportMoving R.flow hI hIn hcompat z τ (s' - τ)
                    (((z : R.flow.SpaceTime).time : ℝ) - τ) η L r)

/-! ## The time-`0` base point -/

/-- **The time-`0` base point and the base time `min t₁ 0`.** The slice of `R` at time `0` is
nonempty (it carries the probability measure of `R`). -/
theorem exists_base_point_time_zero [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (t₁ : ℝ) :
    ∃ (x₀ : R.flow.SpaceTime) (_ : (x₀.time : ℝ) = 0) (Tm : ℝ≥0)
      (_ : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), (x₀.time : ℝ) - (Tm : ℝ) = min t₁ 0 := by
  have hI0 : R.times = Iic 0 := hZ.2.1
  have h0 : (0 : ℝ) ∈ R.times := (Set.ext_iff.1 hI0 _).2 (mem_Iic.2 le_rfl)
  obtain ⟨p₀⟩ : Nonempty (R.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (R.conjugate.probability ⟨0, h0⟩ : Measure _)
  have hTm : ((Real.toNNReal (-(min t₁ 0)) : ℝ≥0) : ℝ) = -(min t₁ 0) :=
    Real.coe_toNNReal _ (neg_nonneg.2 (min_le_right _ _))
  have heq : ((⟨⟨0, h0⟩, p₀⟩ : R.flow.SpaceTime).time : ℝ) -
      ((Real.toNNReal (-(min t₁ 0)) : ℝ≥0) : ℝ) = min t₁ 0 := by
    rw [hTm]
    change (0 : ℝ) - -(min t₁ 0) = min t₁ 0
    ring
  refine ⟨⟨⟨0, h0⟩, p₀⟩, rfl, Real.toNNReal (-(min t₁ 0)), ?_, heq⟩
  rw [heq, hI0]
  exact mem_Iic.2 (min_le_right _ _)

/-! ## The per-point Gaussian bound from the uniform one -/

/-- **`Thm1560LimitGaussianUpperStatement` from the uniform Gaussian bound**: `z` lies in
`P*(x₀; A, -Tm)` for `A` above the (finite, by `H_n`-concentration) transport distance. -/
theorem thm1560LimitGaussianUpper_of_pStar
    (hGP : Thm1560LimitGaussianUpperPStarStatement.{u} E) :
    Thm1560LimitGaussianUpperStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z t₁
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hzt0 : ((z : R.flow.SpaceTime).time : ℝ) ≤ 0 :=
    (Set.ext_iff.1 hI0 _).1 ((z : R.flow.SpaceTime).time).2
  obtain ⟨x₀, hx₀t, Tm, hbase, hs⟩ :=
    exists_base_point_time_zero hZ (min t₁ (z : R.flow.SpaceTime).time)
  set s : R.times := ⟨(x₀.time : ℝ) - Tm, hbase⟩ with hsdef
  have hs0 : s ≤ x₀.time := Subtype.coe_le_coe.1 (by
    change (x₀.time : ℝ) - Tm ≤ x₀.time
    linarith [Tm.coe_nonneg])
  have hsz : s ≤ (z : R.flow.SpaceTime).time := Subtype.coe_le_coe.1 (by
    change (x₀.time : ℝ) - Tm ≤ _
    rw [hs]
    exact (min_le_left _ _).trans (min_le_right _ _))
  set E0 : ℝ≥0∞ := wassersteinOnePrimal (R.flow.kernelProbability s x₀.time hs0 x₀.point)
    (R.flow.kernelProbability s _ hsz (z : R.flow.SpaceTime).point) with hE0def
  have hE0 : E0 ≠ ⊤ := kernelProbability_wassersteinOnePrimal_ne_top R.flow
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated s x₀.time _ hs0 hsz x₀.point _
  obtain ⟨C₁, hC₁⟩ := hGP Y Z hlim φ R C hZ x₀ hx₀t (Real.toNNReal (E0.toReal + 1)) Tm hbase
  have hzP : (z : R.flow.SpaceTime) ∈
      R.flow.parabolicNeighborhood x₀ (Real.toNNReal (E0.toReal + 1)) Tm 0 hbase := by
    refine ⟨hsz, by rw [hx₀t]; push_cast; linarith, ?_⟩
    change E0 < ENNReal.ofReal (E0.toReal + 1)
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hE0]
    exact ENNReal.lt_add_right hE0 (by simp)
  refine ⟨C₁, fun x hxz hx1 hxlt d hd hdW => hC₁ z hzP x hxz ?_ hxlt d hd hdW⟩
  rw [hs]
  have h1 := min_le_left (min t₁ ((z : R.flow.SpaceTime).time : ℝ)) 0
  have h2 := min_le_left t₁ ((z : R.flow.SpaceTime).time : ℝ)
  linarith

/-! ## The moving superlevel inclusion -/

/-- **The moving superlevel inclusion (`Thm1560KernelSuperlevelPStarMovingStatement`)**, from
the uniform Gaussian bound and the worldline `P*` containment. With `σ = 𝔱(x) + τ` the gap
`𝔱(z(σ)) - 𝔱(x)` is `τ`, so `K(z(σ); x) ≥ e^{-L}` bounds `d_{W₁}(ν_{z(σ);𝔱x}, δ_x)` by
`D = √(10 τ (L + log(M + 1)))`; monotonicity moves this to the base time, and `z(σ)` lies in
`P*(x₀; A_z, -Tm)`. -/
theorem thm1560KernelSuperlevelPStarMoving
    (hGP : Thm1560LimitGaussianUpperPStarStatement.{u} E)
    (hWP : Thm1560WorldlinePStarStatement.{u} E) :
    Thm1560KernelSuperlevelPStarMovingStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat z τ t₁ t₂ hτ h₁ h₂ h₂0 L
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat with h𝓢
  obtain ⟨x₀, hx₀t, Tm, hbase, hs⟩ := exists_base_point_time_zero hZ t₁
  have hbase₁ : (x₀.time : ℝ) - (Tm : ℝ) ≤ t₁ + τ := by
    rw [hs]; linarith [min_le_left t₁ 0]
  obtain ⟨Az, hAz⟩ := hWP Y Z hlim φ R C hZ hI hIn hcompat z (t₁ + τ) (t₂ + τ) h₁ h₂ h₂0 x₀ hx₀t
    Tm hbase hbase₁
  obtain ⟨C₁, hC₁⟩ := hGP Y Z hlim φ R C hZ x₀ hx₀t Az Tm hbase
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2 with hp
  set Mx : ℝ := max C₁ 0 * τ ^ p with hMx
  have hMx0 : 0 ≤ Mx := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hτ.le _)
  set D : ℝ := Real.sqrt (10 * τ * ((L : ℝ) + Real.log (Mx + 1))) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨x₀, hx₀t, Real.toNNReal ((Az : ℝ) + D), Tm, hbase, fun x hx1 hx2 hK => ?_⟩
  set σ : ℝ := ((x : R.flow.SpaceTime).time : ℝ) + τ with hσdef
  have hσ : σ ∈ Icc (t₁ + τ) (t₂ + τ) := ⟨by linarith, by linarith⟩
  have hσs : σ ∈ 𝓢.survivalTimes z := (𝓢.ordConnected_survivalTimes z).out h₁ h₂ hσ
  set z' : R.flow.regularPart := 𝓢.survivalPoint z σ with hz'
  have hz't : ((z' : R.flow.SpaceTime).time : ℝ) = σ := 𝓢.time_survivalPoint hσs
  have hz'P := hAz σ hσ
  have hxz : ((x : R.flow.SpaceTime).time : ℝ) < ((z' : R.flow.SpaceTime).time : ℝ) := by
    rw [hz't]; linarith
  have hxzI : (x : R.flow.SpaceTime).time ≤ (z' : R.flow.SpaceTime).time :=
    Subtype.coe_le_coe.1 hxz.le
  have hgap : ((z' : R.flow.SpaceTime).time : ℝ) - ((x : R.flow.SpaceTime).time : ℝ) = τ := by
    rw [hz't]; ring
  have hsx1 : (x₀.time : ℝ) - (Tm : ℝ) ≤ ((x : R.flow.SpaceTime).time : ℝ) := by
    rw [hs]; linarith [min_le_left t₁ 0]
  -- the superlevel bound on the transport distance
  have hW : wassersteinOnePrimal
      (R.flow.kernelProbability _ _ hxzI (z' : R.flow.SpaceTime).point)
      (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤ ENNReal.ofReal D := by
    by_contra hc
    rw [not_le] at hc
    obtain ⟨r, hr0, hDr, hrW⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
    have hDr' : D < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD0).1 hDr
    have hbd := hC₁ z' hz'P x hxzI hsx1 hxz r hr0 hrW.le
    rw [hgap] at hbd
    have h1 : C₁ * τ ^ p * Real.exp (-(r ^ 2 / (10 * τ))) ≤
        Mx * Real.exp (-(r ^ 2 / (10 * τ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hτ.le _)) (Real.exp_pos _).le
    have h2 := mul_exp_neg_sq_div_lt_exp_neg hMx0 hτ hDr'
    linarith
  set s : R.times := ⟨(x₀.time : ℝ) - Tm, hbase⟩ with hsdef
  have hsx : s ≤ (x : R.flow.SpaceTime).time := Subtype.coe_le_coe.1 hsx1
  have hs0 : s ≤ x₀.time := Subtype.coe_le_coe.1 (by
    change (x₀.time : ℝ) - Tm ≤ x₀.time
    linarith [Tm.coe_nonneg])
  have hmono := wassersteinOnePrimal_kernel_mono_of_terminal_times R.flow s
    (x : R.flow.SpaceTime).time (z' : R.flow.SpaceTime).time (x : R.flow.SpaceTime).time hsx
    hxzI le_rfl (z' : R.flow.SpaceTime).point (x : R.flow.SpaceTime).point
  rw [kernelProbability_self] at hmono
  obtain ⟨hsz', -, hlt⟩ := hz'P
  refine ⟨hsx, by rw [hx₀t]; push_cast; linarith, ?_⟩
  have hA : ((Real.toNNReal ((Az : ℝ) + D) : ℝ≥0) : ℝ≥0∞) = (Az : ℝ≥0∞) + ENNReal.ofReal D := by
    change ENNReal.ofReal ((Az : ℝ) + D) = _
    rw [ENNReal.ofReal_add Az.coe_nonneg hD0, ENNReal.ofReal_coe_nnreal]
  rw [hA]
  calc _ ≤ wassersteinOnePrimal (R.flow.kernelProbability s x₀.time hs0 x₀.point)
          (R.flow.kernelProbability s _ hsz' (z' : R.flow.SpaceTime).point) +
        wassersteinOnePrimal
          (R.flow.kernelProbability s _ hsz' (z' : R.flow.SpaceTime).point)
          (R.flow.kernelProbability s _ hsx (x : R.flow.SpaceTime).point) :=
        wassersteinOnePrimal_triangle _ _ _
    _ ≤ wassersteinOnePrimal (R.flow.kernelProbability s x₀.time hs0 x₀.point)
          (R.flow.kernelProbability s _ hsz' (z' : R.flow.SpaceTime).point) +
        ENNReal.ofReal D := add_le_add le_rfl (hmono.trans hW)
    _ < _ := ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt

/-! ## The assembly -/

/-- **The cutoff mass bound (`Thm1560BackwardCutoffMassStatement`) from the moving children**:
the per-point Gaussian bound (for the slab bound (A)), the moving superlevel inclusion and the
moving transport step. The assembly is that of `thm1560BackwardCutoffMass`. -/
theorem thm1560BackwardCutoffMass_of_moving {n Δ : ℕ}
    (hG : Thm1560LimitGaussianUpperStatement.{u} E)
    (hB : Thm1560KernelSuperlevelPStarMovingStatement.{u} E)
    (hC : Thm1560CutoffTransportMovingStatement.{u} E n Δ) :
    Thm1560BackwardCutoffMassStatement.{u} E n Δ := by
  intro _ hn _ hL hCS h3 Y Z hlim hRE φ R C hZ a M hlt hSet hRic hK hI hIn hcompat C₀ Rad η hcd
    z τ s' hτ hsz hza hsa hz0 hs0 hle hs L
  have hI0 : R.times = Iic 0 := hZ.2.1
  have ht₂z : ((z : R.flow.SpaceTime).time : ℝ) - τ < ((z : R.flow.SpaceTime).time : ℝ) := by
    linarith
  have ht20 : ((z : R.flow.SpaceTime).time : ℝ) - τ < 0 := by linarith
  -- child (A): the kernel bound, made nonnegative
  obtain ⟨Kmax, hKmax⟩ := thm1560SlabKernelBound hG Y Z hlim φ R C hZ z (s' - τ) _ ht₂z
  obtain ⟨Kp, hKp0, hKp⟩ : ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ x : R.flow.regularPart,
      s' - τ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
      ((x : R.flow.SpaceTime).time : ℝ) ≤ ((z : R.flow.SpaceTime).time : ℝ) - τ →
      R.flow.regularPartHeatKernel z x ≤ Kp :=
    ⟨max Kmax 0, le_max_right _ _, fun x h1 h2 => (hKmax x h1 h2).trans (le_max_left _ _)⟩
  -- the moving superlevel inclusion at level `L + 1`, and (a) with `ε = 1/2`
  have h₁ : s' - τ + τ ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z := by
    rw [sub_add_cancel]; exact hsz
  have h₂ : ((z : R.flow.SpaceTime).time : ℝ) - τ + τ ∈
      (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z := by
    rw [sub_add_cancel]
    exact (thm1560Spacetime R.flow hI hIn hcompat).time_mem_survivalTimes z
  obtain ⟨x₀, hx₀, A, Tm, hbase, hPs⟩ := hB Y Z hlim φ R C hZ hI hIn hcompat z τ (s' - τ) _ hτ
    h₁ h₂ (by linarith) (L + 1)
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
    have hsub : thm1560CutoffSupportMoving R.flow hI hIn hcompat z τ (s' - τ)
        (((z : R.flow.SpaceTime).time : ℝ) - τ) η L r ⊆
        {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
          Rad x ≤ ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ≥0∞) ∧
          (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} := by
      rintro x ⟨hx1, hx2, -, hxK, hη0, hη1⟩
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
                (thm1560CutoffSupportMoving R.flow hI hIn hcompat z τ (s' - τ)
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

/-- **The cutoff mass bound over the uniform Gaussian bound, the worldline `P*` containment and
the moving transport step.** -/
theorem thm1560BackwardCutoffMass_of_pStar {n Δ : ℕ}
    (hGP : Thm1560LimitGaussianUpperPStarStatement.{u} E)
    (hWP : Thm1560WorldlinePStarStatement.{u} E)
    (hC : Thm1560CutoffTransportMovingStatement.{u} E n Δ) :
    Thm1560BackwardCutoffMassStatement.{u} E n Δ :=
  thm1560BackwardCutoffMass_of_moving (thm1560LimitGaussianUpper_of_pStar hGP)
    (thm1560KernelSuperlevelPStarMoving hGP hWP) hC

end RicciFlow.Bamler.Structure
