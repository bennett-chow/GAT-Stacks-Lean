/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560NonSurvivorNullProof
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive

/-! # Backward non-survivors carry no kernel mass (Claim 15.65), over two named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65, the cutoff argument
(l.5549–5570). This file proves `Thm1560BackwardNonSurvivorNullStatement`
(`Thm1560NonSurvivorNullProof.lean`) over two new named children.

## The children

* `Thm1560LimitCutoffStatement` (Lemma 15.27 on the limit `R.flow`): a radius `Rad`, positive on
  `ℛ_{<0}`, with the volume bounds (a), and cutoffs `η_r` with (b1)–(b3), (b5), (b6); the
  properties are collected in `Thm1560IsLimitCutoff`.
* `Thm1560BackwardCutoffMassStatement` (the Fubini step and the bound `C* r^{.5}`): for **any**
  data with `Thm1560IsLimitCutoff`, the `ν`-mass of the backward non-survivors `y` with
  `K(z;y) ≥ e^{-L}` and `η_r(y) = 1` is `≤ C(L) √r` for `0 < r < 1`.

## The proof of the headline

Let `N = ℛ_{t₂} ∖ S₂`, `t₂ = 𝔱(z) - τ`. For `y ∈ N`:
1. `K(z;y) > 0` (`regularPartHeatKernel_pos_of_isHConcentrated`; `R.flow` is
   `H_n`-concentrated by `IsLimitRowSlabLimit`), so `K(z;y) ≥ e^{-L}` for some `L ∈ ℕ`;
2. `Rad(y) > 0`, so `η_r(y) = 1` for `0 < r < 1/(k+1)`, for some `k ∈ ℕ` ((b2)).
So `N` is the countable union of the sets `A_{L,k}` of such `y`. Each `A_{L,k}` lies in the
mass set of the second child for all small `r`, so `ν(A_{L,k}) ≤ C(L) √r → 0`.

## Faithfulness notes

* The source's level sets `{f ≤ F}`, `f = -log((4πτ)^{n/2} K)`, are the sets `K ≥ e^{-L}`.
* The source's `lim_{r→0} ∫ e^{-f} η_r` becomes a bound on `{η_r = 1}`, which suffices since
  `η_r = 1` near every point of `ℛ` for small `r` (`Rad > 0` on `ℛ_{<0}`, `ℛ = R*`).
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

/-! ## The cutoff data on the limit -/

/-- **Lemma 15.27 on the limit `R.flow`** (Bamler III, `Lem_eta_r_on_RR`, l.4952, with the
REVISE forms of `Lem1527Statement`), as a predicate on `C₀`, a radius `Rad` and cutoffs `η`:
`Rad > 0` on `ℛ_{<0}`; (a) for `x₀` the point at time `0`, `A, Tm ≥ 0`, `ε > 0`, there are
`r̄ > 0`, `C ≥ 0` with `∫ |E_t| dt ≤ C r^{Δ - ε}` and `|E_t| ≤ C r^{Δ - 2 - ε}` for
`E = {0 < Rad ≤ r} ∩ P*(x₀; A, -Tm) ∩ ℛ_{<0}`, `0 < r ≤ r̄`; and for `r > 0`: (b1) `η_r ∈ [0,1]`,
`Rad ≥ r` on `{η_r > 0} ⊆ ℛ_{<0}`, (b2) `η_r = 1` on `{Rad ≥ 2r} ∩ ℛ_{<0}`, (b3) `η_r` smooth
with `|∇η_r| ≤ C₀/r`, `|∂_𝔱 η_r| ≤ C₀/r²`, (b5) `{η_r > 0} ∩ P*(x₀; A, -m) ∩ ℛ_t` lies in a
compact subset of `{Rad ≥ r} ∩ ℛ_t`, (b6) `η_r = 0` near the initial time of every maximal
worldline starting after some time of `I`. -/
def Thm1560IsLimitCutoff (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hI : R.times.OrdConnected)
    (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (Δ : ℕ) (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ) :
    Prop :=
  (∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) < 0 → 0 < Rad x) ∧
  (∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0) (ε : ℝ), 0 < ε →
    ∀ hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times, ∃ rbar Cv : ℝ, 0 < rbar ∧ 0 ≤ Cv ∧
      ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ rbar →
        (∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
          {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
            Rad x ≤ (r : ℝ≥0∞) ∧
            (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}) ≤
          ENNReal.ofReal (Cv * (r : ℝ) ^ ((Δ : ℝ) - ε)) ∧
        ∀ t : ℝ, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
          {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
            Rad x ≤ (r : ℝ≥0∞) ∧
            (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} ≤
          ENNReal.ofReal (Cv * (r : ℝ) ^ ((Δ : ℝ) - 2 - ε))) ∧
  ∀ r : ℝ, 0 < r →
    (∀ x : R.flow.regularPart, η r x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x : R.flow.regularPart, 0 < η r x →
      ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ ENNReal.ofReal r ≤ Rad x) ∧
    (∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) < 0 →
      ENNReal.ofReal (2 * r) ≤ Rad x → η r x = 1) ∧
    IsSmoothWithGradientTimeBounds (thm1560Spacetime R.flow hI hIn hcompat) (η r) (C₀ / r)
      (C₀ / r ^ 2) ∧
    (∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A m : ℝ≥0)
      (hb : (x₀.time : ℝ) - (m : ℝ) ∈ R.times) (t : ℝ), (x₀.time : ℝ) - (m : ℝ) ≤ t → t < 0 →
      ∃ K : Set ((thm1560Spacetime R.flow hI hIn hcompat).slice t), IsCompact K ∧
        (∀ w ∈ K, ENNReal.ofReal r ≤ Rad w.val.val) ∧
        {w : (thm1560Spacetime R.flow hI hIn hcompat).slice t | 0 < η r w.val ∧
          w.val.val ∈ R.flow.parabolicNeighborhood x₀ A m 0 hb} ⊆ K) ∧
    ∀ (γ : ℝ → R.flow.regularPart) (W : Set ℝ),
      IsMaximalWorldlineOn (thm1560Spacetime R.flow hI hIn hcompat) γ W →
      (∃ s ∈ R.times, ∀ w ∈ W, s < w) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ W, t < sInf W + δ → η r (γ t) = 0

/-- **The mass set of the cutoff argument**: the backward non-survivors `y ∈ ℛ_{𝔱(z) - τ}`
(not surviving back until `s' - τ`) with `K(z;y) ≥ e^{-L}` and `η_r(y) = 1`. -/
def thm1560CutoffMassSet {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (z : F.regularPart) (τ s' : ℝ) (hs : ((z : F.SpaceTime).time : ℝ) - τ ∈ I)
    (η : ℝ → F.regularPart → ℝ) (L : ℕ) (r : ℝ) : Set (F.Slice ⟨_, hs⟩) :=
  {y | y ∈ regularSlice F ⟨_, hs⟩ \ thm1560Survivors F hI hIn hcompat z τ s' hs ∧
    ∃ hy : (⟨⟨_, hs⟩, y⟩ : F.SpaceTime) ∈ F.regularPart,
      Real.exp (-(L : ℝ)) ≤ F.regularPartHeatKernel z ⟨⟨_, hs⟩, y⟩ ∧ η r ⟨_, hy⟩ = 1}

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (i): Lemma 15.27 transported to the limit `R.flow`** (Bamler III, `Lem_eta_r_on_RR`,
l.4952, used at l.5552–5559). For an `𝔽`-limit `R` of limit rows under Assumption 15.6
(`CanonicalSplittingRegularity n Δ`) there are `C₀ > 0`, a radius `Rad` and cutoffs `η` with
`Thm1560IsLimitCutoff`.

*Why true.* `Lem1527Statement` gives these objects on the limit of a further subsequence, with
`Rad = r̃` of Lemma 15.16 and `Rad > 0` exactly on `R*`. The limit is intrinsic: `R` is the
limit of the rows, a subsequence has the same limit up to isometry, and transport along that
isometry carries the radius, cutoffs, slice volumes, `P*`-neighbourhoods and worldlines.
`ℛ_{<0} ⊆ R*` (so `Rad > 0` there) is the §15-internal inclusion `ℛ ⊆ ℛ*`
(`LimitRowRegularStarStatement`: Nash transfer and one row chart), not box #6
(Theorem 2.5) or Corollary 17.2, which would be circular here.
Since `R.times = (-∞, 0]`, the margin `-Tm - ε² ∈ I` of (a) is automatic. -/
def Thm1560LimitCutoffStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  Lem1527Statement.{u, u} n Δ → CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
        ∃ (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
          0 < C₀ ∧ Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η

variable (E) in
/-- **Child (ii): the cutoff mass bound** (Bamler III, proof of Claim 15.65, l.5553–5566). In
the setting of `Thm1560BackwardNonSurvivorNullStatement`, for any cutoff data with
`Thm1560IsLimitCutoff` and every `L ∈ ℕ` there is `C` with
`ν_{z;t₂}({y ∈ ℛ_{t₂} ∖ S₂ : K(z;y) ≥ e^{-L}, η_r(y) = 1}) ≤ C √r` for `0 < r < 1`, where
`t₂ = 𝔱(z) - τ`, `t₁ = s' - τ ≤ t₂` and `S₂` are the survivors back until `t₁`.

*Why true.* `ν_{z;t₂} = K(z;·) dg_{t₂}` on `ℛ_{t₂}` (Bamler II, Theorem 9.12(f)). Along
worldlines `K` is invariant (`eq_K_dt_invariant`, `Thm1560KernelIdentity`) and `dg` is static
(`Ric = 0`, `Thm1560RicciFlatOn`), so the survival maps carry `K dg` between slices (flow-box
Fubini, as in `thm1560SurvivorTransport`). For `y` in the set, the maximal backward worldline of
`y` starts after `t₁ > a`, so `η_r = 0` near its start ((b6)) and
`1 = η_r(y) ≤ ∫_{t₁}^{t₂} |∂_𝔱 η_r|` along it. Integrating against `K dg`, with `K ≤ C` on
`ℛ_{[t₁, t₂]}` (Bamler's heat kernel upper bound) and `{K ≥ e^{-L}} ⊂ P*(x₀; A, t₂)` for large
`A` (Lemma 15.12), the mass is `≤ C ∫_{t₁}^{t₂} |{r ≤ Rad ≤ 2r} ∩ P*(x₀; A, t₂) ∩ ℛ_t| C₀ / r²`
(`∂_𝔱 η_r = 0` off `{r ≤ Rad ≤ 2r}` by (b1), (b2)), which by (a) with `ε = 1/2` and `Δ ≥ 3` is
`≤ C r^{Δ - 1/2 - 2} ≤ C r^{1/2}` for `r ≤ r̄`; for `r̄ < r < 1` use `ν ≤ 1`. -/
def Thm1560BackwardCutoffMassStatement (n Δ : ℕ) : Prop :=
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
        ∀ hs : ((z : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times, ∀ L : ℕ, ∃ Cst : ℝ,
          ∀ r : ℝ, 0 < r → r < 1 →
            thm1560NashMeasure R.flow z hτ hs
              (thm1560CutoffMassSet R.flow hI hIn hcompat z τ s' hs η L r) ≤
            ENNReal.ofReal (Cst * Real.sqrt r)

/-! ## The headline -/

/-- A positive radius exceeds `2r` for all small `r > 0`. -/
theorem exists_ofReal_two_mul_le {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r < r₀ → ENNReal.ofReal (2 * r) ≤ ρ := by
  by_cases htop : ρ = ⊤
  · exact ⟨1, one_pos, fun r _ => by rw [htop]; exact le_top⟩
  · have hpos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
    refine ⟨ρ.toReal / 2, by positivity, fun r hr => ?_⟩
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    linarith

/-- **Backward non-survivors carry no `ν`-mass (`Thm1560BackwardNonSurvivorNullStatement`), over
its two children.** `N = ℛ_{t₂} ∖ S₂` is the union over `L, k ∈ ℕ` of the sets of `y ∈ N` with
`K(z;y) ≥ e^{-L}` (`K > 0` on `ℛ`, `H`-concentration) and `η_r(y) = 1` for `0 < r < 1/(k+1)`
(`Rad(y) > 0`, (b2)); each lies in the mass set of child (ii) for all small `r`, so has mass
`≤ C √r → 0`. -/
theorem thm1560BackwardNonSurvivorNull {n Δ : ℕ}
    (hcut : Thm1560LimitCutoffStatement.{u} E n Δ)
    (hmass : Thm1560BackwardCutoffMassStatement.{u} E n Δ) :
    Thm1560BackwardNonSurvivorNullStatement.{u} E n Δ := by
  intro _ hn _ hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat z τ s' hτ
    hsz hza hsa hz0 hs0 hle hs
  obtain ⟨C₀, Rad, η, -, hcd⟩ := hcut hn hL hCS Y Z hlim φ R C hZ hI hIn hcompat
  have hM := hmass hn hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat C₀ Rad
    η hcd z τ s' hτ hsz hza hsa hz0 hs0 hle hs
  set ν := thm1560NashMeasure R.flow z hτ hs with hν
  set N := regularSlice R.flow ⟨_, hs⟩ \ thm1560Survivors R.flow hI hIn hcompat z τ s' hs
    with hN
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hI0] at ht ⊢
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  -- the pieces `A L k`
  let A : ℕ → ℕ → Set (R.flow.Slice ⟨_, hs⟩) := fun L k => {y | y ∈ N ∧
    ∃ hy : (⟨⟨_, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
      Real.exp (-(L : ℝ)) ≤ R.flow.regularPartHeatKernel z ⟨⟨_, hs⟩, y⟩ ∧
      ∀ r : ℝ, 0 < r → r < 1 / ((k : ℝ) + 1) → η r ⟨_, hy⟩ = 1}
  have hcover : N ⊆ ⋃ L, ⋃ k, A L k := by
    intro y hy
    have hyr : (⟨⟨_, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := hy.1
    set Kv := R.flow.regularPartHeatKernel z ⟨⟨_, hs⟩, y⟩ with hKv
    have hKpos : 0 < Kv :=
      regularPartHeatKernel_pos_of_isHConcentrated hI hIl hH hyr
        (by change ((z : R.flow.SpaceTime).time : ℝ) - τ < _; linarith)
    obtain ⟨L, hL'⟩ := exists_nat_gt (-Real.log Kv)
    have ht0 : (((⟨_, hyr⟩ : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) < 0 := by
      change ((z : R.flow.SpaceTime).time : ℝ) - τ < 0
      linarith
    obtain ⟨r₀, hr₀, hr₀b⟩ := exists_ofReal_two_mul_le (hcd.1 ⟨_, hyr⟩ ht0)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr₀
    refine mem_iUnion.2 ⟨L, mem_iUnion.2 ⟨k, hy, hyr, ?_, fun r hr hrk => ?_⟩⟩
    · calc Real.exp (-(L : ℝ)) ≤ Real.exp (Real.log Kv) := Real.exp_le_exp.2 (by linarith)
        _ = Kv := Real.exp_log hKpos
    · exact (hcd.2.2 r hr).2.2.1 _ ht0 (hr₀b r (hrk.trans hk))
  -- each piece is null
  have hnull : ∀ L k, ν (A L k) = 0 := by
    intro L k
    obtain ⟨Cst, hCst⟩ := hM L
    have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (Cst * Real.sqrt r)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => ENNReal.ofReal (Cst * Real.sqrt r)) (𝓝 0)
          (𝓝 (ENNReal.ofReal (Cst * Real.sqrt 0))) :=
        (ENNReal.continuous_ofReal.comp (continuous_const.mul Real.continuous_sqrt)).tendsto 0
      rw [Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hpos : (0 : ℝ) < min 1 (1 / ((k : ℝ) + 1)) := lt_min one_pos (by positivity)
    refine le_antisymm (ge_of_tendsto ht ?_) bot_le
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    refine (measure_mono fun y hy => ?_).trans
      (hCst r hr.1 (lt_of_lt_of_le hr.2 (min_le_left _ _)))
    obtain ⟨hyN, hyr, hyK, hyη⟩ := hy
    exact ⟨hyN, hyr, hyK, hyη r hr.1 (lt_of_lt_of_le hr.2 (min_le_right _ _))⟩
  exact measure_mono_null hcover
    (measure_iUnion_null fun L => measure_iUnion_null fun k => hnull L k)

/-- **`Thm1560NonSurvivorNullStatement` over Theorem 15.28(a),(b) and the two cutoff children.**
-/
theorem thm1560NonSurvivorNull_of_cover {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ) (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hcut : Thm1560LimitCutoffStatement.{u} E n Δ)
    (hmass : Thm1560BackwardCutoffMassStatement.{u} E n Δ) :
    Thm1560NonSurvivorNullStatement.{u} E n Δ :=
  thm1560NonSurvivorNull_of_children hcov hsel (thm1560BackwardNonSurvivorNull hcut hmass)

end RicciFlow.Bamler.Structure
