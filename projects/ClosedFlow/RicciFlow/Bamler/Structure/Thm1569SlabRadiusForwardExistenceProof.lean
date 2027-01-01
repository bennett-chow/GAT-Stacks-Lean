/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569EndpointLimitChildrenProof
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusBackwardExistenceProof
import RicciFlow.Bamler.Structure.Thm1560RowGeometryClosed

/-! # Theorem 15.69, child (ER-fwd) of `hEnd`: uniform forward existence of flow lines

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_tdrrm` (g) (TeX l.4752–4760),
Claim 15.65 and the no-early-death argument (l.5512–5519), Theorem 15.69, paragraph
"Next, suppose that `Δ ≥ 3`" (l.5722–5725).

`Thm1569SlabRadiusForwardExistenceStatement'` (ER-fwd, `Thm1569EndpointLimitChildrenProof.lean`)
is the forward twin of (FL-ab). This file proves it over named children, mirroring the backward
structure:

* (fw-b) `ChartGradientFlowUniformForwardStatement`: generic uniform Picard–Lindelöf, forward
  (the time reversal of the proved `chartGradientFlowUniform`);
* (fw-a) `Thm1569SlabRadiusForwardChartBoundStatement'`: a regular chart whose interior times
  contain a UNIFORM forward window `(𝔱(z) - ε₀, 𝔱(z) + δ₀)`, with a speed bound for
  `s ∈ [𝔱(z), 𝔱(z) + δ₀)`. It is proved here over
  - (fw-win) `Thm1569SlabRadiusForwardWindowStatement'`: a uniform forward unscathed window
    `P°(z; r/2, -(r/2)², T₀)`; proved here (`thm1569SlabRadiusForwardWindow'_of_noEarlyDeath`)
    from the PROVED hypothesis-free `thm1560SlabRadiusFiniteUnscathed` (its `T*` and death
    clauses) and
  - (fw-nd) `Thm1569SlabRadiusNoEarlyDeathStatement'`: no early death within a uniform time;
  - (fw-ch) `Thm1569SlabRadiusForwardChartOfWindowStatement'`: the chart and speed bound from
    the uniform window (forward twin of (r1a) + (r1c) + the gradient bound).

## Quantitative adequacy of `T*` (verdict)

At `z` with `r̃(z) ≥ r`, the proved theorem at radius `r/2 < r̃(z)` gives `T ∈ (0, r²/4]` with
`P°(z; r/2, -r²/4, T)` unscathed and, if `T < r²/4` and `𝔱(z) + T < 0`, death of every point of
`P°` at `𝔱(z) + T`. With (fw-nd)'s uniform `T₁`, the death case is impossible for
`T < T₀ := min T₁ (min (r²/4) (-b))` (then `T < r²/4` and `𝔱(z) + T < b - b = 0`), so
`T ≥ T₀` and the window `P°(z; r/2, -r²/4, T₀)` is unscathed: the `T*` clause loses nothing
beyond `min(T₁, r²/4, -b)`, uniform in `z`. ADEQUATE, given (fw-nd).

The death clause of the proved theorem (no point of `P°` survives to `𝔱(z) + T`) is NOT enough
for (fw-nd) by itself: it only shows that the flow line of `∂_𝔱 - ∇f` through `z` cannot reach
`𝔱(z) + T` inside `ℛ`, which is the endpoint problem (E-R) again. The source's no-early-death
argument needs the KERNEL-DECAY half of `Lem_tdrrm` (g),
`sup_{B(z, r')(t)} K(x''; ·) → 0` as `t ↗ 𝔱(z) + T*`; this is in the PROVED `lem1516g` /
`lem1516g_finite` (window `Setting`), not in `thm1560SlabRadiusFiniteUnscathed`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child (fw-b): uniform forward Picard–Lindelöf for a time-dependent gradient flow**
(generic; the ODE step of TeX l.5725). For `ρ, δ₀, V > 0` there is `δ ∈ (0, δ₀)` such that: if
`g` is locally smooth on `[σ - ε₀, σ + δ₀]`, `F` is jointly smooth on `(σ - ε₀, σ + δ₀) × M`,
the ball `B_{g_σ}(p, ρ)` has compact closure and `|∇_{g_s} F(s, ·)|_{g_σ} ≤ V` on that ball for
`s ∈ [σ, σ + δ₀)`, then a solution of `β' = -∇_{g_s} F(s, ·)` with `β σ = p` exists on
`(σ - ε, σ + δ)` for some `ε > 0`.

*Why true.* The time reversal `s ↦ 2σ - s` of the proved backward statement
`chartGradientFlowUniform` (`ChartGradientFlowUniformStatement`): `g̃ s := g (2σ - s)`,
`F̃ s := -F (2σ - s)` turn `β' = -∇_{g_s} F` into `β̃' = -∇_{g̃_s} F̃` (the gradient is linear
in the function), and the hypotheses map onto those of the backward statement with
`δ₀, ε₀` exchanged. Same `δ = δ(ρ, δ₀, V)`. Est. 80–150 lines (reflection of
`MetricFamilyLocallySmoothOn`, joint smoothness, `HasMFDerivAt.comp` with `s ↦ 2σ - s`). -/
def ChartGradientFlowUniformForwardStatement : Prop :=
  ∀ ρ δ₀ V : ℝ, 0 < ρ → 0 < δ₀ → 0 < V → ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : ℝ → SmoothRiemannianMetric (𝓡 d) M)
      (σ ε₀ : ℝ), 0 < ε₀ → MetricFamilyLocallySmoothOn g (σ - ε₀) (σ + δ₀) →
      ∀ F : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2)
        (Ioo (σ - ε₀) (σ + δ₀) ×ˢ univ) →
      ∀ p : M, IsCompact (closure (riemannianBallOf (g σ) p ρ)) →
      (∀ s ∈ Ico σ (σ + δ₀), ∀ q ∈ riemannianBallOf (g σ) p ρ,
        (g σ).inner q (gradientFun (g s) (F s) q) (gradientFun (g s) (F s) q) ≤ V ^ 2) →
      ∃ ε > 0, ∃ β : ℝ → M, β σ = p ∧
        ∀ s ∈ Ioo (σ - ε) (σ + δ), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g s) (F s) (β s)))

variable (E) in
/-- **Child (fw-a): a regular chart at scale `r` with a uniform FORWARD window and speed bound**
(Bamler III, `Lem_tdrrm` (a), (g), TeX l.4743–4760, with no-early-death l.5515–5519; (15.70)).
The forward twin of (FL-a) `Thm1569SlabRadiusChartBoundStatement'`: for every `r > 0`, window
`a ≤ 𝔱 ≤ b < 0` and level `F₀` there are `ρ, δ₀, V > 0` such that every regular `z` with
`a ≤ 𝔱(z) ≤ b`, `r̃(z) ≥ r` and `f(z) ≤ F₀` is `c(p, 𝔱(z))` for a regular chart `c` whose
interior times contain `(𝔱(z) - ε₀, 𝔱(z) + δ₀)` for some `ε₀ > 0`, whose ball
`B_{g_{𝔱(z)}}(p, ρ)` has compact closure, and on whose ball `|∇_{g_s} f(·, s)|_{g_{𝔱(z)}} ≤ V`
for `s ∈ [𝔱(z), 𝔱(z) + δ₀)`.

*Why true.* Proved below over (fw-win) and (fw-ch)
(`thm1569SlabRadiusForwardChartBound'_of_window`). -/
def Thm1569SlabRadiusForwardChartBoundStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
          (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∀ a b F₀ : ℝ, b < 0 →
            ∃ ρ δ₀ V : ℝ, 0 < ρ ∧ 0 < δ₀ ∧ 0 < V ∧
            ∀ z ∈ R.flow.regularPart, a ≤ (z.time : ℝ) → (z.time : ℝ) ≤ b →
              ENNReal.ofReal r ≤ Rad z → thm1569Potential R.flow n x₀ z ≤ F₀ →
              ∃ (c : R.flow.RegularChart) (p : c.Carrier) (ε₀ : ℝ), 0 < ε₀ ∧
                Ioo ((z.time : ℝ) - ε₀) (z.time + δ₀) ⊆ interior c.times ∧
                (∀ h : (z.time : ℝ) ∈ c.times, c.toSpaceTime (p, ⟨z.time, h⟩) = z) ∧
                IsCompact (closure (riemannianBallOf (c.metric z.time) p ρ)) ∧
                ∀ s ∈ Ico (z.time : ℝ) (z.time + δ₀),
                  ∀ q ∈ riemannianBallOf (c.metric z.time) p ρ,
                    (c.metric z.time).inner q
                      (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q)
                      (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s)
                        q) ≤ V ^ 2

variable (E) in
/-- **Child (fw-nd): no early death within a uniform time** (Bamler III, Claim 15.65 and the
paragraph after it, TeX l.5512–5519, adapted to `∂_𝔱 - ∇f` as in l.5725; `Lem_tdrrm` (g)
l.4757–4760; (15.71)). For every `r > 0`, window `a ≤ 𝔱 ≤ b < 0` and level `F₀` there is
`T₁ > 0` such that for every regular `z` with `a ≤ 𝔱(z) ≤ b`, `r̃(z) ≥ r`, `f(z) ≤ F₀` and
every `T ∈ (0, T₁)` with `P°(z; r/2, -r²/4, T)` unscathed, SOME point of
`P°(z; r/2, -r²/4, T)` survives until `𝔱(z) + T`.

*Why true.* Take `T₁ ≤ min(r²/8, -b/2, r/(8V'))`, `V'` a speed bound for `∇f` on the
forward part of `P°` (curvature `≤ (r/2)⁻²` there by `Lem_tdrrm` (a), and
`τ|∇f|² ≤ f - W`, `τ ≥ -b`, with `f` bounded on `P°` in terms of `F₀`). Suppose every point of
`P°` dies at `t_d := 𝔱(z) + T`. Apply the PROVED `lem1516g` at `z` (window `Setting`): its `T*`
equals `T` (if `T* > T`, `z` survives to `t_d`; if `T* < T`, the death at `𝔱(z) + T*`
contradicts the unscathedness at `T`), so its KERNEL-DECAY clause gives
`sup_{B(z, r/4)(t)} K(x''; ·) → 0` as `t ↗ t_d` for every `x''` after `t_d`. The flow line `γ`
of `∂_𝔱 - ∇f` through `z` stays in the worldline chart of `B(z, r/4)` on `[𝔱(z), t_d)` (speed
`≤ V'`, `T < r/(8V')`), so `K(x''; γ(t)) → 0`. By (15.71) (`Thm1569KernelIdentity`), along
two flow lines of `τ∂_𝔱 - τ∇f` (one short line `γ₀` through `x''`)
`K(Φ_s x''; Φ_s y) = e^{ns/2} K(x''; y)`, so `K(γ₀(·); γ(t'))` vanishes at some `t' < t_d`,
contradicting `regularPartHeatKernel_pos` (strong maximum principle). The death clause of
`thm1560SlabRadiusFiniteUnscathed` alone does NOT suffice (see the module docstring).
Est. 300–450 lines; split first (decay transport from the window to `ℛ`; flow line in the
worldline chart; two-point kernel invariance from (15.71); SMP). -/
def Thm1569SlabRadiusNoEarlyDeathStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∀ a b F₀ : ℝ, b < 0 → ∃ T₁ : ℝ, 0 < T₁ ∧
            ∀ z : R.flow.regularPart, a ≤ ((z : R.flow.SpaceTime).time : ℝ) →
              ((z : R.flow.SpaceTime).time : ℝ) ≤ b → ENNReal.ofReal r ≤ Rad z →
              thm1569Potential R.flow n x₀ z ≤ F₀ →
              ∀ T : ℝ, 0 < T → T < T₁ →
                (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed z (r / 2)
                  ((r / 2) ^ 2) T →
                ∃ y ∈ (thm1560Spacetime R.flow hI hIn hcompat).openParabolicNbhd z (r / 2)
                    ((r / 2) ^ 2) T,
                  ((z : R.flow.SpaceTime).time : ℝ) + T ∈
                    (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y

variable (E) in
/-- **(fw-win): a uniform forward unscathed window.** For every `r > 0`, window `a ≤ 𝔱 ≤ b < 0`
and level `F₀` there is `T₀ ∈ (0, -b]` such that `P°(z; r/2, -r²/4, T₀)` is unscathed in `ℛ` for
every regular `z` with `a ≤ 𝔱(z) ≤ b`, `r̃(z) ≥ r` and `f(z) ≤ F₀`. Proved below over (fw-nd)
and the proved `thm1560SlabRadiusFiniteUnscathed`. -/
def Thm1569SlabRadiusForwardWindowStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∀ a b F₀ : ℝ, b < 0 → ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ -b ∧
            ∀ z : R.flow.regularPart, a ≤ ((z : R.flow.SpaceTime).time : ℝ) →
              ((z : R.flow.SpaceTime).time : ℝ) ≤ b → ENNReal.ofReal r ≤ Rad z →
              thm1569Potential R.flow n x₀ z ≤ F₀ →
                (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed z (r / 2)
                  ((r / 2) ^ 2) T₀

variable (E) in
/-- **Child (fw-ch): the forward chart and speed bound from a uniform window** (Bamler III,
`Lem_tdrrm` (a), TeX l.4743–4745; (15.70), l.5585–5586). If `T₀ ∈ (0, -b]` and
`P°(z; r/2, -r²/4, T₀)` is unscathed for every regular `z` with `a ≤ 𝔱(z) ≤ b`, `r̃(z) ≥ r`,
`f(z) ≤ F₀`, then the conclusion of (fw-a) holds for `r, a, b, F₀`.

*Why true.* The forward twin of (r1a) + (r1c) + `thm1569ChartPotentialGradientBound'`. The
closed `P(z; 3r/8, -r²/8, T₀/2)` is unscathed (`IsOpenUnscathed.isUnscathed`); the proved
`unscathedChartRealizationK` realizes it as a regular chart `c ∋ (p, 𝔱(z))` with
`(𝔱(z) - r²/8, 𝔱(z) + T₀/2) ⊆ int c.times` and compact closure of `B(p, r/4)` (as in the proved
`thm1569SlabBackwardChartRealization'`). The curvature bound of (r1c) holds on the FORWARD part
too: `r_Rm(x_k) > 3r/4` bounds `|Rm|` on the two-sided `P(x_k; 3r/4, -9r²/16, 9r²/16)`, which
contains the row points converging to `c(q, s)` for `s ∈ [𝔱(z), 𝔱(z) + T₀/2)`
(`T₀ ≤ r²/4`). Then the gradient bound is the forward run of the proved
`thm1569ChartPotentialGradientBound'` route (`τ|∇f|² ≤ f - W`, `τ ≥ -(b + T₀/2) ≥ -b/2`,
`√(f - W)` Lipschitz, `f ≤ F₀` at `z`). Take `ρ = r/4`, `δ₀ = T₀/2`. Est. 250–400 lines;
split next (forward chart realization; forward curvature bound; forward gradient bound). -/
def Thm1569SlabRadiusForwardChartOfWindowStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∀ a b F₀ T₀ : ℝ, b < 0 → 0 < T₀ → T₀ ≤ -b →
            (∀ z : R.flow.regularPart, a ≤ ((z : R.flow.SpaceTime).time : ℝ) →
              ((z : R.flow.SpaceTime).time : ℝ) ≤ b → ENNReal.ofReal r ≤ Rad z →
              thm1569Potential R.flow n x₀ z ≤ F₀ →
                (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed z (r / 2)
                  ((r / 2) ^ 2) T₀) →
            ∃ ρ δ₀ V : ℝ, 0 < ρ ∧ 0 < δ₀ ∧ 0 < V ∧
            ∀ z ∈ R.flow.regularPart, a ≤ (z.time : ℝ) → (z.time : ℝ) ≤ b →
              ENNReal.ofReal r ≤ Rad z → thm1569Potential R.flow n x₀ z ≤ F₀ →
              ∃ (c : R.flow.RegularChart) (p : c.Carrier) (ε₀ : ℝ), 0 < ε₀ ∧
                Ioo ((z.time : ℝ) - ε₀) (z.time + δ₀) ⊆ interior c.times ∧
                (∀ h : (z.time : ℝ) ∈ c.times, c.toSpaceTime (p, ⟨z.time, h⟩) = z) ∧
                IsCompact (closure (riemannianBallOf (c.metric z.time) p ρ)) ∧
                ∀ s ∈ Ico (z.time : ℝ) (z.time + δ₀),
                  ∀ q ∈ riemannianBallOf (c.metric z.time) p ρ,
                    (c.metric z.time).inner q
                      (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q)
                      (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s)
                        q) ≤ V ^ 2

/-! ## Glue -/

/-- **(fw-win) over (fw-nd)**: the quantitative adequacy of the `T*` clause. The proved
`thm1560SlabRadiusFiniteUnscathed` at radius `r/2 < r̃(z)` gives `T ∈ (0, r²/4]` with
`P°(z; r/2, -r²/4, T)` unscathed; for `T < T₀ := min T₁ (min (r²/4) (-b))` its death clause
applies (`T < r²/4`, `𝔱(z) + T < 0`) and contradicts (fw-nd). So `T ≥ T₀`. -/
theorem thm1569SlabRadiusForwardWindow'_of_noEarlyDeath {n Δ : ℕ}
    (hnd : Thm1569SlabRadiusNoEarlyDeathStatement'.{u} E n Δ) :
    Thm1569SlabRadiusForwardWindowStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn hcompat ψ Rad hRad
    r hr a b F₀ hb
  obtain ⟨T₁, hT₁, hnd'⟩ := hnd hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn
    hcompat ψ Rad hRad r hr a b F₀ hb
  set T₀ : ℝ := min T₁ (min ((r / 2) ^ 2) (-b)) with hT₀
  have hr2 : 0 < (r / 2) ^ 2 := by positivity
  have hT₀0 : 0 < T₀ := lt_min hT₁ (lt_min hr2 (by linarith))
  have hT₀1 : T₀ ≤ T₁ := min_le_left _ _
  have hT₀2 : T₀ ≤ (r / 2) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hT₀3 : T₀ ≤ -b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T₀, hT₀0, hT₀3, fun z hza hzb hzr hzf => ?_⟩
  have hz0 : (thm1560Spacetime R.flow hI hIn hcompat).time z < 0 :=
    lt_of_le_of_lt hzb hb
  have hrL : ENNReal.ofReal (r / 2) < Rad z :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)).trans_le hzr
  obtain ⟨T, hT0, -, hU, hdie⟩ := thm1560SlabRadiusFiniteUnscathed (E := E) Y Z hlim φ R C hZ
    hI hIn hcompat ψ Rad hRad z hz0 (r / 2) (by positivity) hrL
  rcases le_or_gt T₀ T with hle | hlt
  · exact hU.mono_right hle
  · exfalso
    have htT : (thm1560Spacetime R.flow hI hIn hcompat).time z + T < 0 := by
      change ((z : R.flow.SpaceTime).time : ℝ) + T < 0
      linarith
    have hd := hdie (by linarith) htT
    obtain ⟨y, hy, hys⟩ := hnd' z hza hzb hzr hzf T hT0 (by linarith) hU
    exact hd y hy hys

/-- **(fw-a) over (fw-win) and (fw-ch).** -/
theorem thm1569SlabRadiusForwardChartBound'_of_window {n Δ : ℕ}
    (hW : Thm1569SlabRadiusForwardWindowStatement'.{u} E n Δ)
    (hC : Thm1569SlabRadiusForwardChartOfWindowStatement'.{u} E n Δ) :
    Thm1569SlabRadiusForwardChartBoundStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn hcompat ψ Rad hRad
    r hr a b F₀ hb
  obtain ⟨T₀, hT₀, hT₀b, hwin⟩ := hW hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK
    hI hIn hcompat ψ Rad hRad r hr a b F₀ hb
  exact hC hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK hI hIn hcompat ψ Rad hRad
    r hr a b F₀ T₀ hb hT₀ hT₀b hwin

/-- **(fw-a) over (fw-nd) and (fw-ch)**, the forward survival entering only through the proved
`thm1560SlabRadiusFiniteUnscathed` and (fw-nd). -/
theorem thm1569SlabRadiusForwardChartBound'_of_noEarlyDeath {n Δ : ℕ}
    (hnd : Thm1569SlabRadiusNoEarlyDeathStatement'.{u} E n Δ)
    (hC : Thm1569SlabRadiusForwardChartOfWindowStatement'.{u} E n Δ) :
    Thm1569SlabRadiusForwardChartBoundStatement'.{u} E n Δ :=
  thm1569SlabRadiusForwardChartBound'_of_window
    (thm1569SlabRadiusForwardWindow'_of_noEarlyDeath hnd) hC

/-- **(ER-fwd) over (fw-a) and (fw-b)**: the chart of (fw-a) is smooth on
`[𝔱(z) - ε₀/2, 𝔱(z) + δ₀/2]`, the potential is jointly smooth there, (fw-b) solves the ODE on
`(𝔱(z) - ε, 𝔱(z) + δ)` with `δ = δ(ρ, δ₀/2, V)`, and the proved
`thm1569IsFlowLine_of_chartCurve` reads the solution as a flow line. -/
theorem thm1569SlabRadiusForwardExistence'_of_children {n Δ : ℕ}
    (hA : Thm1569SlabRadiusForwardChartBoundStatement'.{u} E n Δ)
    (hB : ChartGradientFlowUniformForwardStatement.{u}) :
    Thm1569SlabRadiusForwardExistenceStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK ψ Rad hRad r hr a b F₀ hb
  have hT : R.times = Iic 0 := hZ.2.1
  have hI' : R.times.OrdConnected := by rw [hT]; exact ordConnected_Iic
  have hIn' : R.times.Nontrivial := by
    rw [hT]; exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  obtain ⟨ρ, δ₀, V, hρ, hδ₀, hV, hA'⟩ := hA hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol
    hsc hK hI' hIn' hcompat' ψ Rad hRad r hr a b F₀ hb
  obtain ⟨δ, hδ, hδδ₀, hU⟩ := hB ρ (δ₀ / 2) V hρ (by positivity) hV
  refine ⟨δ, hδ, fun z hz hza hzb hzr hzf => ?_⟩
  obtain ⟨c, p, ε₀, hε₀, hwin, hp, hcpt, hspeed⟩ := hA' z hz hza hzb hzr hzf
  set σ : ℝ := (z.time : ℝ) with hσ
  have hO : Ioo (σ - ε₀ / 2) (σ + δ₀ / 2) ⊆ interior c.times :=
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans hwin
  have hamem : σ - ε₀ / 2 ∈ interior c.times := hwin ⟨by linarith, by linarith⟩
  have hbmem : σ + δ₀ / 2 ∈ interior c.times := hwin ⟨by linarith, by linarith⟩
  have hint0 : interior c.times ⊆ Iio 0 := by
    have h := interior_mono (c.times_subset.trans hT.le)
    rwa [interior_Iic] at h
  have hb0 : σ + δ₀ / 2 < 0 := hint0 hbmem
  have hsm : MetricFamilyLocallySmoothOn c.metric (σ - ε₀ / 2) (σ + δ₀ / 2) :=
    c.isRicciFlowOn.locallySmooth _ (interior_subset hamem) _ (interior_subset hbmem)
      (by linarith)
  have hk : ∀ s ∈ interior c.times, s < 0 → s ∈ c.kernelTimes x₀.time := fun s hs hs0 =>
    thm1569_mem_kernelTimes hT x₀ c hs (by rw [hx₀]; exact hs0)
  have hF := thm1569_chartValue_potential_contMDiffOn hT n x₀ c (hk _ hamem (by linarith))
    (hk _ hbmem hb0) (by linarith) fun s hs => thm1569_mem_openTimes (hO hs)
  obtain ⟨ε, hε, β, hβ0, hβ⟩ := hU c.dim c.Carrier c.metric σ (ε₀ / 2) (by positivity)
    hsm (c.chartValue (thm1569Potential R.flow n x₀)) hF p hcpt
    (fun s hs q hq => hspeed s ⟨hs.1, by linarith [hs.2]⟩ q hq)
  have hε₂0 : 0 < min ε (ε₀ / 2) := lt_min hε (by positivity)
  have hε₂l : min ε (ε₀ / 2) ≤ ε := min_le_left _ _
  have hε₂r : min ε (ε₀ / 2) ≤ ε₀ / 2 := min_le_right _ _
  have hKO : Ioo (σ - min ε (ε₀ / 2)) (σ + δ) ⊆ Ioo (σ - ε₀ / 2) (σ + δ₀ / 2) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hKs : Ioo (σ - min ε (ε₀ / 2)) (σ + δ) ⊆ Iio 0 := fun s hs => by
    have := hs.2
    rw [mem_Iio]
    linarith
  obtain ⟨γ, hγ, hfl⟩ := thm1569IsFlowLine_of_chartCurve hT hcompat' n hx₀ c isOpen_Ioo
    (hKO.trans hO) hKs (β := β)
    (fun s hs => hβ s (Ioo_subset_Ioo (by linarith) le_rfl hs)) z
  refine ⟨min ε (ε₀ / 2), hε₂0, γ, ?_, hKs, hfl⟩
  have hσc : σ ∈ c.times := interior_subset (hO ⟨by linarith, by linarith⟩)
  rw [hγ σ hσc, hβ0]
  exact hp hσc

/-- **(ER-fwd) over (fw-nd), (fw-ch) and (fw-b).** -/
theorem thm1569SlabRadiusForwardExistence'_of_noEarlyDeath {n Δ : ℕ}
    (hnd : Thm1569SlabRadiusNoEarlyDeathStatement'.{u} E n Δ)
    (hC : Thm1569SlabRadiusForwardChartOfWindowStatement'.{u} E n Δ)
    (hB : ChartGradientFlowUniformForwardStatement.{u}) :
    Thm1569SlabRadiusForwardExistenceStatement'.{u} E n Δ :=
  thm1569SlabRadiusForwardExistence'_of_children
    (thm1569SlabRadiusForwardChartBound'_of_noEarlyDeath hnd hC) hB

end RicciFlow.Bamler.Structure
