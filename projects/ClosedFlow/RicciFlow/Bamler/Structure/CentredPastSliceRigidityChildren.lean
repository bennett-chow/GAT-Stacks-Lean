/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingSplitChildren

/-! # Fallback for (S2): slice rigidity of parallel pairs on past slices (DRAFT split)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.50
`Thm_limit_from_strong_splitting` (TeX line 5331, spacetime clause line 5343, completeness proof
lines 5390–5434), `Lem_improve_rrm_10` (line 7078, the splitting at line 7131),
`Thm_SS_dimension_bound_limit` (line 4988) and `Thm_NN_in_limit` (lines 5245–5258).

(S2) `CentredPastTiedLinesStatement` binds the tie `CentredLimitPointTieAt` at every past regular
point, but the tie is vacuous at shifted times `s < S₀ = maxₙ shiftStart (φ (κ₁ n))`. This file
is the **fallback** route: drop the tie altogether and prove the slice lines from the slice
identities alone, by a rigidity lemma for the limit.

* Parent: `LimitRowPastSliceRigidityStatement` (generic over limit-row `𝔽`-limits, `n = 4`): a
  spacetime `y∞` with `PastChartIdentities` has `PastSliceLines`.
* Closer: `limitRowPastSliceRigidity_of_children`, over the generic maximal-trajectory leaf
  (`PastSliceMaximalTrajectoryStatement`, itself over `PastSliceLocalTrajectoryStatement` and
  `PastSliceTrajectoryUniqueStatement`), the density bound `Θ ≤ 1`
  (`LimitRowNashNonposAtStatement`), the slice codimension-4 bound
  (`LimitRowPastSliceCodimFourStatement`), the escape-density leaf
  (`LimitRowEscapeDensityOneStatement`) and `ε`-regularity in the limit
  (`LimitRowNashEpsRegularityStatement`).
* (S2) closer: `centredPastTiedLines_of_rigidity`. It uses neither the tie nor the
  Theorem 15.50 premises.

## Warning: the codimension-4 leaf is circular here

`Lem_improve_rrm_10` is in Section 17 (`sec_eps_reg_codim_4`), which proves Assumption
`Aspt_working_ass` for `Δ = 4`; line 7150 says that at this point it "has only been verified
for `Δ = 1, 2`". The slice codimension-4 bound and the length-metric identity
(`Thm_SS_dimension_bound_limit` (a), (c)) need `Δ ≥ 4`. So `LimitRowPastSliceCodimFourStatement`
is true (Bamler III's final theorem), but its only known route runs through Proposition 17.1,
whose proof consumes this lemma. At `Δ = 2` the slice singular set is only known to be null for
almost every time (`Thm_SS_dimension_bound_limit` (b)), which does not suffice slice-wise.
The paper's own route (Nash-entropy constancy along trajectories, lines 5390–5434) needs the
kernel identity (iv) for `y∞`, which is what the tie supplies.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, all-`Δ`/all-`φ`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, radius-floor, window-curvature, `Enlarged*` or curvature-decay
binder appears.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-! ## Vocabulary -/

section Vocabulary

variable {I : Set ℝ}

/-- A trajectory of `∇y∞_l` in the slice `ℛ_t` through `x`, on the parameter interval
`(α, β) ∋ 0`: regular, `1`-Lipschitz for `d_t`, and `y∞_l` increases at unit rate. -/
def PastSliceTrajectory (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) (t : I)
    (x : F.Slice t) (l : Fin 2) (α β : EReal) (γ : ℝ → F.Slice t) : Prop :=
  α < 0 ∧ 0 < β ∧ γ 0 = x ∧
    (∀ σ : ℝ, (σ : EReal) ∈ Ioo α β → (⟨t, γ σ⟩ : F.SpaceTime) ∈ F.regularPart) ∧
    LipschitzOnWith 1 γ {σ : ℝ | (σ : EReal) ∈ Ioo α β} ∧
    ∀ σ : ℝ, (σ : EReal) ∈ Ioo α β → yinf l ⟨t, γ σ⟩ = yinf l ⟨t, x⟩ + σ

/-- Maximality of a slice trajectory: at a finite end it converges to a singular point. -/
def PastSliceTrajectoryEscapes (F : MetricFlow.{u} I) {t : I} (α β : EReal)
    (γ : ℝ → F.Slice t) : Prop :=
  (β ≠ ⊤ → ∃ z : F.Slice t, (⟨t, z⟩ : F.SpaceTime) ∉ F.regularPart ∧
      Tendsto γ (𝓝[<] β.toReal) (𝓝 z)) ∧
    (α ≠ ⊥ → ∃ z : F.Slice t, (⟨t, z⟩ : F.SpaceTime) ∉ F.regularPart ∧
      Tendsto γ (𝓝[>] α.toReal) (𝓝 z))

/-- `γ` converges to `z` at a finite end `b` of its parameter interval `(α, β)`. -/
def PastSliceEscapeAt {X : Type*} [TopologicalSpace X] (α β : EReal) (γ : ℝ → X) (z : X)
    (b : ℝ) : Prop :=
  (β ≠ ⊤ ∧ b = β.toReal ∧ Tendsto γ (𝓝[<] b) (𝓝 z)) ∨
    (α ≠ ⊥ ∧ b = α.toReal ∧ Tendsto γ (𝓝[>] b) (𝓝 z))

/-- `ν_{x; 𝔱(x) - τ}` charges no singular point (the condition `eq_dnu_SS_0_condition`,
line 5250, for `S ⊇ S*`). -/
def KernelSingularNull (F : MetricFlow.{u} I) (x : F.SpaceTime) (τ : ℝ)
    (h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I) : Prop :=
  F.kernel ⟨_, h.2⟩ x.time (show (x.time : ℝ) - τ ≤ x.time from sub_le_self _ h.1.le) x.point
    {y | (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∉ F.regularPart} = 0

/-- **Density bound `Θ ≤ 1`**: `𝒩_x(τ) ≤ 0` wherever the kernel charges no singular point. -/
def LimitNashNonposAt (F : MetricFlow.{u} I) (n : ℕ) : Prop :=
  ∀ (x : F.SpaceTime) (τ : ℝ) (h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I),
    KernelSingularNull F x τ h → limitPointedNash F n x τ ≤ 0

/-- **Codimension 4 of the singular set in past slices of a `4`-dimensional flow**: Minkowski
dimension `0` of `S_t` on bounded sets, for every time `t < -1/2`. -/
def PastSliceSingularCodimFour (F : MetricFlow.{u} I) : Prop :=
  ∀ t : I, (t : ℝ) < -1 / 2 → ∀ (z : F.Slice t) (A ε : ℝ), 0 < ε → ∃ Cc : ℝ,
    ∀ r ∈ Ioo (0 : ℝ) 1, ∃ s : Finset (F.Slice t), (s.card : ℝ) ≤ Cc * r ^ (-ε) ∧
      {y | y ∈ Metric.ball z A ∧ (⟨t, y⟩ : F.SpaceTime) ∉ F.regularPart} ⊆
        ⋃ y ∈ s, Metric.ball y r

end Vocabulary

/-! ## Generic leaves: trajectories of a parallel pair in a slice -/

/-- **Leaf G1 (generic): local trajectories.** Through every regular point at a time `< -1/2`
of a metric flow with the past identities there is a local trajectory of `∇y∞_l`.

*Route.* Take a regular chart `c` at `x` with `t ∈ c.times`. On the chart slice `y∞_l` is smooth
with `|∇y∞_l| = 1`; Mathlib's local existence of integral curves gives `γ̃` on `(-ε, ε)`, unit
speed for `g_c(t)`. `γ = c.slice t ∘ γ̃` is regular, `1`-Lipschitz for `d_t` by the local
isometry (`RegularChart.localIsometry`, after shrinking `ε` into the isometry neighbourhood)
and `d/dσ y∞_l(γ σ) = |∇y∞_l|² = 1`. Size: 200–300.

*Refute.* Flat `ℝ⁴`, `ℝ² × T²` with linear `y∞`: true. `ℝ × T³`: no global pair exists, so
vacuous. `C(2πm) × ℝ²` with lifted coordinates: true (local statement). -/
def PastSliceLocalTrajectoryStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ),
    PastChartIdentities F yinf → ∀ t : I, (t : ℝ) < -1 / 2 → ∀ x : F.Slice t,
    (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart → ∀ l : Fin 2, ∃ ε : ℝ, 0 < ε ∧
      ∃ γ : ℝ → F.Slice t, PastSliceTrajectory F yinf t x l ((-ε : ℝ) : EReal) (ε : EReal) γ

/-- **Leaf G2 (generic): uniqueness of trajectories.** Two trajectories of `∇y∞_l` through the
same point agree on their common parameter interval.

*Route.* The set of common parameters where they agree is closed (slices are Hausdorff) and
contains `0`; it is open: near an agreement point both curves lie in one chart slice image
(open, chart condition (2)), pull back to `g_c(t)`-curves with `|γ̃'| ≤ 1` a.e. (local isometry)
and `(y∞_l ∘ γ̃)' = 1 = ⟨∇y∞_l, γ̃'⟩`, so `γ̃' = ∇y∞_l` a.e. by the equality case of
Cauchy–Schwarz; Lipschitz a.e.-solutions are classical, and ODE uniqueness applies. Risk: the
openness of a chart slice image in `(𝒳_t, d_t)` (natural topology versus `d_t`). Size: 250–350.

*Refute.* Flat `ℝ⁴`: the only such curves are the lines. `C(2πm) × ℝ²`: true (both curves are
the same lifted line until it reaches the vertex). -/
def PastSliceTrajectoryUniqueStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ),
    PastChartIdentities F yinf → ∀ t : I, (t : ℝ) < -1 / 2 → ∀ (x : F.Slice t) (l : Fin 2)
    (α β α' β' : EReal) (γ γ' : ℝ → F.Slice t),
    PastSliceTrajectory F yinf t x l α β γ → PastSliceTrajectory F yinf t x l α' β' γ' →
    ∀ σ : ℝ, (σ : EReal) ∈ Ioo (max α α') (min β β') → γ σ = γ' σ

/-- **Leaf G3 (generic): maximal trajectories escape to singular points.** Through every
regular point at a time `< -1/2` passes a trajectory of `∇y∞_l` which, at each finite end of its
parameter interval, converges to a singular point of the slice.

*Route.* Over G1 and G2: glue all trajectories through `x` (G2) into one on `(α, β)`, with
`β` the supremum of right ends. If `β < ∞`, `γ` is `1`-Lipschitz on `(0, β)` and `𝒳_t` is
complete (`MetricFlow.complete`), so `γ(σ) → z`. If `z` were regular, G1 at `z` and G2
(through a point of the image near `z`, reparametrized by `y∞_l`) would extend `γ` beyond `β`.
Same at `α`. Size: 250–350 (closer over G1, G2; not drafted here).

*Refute.* Flat `ℝ⁴`: `α = ⊥`, `β = ⊤`. `C(2πm) × ℝ²`: finite end at the vertex line, a
singular point, as claimed. True for every metric flow, no limit structure used. -/
def PastSliceMaximalTrajectoryStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ),
    PastChartIdentities F yinf → ∀ t : I, (t : ℝ) < -1 / 2 → ∀ x : F.Slice t,
    (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart → ∀ l : Fin 2,
      ∃ (α β : EReal) (γ : ℝ → F.Slice t),
        PastSliceTrajectory F yinf t x l α β γ ∧ PastSliceTrajectoryEscapes F α β γ

/-! ## Limit leaves -/

/-- **Leaf L1: the density bound `Θ ≤ 1` in the limit** (Bamler III `Thm_NN_pass_to_limit`,
lines 616–620; `Thm_NN_in_limit`, line 5245). At every point of a limit-row `𝔽`-limit,
`𝒩_x(τ) ≤ 0` whenever `ν_{x; 𝔱(x) - τ}` charges no singular point.

*Route.* `𝒩 ≤ 0` on the rows (`pointedNashEntropy_nonpos`, as in `limitRowNashNonpos`) and
the passage to the limit under the null condition (`LimitPointedNashConvergenceStatement`,
`LimitPointedNash.lean`) along row points converging to `x` within `C`. Size: 150–250.

*Refute.* Flat `ℝ⁴`: `𝒩 ≡ 0`. `ℝ × T³`: `𝒩 < 0` at large `τ`. Static `C(2πm) × ℝ²`: at the
vertex `𝒩 = log m > 0`, so this leaf is what excludes it as a limit, together with L2. The
null condition is needed: `limitPointedNash` integrates only over the regular slice. -/
def LimitRowNashNonposAtStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → LimitNashNonposAt R.flow (Module.finrank ℝ E)

/-- **Leaf L2: codimension 4 of past slice singular sets** (Bamler III
`Thm_SS_dimension_bound_limit` (a), line 4988, at `Δ = 4`, read slice-wise). For a limit-row
`𝔽`-limit in dimension `4`, the singular set of every slice at a time `< -1/2` has Minkowski
dimension `0` on bounded sets.

*Route.* Corollary `Cor_working_ass_holds` (`Δ = 4`) and `Thm_SS_dimension_bound_limit` (a),
then the slice trace of a `P*`-ball cover. **Circular in this context**: `Δ = 4` is proved in
Section 17 from Proposition 17.1, whose proof uses `Lem_improve_rrm_10`, the consumer of this
file (line 7150). Second risk: Theorem 15.28(a) covers spacetime by `P*`-balls; turning the
trace on a slice into a `d_t`-ball cover needs a `W₁`-versus-`d_t` comparison not stated there.
Size: unknown (beyond 400 even granting `Δ = 4`).

*Refute.* Flat `ℝ⁴`, `ℝ × T³`: `S_t = ∅`, true. `C(2πm) × ℝ²`: `S_t = {0} × ℝ²`, needs
`~ r⁻²` balls, so false there, as required for a limit. -/
def LimitRowPastSliceCodimFourStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → PastSliceSingularCodimFour R.flow

/-- **Leaf L3: an escape point has density one** (the rigidity core). In a dimension-`4`
limit-row `𝔽`-limit with `Θ ≤ 1` (L1) and codimension-4 past slices (L2), if a trajectory of a
parallel orthonormal pair converges at a finite end to `z`, then `𝒩_z(τ) ≥ -ε` at arbitrarily
small admissible scales, with the null condition.

*Route.* (a) `d_t` is the length metric of `g_t` on `ℛ_t` and `𝒳_t` its completion (from the
codimension-4 cover, as `Thm_SS_dimension_bound_limit` (c)); (b) the `ℝ²`-action by the local
flows of `∇y∞` is isometric on `ℛ_t` and, by (a) and codimension `> 1`, extends to a local
isometric action near `z` whose orbit through `z` is a plane; (c) a slice tangent cone at `z`
then splits off `ℝ²` isometrically, so its singular set contains a plane through the vertex
unless the cone is `ℝ⁴`; codimension 4 forces `ℝ⁴`; (d) `Θ ≤ 1` and Nash-entropy continuity in
`d_t` (Bamler I Corollary 5.11 passed to the limit) give `𝒩_z(τ) → 0`. Risk: (c) needs tangent
cones of limit slices, which Bamler III does not provide at `Δ = 2`. Size: beyond 400; split
(a)–(b) / (c) / (d).

*Refute.* Flat `ℝ⁴`, `ℝ × T³`: no finite end, vacuous. `C(2πm) × ℝ²` (lifted coordinates):
the binders L1 (`𝒩 = log m > 0` at the vertex) and L2 (`S_t` is a plane) both fail, so the
leaf is vacuous there; its conclusion `𝒩 ≥ -ε` even holds at the vertex, so the exclusion of
the cone is carried by L1/L2 and L4 (which would make the vertex regular), not by L3. -/
def LimitRowEscapeDensityOneStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → LimitNashNonposAt R.flow (Module.finrank ℝ E) →
      PastSliceSingularCodimFour R.flow →
      ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ, PastChartIdentities R.flow yinf →
      ∀ t : R.times, (t : ℝ) < -1 / 2 → ∀ (x : R.flow.Slice t) (l : Fin 2) (α β : EReal)
        (γ : ℝ → R.flow.Slice t), PastSliceTrajectory R.flow yinf t x l α β γ →
      ∀ (z : R.flow.Slice t) (b : ℝ), PastSliceEscapeAt α β γ z b →
      ∀ ε : ℝ, 0 < ε → ∃ (τ : ℝ) (hτ : 0 < τ ∧ (t : ℝ) - τ ∈ R.times), (t : ℝ) + τ ≤ 0 ∧
        KernelSingularNull R.flow ⟨t, z⟩ τ hτ ∧
        -ε ≤ limitPointedNash R.flow (Module.finrank ℝ E) ⟨t, z⟩ τ

/-- **Leaf L4: `ε`-regularity in the limit** (Bamler III `Thm_NN_in_limit` (b), lines
5245–5258, with `Lem_tdrrm`; Bamler I Theorem 10.2). There is `ε(n) > 0` such that a point of a
limit-row `𝔽`-limit with `𝒩_x(τ) ≥ -ε` at an admissible scale with room `𝔱(x) + τ ≤ 0` and the
null condition is regular.

*Route.* Under the null condition, `𝒩_x(τ)` is the limit of `𝒩_{xᵢ}(τ)` along row points
`xᵢ → x` within `C` (`LimitPointedNashConvergenceStatement`); row `ε`-regularity gives
`r_Rm(xᵢ) ≥ ε √τ` uniformly, so `r̃_Rm(x) > 0` and `x ∈ ℛ` (`Lem_tdrrm`; the two-sided parabolic
ball fits by the room binder). Size: 250–350.

*Refute.* Flat `ℝ⁴`: every point regular, true. `C(2πm) × ℝ²`: at the vertex `𝒩 = log m > 0`
and the vertex is singular, so it is not a limit (consistent with L1). Quantifiers: `ε` before
the family; it depends only on `n`. -/
def LimitRowNashEpsRegularityStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ ε : ℝ, 0 < ε ∧
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (x : R.flow.SpaceTime) (τ : ℝ) (hτ : 0 < τ ∧ (x.time : ℝ) - τ ∈ R.times),
        (x.time : ℝ) + τ ≤ 0 → KernelSingularNull R.flow x τ hτ →
        -ε ≤ limitPointedNash R.flow (Module.finrank ℝ E) x τ → x ∈ R.flow.regularPart

/-! ## The parent and the closers -/

/-- **The slice rigidity lemma (fallback for (S2))**. In a dimension-`4` limit-row `𝔽`-limit,
every spacetime `y∞` with the past identities `PastChartIdentities` (orthonormal parallel
gradients on every chart slice at times `< -1/2`) has complete calibrated slice lines at every
time `< -1/2`. No tie and no continuity is assumed. -/
def LimitRowPastSliceRigidityStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ, PastChartIdentities R.flow yinf →
        PastSliceLines R.flow yinf

/-- **The slice rigidity lemma over its leaves.** -/
theorem limitRowPastSliceRigidity_of_children
    (hmax : PastSliceMaximalTrajectoryStatement.{u})
    (hnash : LimitRowNashNonposAtStatement.{u} E)
    (hcod : LimitRowPastSliceCodimFourStatement.{u} E)
    (hdens : LimitRowEscapeDensityOneStatement.{u} E)
    (heps : LimitRowNashEpsRegularityStatement.{u} E) :
    LimitRowPastSliceRigidityStatement.{u} E := by
  intro _ hdim Y Z hZ φ R C hlim yinf hids t ht x hx l
  obtain ⟨ε, hε, hreg⟩ := heps
  have hΘ := hnash Y Z hZ φ R C hlim
  have h4 := hcod hdim Y Z hZ φ R C hlim
  obtain ⟨α, β, γ, htr, hesc⟩ := hmax R.flow yinf hids t ht x hx l
  have key : ∀ (z : R.flow.Slice t) (b : ℝ), PastSliceEscapeAt α β γ z b →
      (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    intro z b hb
    obtain ⟨τ, hτ, htop, hnull, hN⟩ :=
      hdens hdim Y Z hZ φ R C hlim hΘ h4 yinf hids t ht x l α β γ htr z b hb ε hε
    exact hreg Y Z hZ φ R C hlim ⟨t, z⟩ τ hτ htop hnull hN
  have hβ : β = ⊤ := by
    by_contra hβ
    obtain ⟨z, hz, hzl⟩ := hesc.1 hβ
    exact hz (key z β.toReal (Or.inl ⟨hβ, rfl, hzl⟩))
  have hα : α = ⊥ := by
    by_contra hα
    obtain ⟨z, hz, hzl⟩ := hesc.2 hα
    exact hz (key z α.toReal (Or.inr ⟨hα, rfl, hzl⟩))
  have hmem : ∀ σ : ℝ, (σ : EReal) ∈ Ioo α β := fun σ => by
    rw [hα, hβ]
    exact ⟨EReal.bot_lt_coe σ, EReal.coe_lt_top σ⟩
  obtain ⟨-, -, h0, hreg', hlip, hshift⟩ := htr
  refine ⟨γ, h0, fun σ => hreg' σ (hmem σ), ?_, fun σ => hshift σ (hmem σ)⟩
  have huniv : {σ : ℝ | (σ : EReal) ∈ Ioo α β} = univ := eq_univ_of_forall hmem
  rw [huniv] at hlip
  exact lipschitzOnWith_univ.mp hlip

/-- **(S2) from the slice rigidity lemma.** The tie, continuity and the Theorem 15.50 premises
are not used: the rigidity lemma applies to every `y∞` with the past identities, at every past
time, including times before `S₀` where the tie is vacuous. -/
theorem centredPastTiedLines_of_rigidity (hR : LimitRowPastSliceRigidityStatement.{u} E) :
    CentredPastTiedLinesStatement.{u} E := by
  intro _ _ _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ _ yinf _ hids _
  exact hR hdim Y (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ R C hlim yinf hids

end RicciFlow.Bamler.Structure
