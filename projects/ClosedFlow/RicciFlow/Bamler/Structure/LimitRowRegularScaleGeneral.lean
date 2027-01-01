/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRegularCoreProof

/-! # Regular-scale row points along an `𝔽`-limit of limit rows: general children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 9.30 and `Thm_smooth_convergence`
(Theorem 9.31, l.5430; journal 9.20, 9.21), `Thm_conv_parab_nbhd`; Bamler I, Gaussian upper
bound; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(l.5915–5949).

The setting is an `𝔽`-limit `(φ, R, C)` of **limit rows** `Z` (`IsLimitRowSlabLimit`) with
tolerances tending to zero, a time `-a < 0`, and row points `x k` of a subsequence `κ` with the
floors `r_Rm(x k, T - a) ≥ ρ` and `f(x k) ≤ ρ⁻¹`, where `f` is the kernel potential of the
pole at time `T - a` (`kernelPotential`). Nothing here is specific to bad rows.

## The general children

* `LimitRowRegularScaleSubconvergeStatement E` (**subconvergence within `C`**);
* `LimitRowRegularScaleLimitSliceStatement E` (**limits are regular, in an `n`-dimensional
  chart**, `n = dim E`): every within-`C` limit lies in `SliceManifold R.flow (-a) n`;
* `LimitRowRegularScaleLimitPrecompactStatement E` (**the limits form a relatively compact
  subset of `SliceManifold R.flow (-a) n`**).

## Proved here

* `limitRowRegularScaleLimitCompact_of_children`: one compact `K ⊆ ℛ_{-a}` (the closure of the
  set of limits) contains every limit (`LimitRowRegularScaleLimitCompactStatement E`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The floors at time `T - a` on a row point: `r_Rm ≥ ρ` and `f ≤ ρ⁻¹`, where `f` is the
kernel potential of the pole. -/
def LimitRow.RegularScaleFloor {Y : ℝ} (Z : LimitRow.{u} E Y) (a ρ : ℝ) (x : Z.M) : Prop :=
  ENNReal.ofReal ρ ≤ curvatureRadius Z.S x (Z.T - a) ∧
    kernelPotential Z.S.base.metric Z.K (Z.T - a) Z.T Z.p x ≤ ρ⁻¹

/-- The within-`C` limits at time `-a` of row points with the floors `ρ`, read in the slice
manifold `SliceManifold R.flow (-a) n`. -/
def limitRowRegularScaleLimits [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (a ρ : ℝ) (n : ℕ) : Set (MetricFlow.SliceManifold R.flow (-a) n) :=
  {z | ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ x : ∀ k, (Z (φ (κ k))).M,
    (∀ k, (Z (φ (κ k))).RegularScaleFloor a ρ (x k)) ∧
    LimitRowPointsConvergeWithin C κ (fun _ => -a) x (sliceManifoldInclusion R.flow (-a) n z)}

variable (E) in
/-- **Child (subconvergence within `C` of regular-scale row points).** Along an `𝔽`-limit
`(φ, R, C)` of limit rows with tolerances tending to zero, at a time `-a < 0`, row points `x k`
of a subsequence `κ` with `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at time `T - a` have a further subsequence
converging within `C` to a point of the limit.

Why true. Pass to a further subsequence along which `shiftStart < -a` (tolerances tend to `0`),
so the points lie in the slabs at the relative time `-a` (the pole kernel is positive, so the
support pair is everything below the top). `f ≤ ρ⁻¹` is `K(p, T; x_k, T - a) ≥ c(ρ, a, n) > 0`.
The Nash entropy floor `N_{p,T}(1) ≥ -Y`, monotonicity in the scale for `a ≤ 1` and the
lower scalar bound `R ≥ -n/(2(t - t₀))` on the long window for `a > 1`, bound `N_{p,T}(a)` below,
so the Gaussian upper bound (Bamler I) bounds `d_{T-a}(x_k, z_k)` for `H_n`-centres `z_k`,
hence `d_{W₁}(ν_{x_k}, ν_{p,T})`. Compactness of conjugate heat flows within the correspondence
(complete separable `C`-spaces, future continuous limit) gives a further subsequence whose
kernels converge within `C`; the radius floor (smooth convergence on `P(x_k; ρ)`,
`Thm_conv_parab_nbhd`(b)) makes the limit the kernel of a point of `R` at time `-a`. -/
def LimitRowRegularScaleSubconvergeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ k, (Z (φ (κ k))).M,
          (∀ k, (Z (φ (κ k))).RegularScaleFloor a ρ (x k)) →
          ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ p : R.flow.SpaceTime,
            LimitRowPointsConvergeWithin C (κ ∘ κ') (fun _ => -a) (fun k => x (κ' k)) p

variable (E) in
/-- **Child (within-`C` limits of regular-scale row points lie in `ℛ_{-a}`, in a chart of
dimension `dim E`; Bamler II Definition 9.30, Theorem 9.31(a)).** In the situation of
`LimitRowRegularScaleSubconvergeStatement`, every within-`C` limit `p` of row points of a
subsequence `κ` with the floors `ρ` at time `T - a` is (the inclusion of) a point of
`SliceManifold R.flow (-a) (dim E)`.

Why true. The radius floor gives, for the window correspondence reindexed along `κ`, unscathed
parabolic balls `P(x_k; ρ/2)` with `|Rm| ≤ 4ρ⁻²`, and the potential floor with the Nash entropy
bound gives the volume floor `|B(x_k, ρ/2)| ≥ c ρⁿ`, i.e. a witness of Definition 9.30 at `p`,
so `p ∈ ℛ*` of the subsequence; Theorem 9.31(a) (`ℛ* ⊂ ℛ`, Lemma 9.23 first assertion,
`lemma923_chart_uniform_bounded`) puts `p ∈ ℛ`, and the smooth convergence near `p` of the
`dim E`-dimensional rows gives a regular chart of dimension `dim E` through `p` at the time
`-a` (convergence within `C` preserves times). No use of `ℛ = ℛ*` or `Cor_RRstar_RR`. -/
def LimitRowRegularScaleLimitSliceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ k, (Z (φ (κ k))).M,
          (∀ k, (Z (φ (κ k))).RegularScaleFloor a ρ (x k)) →
          ∀ p : R.flow.SpaceTime, LimitRowPointsConvergeWithin C κ (fun _ => -a) x p →
            p ∈ range (sliceManifoldInclusion R.flow (-a) (Module.finrank ℝ E))

variable (E) in
/-- **Child (the regular-scale limits are relatively compact in `ℛ_{-a}`; Bamler II
Theorem 9.31(a), (e)).** In the situation of `LimitRowRegularScaleSubconvergeStatement`, the set
of within-`C` limits at time `-a` of row points with the floors `ρ`, read in
`SliceManifold R.flow (-a) (dim E)`, has compact closure.

Why true. Every such limit `z` has `r_Rm(z) ≥ ρ` and `v^∞(z) ≥ c(ρ, a, n)` (Theorem 9.31(c),
(e): smooth convergence near `z`, convergence of the kernel densities), so the set lies in
`K_{ρ,c} = {z ∈ ℛ_{-a} : r_Rm(z) ≥ ρ, v^∞(z) ≥ c}`. `K_{ρ,c}` is closed (a limit of points with
`r_Rm ≥ ρ` lies in a regular ball of radius `ρ/2` about a near point, and both functions are
continuous on `ℛ_{-a}`), totally bounded (disjoint `ρ/4`-balls about points of `K_{ρ,c}` have
`ν^∞_{-a}`-mass `≥ c' > 0`, and the total mass is `1`) and complete in `𝒳_{-a}`, and on `ℛ_{-a}`
the slice metric induces the manifold topology. A closed subset of a compact set is compact. -/
def LimitRowRegularScaleLimitPrecompactStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
        IsCompact (closure (limitRowRegularScaleLimits Z φ R C a ρ (Module.finrank ℝ E)))

variable (E) in
/-- **The general compact-capture statement**: one compact `K ⊆ SliceManifold R.flow (-a)
(dim E)` contains every within-`C` limit at time `-a` of row points with the floors `ρ`. -/
def LimitRowRegularScaleLimitCompactStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
        ∃ K : Set (MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E)), IsCompact K ∧
          ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ k, (Z (φ (κ k))).M,
            (∀ k, (Z (φ (κ k))).RegularScaleFloor a ρ (x k)) →
            ∀ p : R.flow.SpaceTime, LimitRowPointsConvergeWithin C κ (fun _ => -a) x p →
              ∃ z ∈ K, sliceManifoldInclusion R.flow (-a) (Module.finrank ℝ E) z = p

/-- **The general compact capture over its two children**: `K` is the closure of the set of
limits. -/
theorem limitRowRegularScaleLimitCompact_of_children
    (hslice : LimitRowRegularScaleLimitSliceStatement.{u} E)
    (hpre : LimitRowRegularScaleLimitPrecompactStatement.{u} E) :
    LimitRowRegularScaleLimitCompactStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ
  refine ⟨_, hpre Y Z hlim φ R C hZ a ha ρ hρ, fun κ hκ x hx p hp => ?_⟩
  obtain ⟨z, rfl⟩ := hslice Y Z hlim φ R C hZ a ha ρ hρ κ hκ x hx p hp
  exact ⟨z, subset_closure ⟨κ, hκ, x, hx, hp⟩, rfl⟩

end RicciFlow.Bamler.Structure
