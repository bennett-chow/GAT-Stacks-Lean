/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartAlongProof

/-! # Clause (C) of Theorem 9.31 along the rows over two children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
journal 9.21) parts (a), (c), Definition 9.30 (journal 9.20) and `Thm_conv_parab_nbhd`
(Theorem 9.58 in the local numbering, `thm924`); Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2` (lines 5911, 5946–5949).

`limitRowAlongCapture_of_children` proves the frozen `LimitRowAlongCaptureStatement E`
(`RegularPartAlongProof.lean`) from two children, split at the limit point `x^∞`:

* `LimitRowAlongCaptureSubconvergeStatement E` (**compactness**): row points with a
  curvature-radius floor and a pole-kernel density floor, at relative times in `[b₁, b₂]`,
  subconverge within the correspondence to a point of the limit at a time of `[b₁, b₂]`;
* `LimitRowAlongCaptureScalarStatement E` (**smooth convergence at the limit point**): row
  points with a curvature-radius floor that converge within the correspondence to a point `p`
  of the limit at a window time in `[-1, 0)` have a subsequence whose scalar curvatures
  converge to that of a regular chart of the limit at `p`.

The convergence of row points is `LimitRowAlongPointsConverge`, the same body as
`LimitRowPointsConvergeWithin` (`ConeLimitRowLimitRowAdapterLimit.lean`), restated here so that
this route imports no `NoncollapsedRFLimit*` module.

Neither child mentions `ℛ ⊆ ℛ*` for every subsequence, Theorem 2.14 or any `NoncollapsedRFLimit*`
result.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Row points converge within a limit-row correspondence along a subsequence `κ`**: the
points `x n` of the rows `φ (κ n)` at the relative times `s n`, read as space-time points of the
slab pairs, converge within `C` reindexed along `κ` to the point `p` of the limit pair (journal
Definition 6.10). The body is that of `LimitRowPointsConvergeWithin`. -/
def LimitRowAlongPointsConverge [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ n, (Z (φ (κ n))).M) (p : R.flow.SpaceTime) : Prop :=
  ∃ xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime,
    (∀ n, ((xs n).time : ℝ) = s n ∧ Subtype.val (xs n).point = x n) ∧
    (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs o).time)
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs o).point) ∅

variable (E) in
/-- **Child (compactness of good row points, Bamler II Theorem 9.31 setting).** In the
situation of `LimitRowAlongCaptureStatement E`, row points `x j` of `Z (φ (ξ₀ j))` at times
`T + τ j`, `τ j ∈ [b₁, b₂]`, with curvature radius `≥ r₀` and pole-kernel density `≥ δ` have a
further subsequence `ξ` converging within `C` (reindexed along `ξ₀ ∘ ξ`) to a point `p` of the
limit with `t(p) ∈ [b₁, b₂]` and `τ (ξ j) → t(p)`.

*Why true.* Pass first to a subsequence with `ξ₀ (ξ j) ≥ M`, so that `shiftStart < a < b₁` and
`x j` is a point of the slab pair at the relative time `τ j` (the kernel is positive, so the
support is everything), and with `τ (ξ j) → s ∈ [b₁, b₂]`. Since `-1 ≤ b₁ ≤ τ j ≤ b₂ < 0`, the
entropy floor `N_{p,T}(1) ≥ -Y` gives the Gaussian upper bound
`K(p, T; x, T + τ) ≤ C(Y) |τ|^{-n/2} exp(-d²_{T+τ}(x, z)/(C |τ|))` about an `H_n`-centre `z`, so
the density floor `δ` bounds `d_{T+τ j}(x j, z j)` and hence `d_{W₁}(ν_{x j}, ν_{p,T})`. Bamler
II's compactness of conjugate heat flows within the correspondence (`Setting`, future
continuity of the limit, complete separable correspondence spaces) gives a further subsequence
whose backward kernels converge within `C` to a conjugate heat flow on the past of `s` with
variance `≤ H_n (s - t)`; by the radius floor (smooth convergence on `P(x j; r₀)`) and
`Thm_conv_parab_nbhd`(b) this limit is the kernel of a point `p` of the slice of `R` at `s` (the
row-specific form of Lane A's `RowSlicePointKernelLimitStatement`); convergence within `C`
carries the convergence of the times. -/
def LimitRowAlongCaptureSubconvergeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (b₁ b₂ : ℝ), a < b₁ → -1 ≤ b₁ → b₂ < 0 → ∀ r₀ : ℝ, 0 < r₀ → ∀ δ : ℝ, 0 < δ →
        ∀ ξ₀ : ℕ → ℕ, StrictMono ξ₀ →
        ∀ (τ : ℕ → ℝ) (x : ∀ j, (Z (φ (ξ₀ j))).M), (∀ j, τ j ∈ Icc b₁ b₂) →
        (∀ j, ENNReal.ofReal r₀ ≤
          curvatureRadius (Z (φ (ξ₀ j))).S (x j) ((Z (φ (ξ₀ j))).T + τ j)) →
        (∀ j, δ ≤ (Z (φ (ξ₀ j))).K (Z (φ (ξ₀ j))).p (Z (φ (ξ₀ j))).T (x j)
          ((Z (φ (ξ₀ j))).T + τ j)) →
        ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ p : R.flow.SpaceTime, (p.time : ℝ) ∈ Icc b₁ b₂ ∧
          Tendsto (fun j => τ (ξ j)) atTop (𝓝 (p.time : ℝ)) ∧
          LimitRowAlongPointsConverge C (fun j => ξ₀ (ξ j)) (fun j => τ (ξ j))
            (fun j => x (ξ j)) p

variable (E) in
/-- **Child (scalar curvature at a within-`C` limit of row points with a radius floor;
Bamler II Theorems 9.58 and 9.31(c)).** In the situation of `LimitRowAlongCaptureStatement E`,
let row points `x j` of `Z (φ (κ j))` at times `T + τ j` have curvature radius `≥ r₀` and
converge within `C` (reindexed along `κ`) to a point `p` of the limit with
`t(p) ∈ (a, 0) ∩ [-1, 0)`. Then along a further subsequence `ξ` there are a regular chart `c` of
the limit and `z ∈ c` with `c(z, t(p)) = p`, and the scalar curvatures of the rows at `x (ξ j)`
converge to that of `c.metric t(p)` at `z`.

*Why true.* Convergence within `C` bounds `d_{W₁}(ν_{x j}, ν_{p_k,T_k})`, so with `t(p) ≥ -1`
the pointed Nash entropy at `x j` at scale `r₀²` is bounded below; with `r_Rm(x j) ≥ r₀`
(unscathed `P(x j; r₀)`, `|Rm| ≤ r₀⁻²`) this gives the volume floor, and `thm924`
(`Thm_conv_parab_nbhd`) applied to the window family puts `p` in `ℛ*` of the subsequence
`κ`, hence in `ℛ` (Definition 9.30), and in the image of a regular chart `c` at the time
`t(p)`. Theorem 9.31 for the subsequence, along a further subsequence `ξ` (atlas form
`thm921_atlas_of_setting`), writes `x (ξ j) = ψ_j(q j)` with `q j → p` (part (c): convergence
within `C` to a point of `ℛ*` is smooth convergence), and the `C²` convergence of
`ψ_j^* g_j` to `g^∞` near `p`, read through `c`, gives the scalar curvature. -/
def LimitRowAlongCaptureScalarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ r₀ : ℝ, 0 < r₀ → ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ (τ : ℕ → ℝ) (x : ∀ j, (Z (φ (κ j))).M),
        (∀ j, ENNReal.ofReal r₀ ≤
          curvatureRadius (Z (φ (κ j))).S (x j) ((Z (φ (κ j))).T + τ j)) →
        ∀ p : R.flow.SpaceTime, a < (p.time : ℝ) → -1 ≤ (p.time : ℝ) → (p.time : ℝ) < 0 →
        LimitRowAlongPointsConverge C κ τ x p →
        ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ (c : R.flow.RegularChart)
          (hs : (p.time : ℝ) ∈ c.times) (z : c.Carrier),
            c.toSpaceTime (z, ⟨p.time, hs⟩) = p ∧
            Tendsto (fun j => metricScalarAt
              ((Z (φ (κ (ξ j)))).S.base.metric ((Z (φ (κ (ξ j)))).T + τ (ξ j)))
              (x (ξ j))) atTop (𝓝 (metricScalarAt (c.metric p.time) z))

/-- **Clause (C) over its two children**: subconverge to a limit point `p` at a time in
`[b₁, b₂]`, then read the scalar curvature at `p` through a regular chart along a further
subsequence. -/
theorem limitRowAlongCapture_of_children
    (hsub : LimitRowAlongCaptureSubconvergeStatement.{u} E)
    (hsc : LimitRowAlongCaptureScalarStatement.{u} E) :
    LimitRowAlongCaptureStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS b₁ b₂ hab hb₁ hb₂ r₀ hr₀ δ hδ ξ₀ hξ₀ τ x hτ hrad hden
  obtain ⟨ξ₁, hξ₁, p, hp, hpt, hconv⟩ :=
    hsub Y Z hlim φ R C hZ a M hlt hS b₁ b₂ hab hb₁ hb₂ r₀ hr₀ δ hδ ξ₀ hξ₀ τ x hτ hrad hden
  obtain ⟨ξ₂, hξ₂, c, hs, z, -, hscal⟩ :=
    hsc Y Z hlim φ R C hZ a M hlt hS r₀ hr₀ (fun j => ξ₀ (ξ₁ j)) (hξ₀.comp hξ₁)
      (fun j => τ (ξ₁ j)) (fun j => x (ξ₁ j)) (fun j => hrad (ξ₁ j)) p
      (lt_of_lt_of_le hab hp.1) (le_trans hb₁ hp.1) (lt_of_le_of_lt hp.2 hb₂) hconv
  exact ⟨fun j => ξ₁ (ξ₂ j), hξ₁.comp hξ₂, c, p.time, hs, hp, z,
    hpt.comp hξ₂.tendsto_atTop, hscal⟩

end RicciFlow.Bamler.Structure
