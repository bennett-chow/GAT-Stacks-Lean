/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureRoute
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting
import RicciFlow.Bamler.MetricFlow.SliceManifold

/-! # Regular-scale row points along an `𝔽`-limit of limit rows: varying-time statements

Statement-only, import-clean siblings (primed) of the general children of
`LimitRowRegularScaleGeneral.lean`, with **varying ages**: the row points `x k` sit at the
original times `T - s k` with `s k → a > 0` (relative slab times `-s k → -a`), the floors are
stated at the row's own time `T - s k`, and convergence within `C` is along the times
`fun k => -s k`.

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 9.30, `Thm_smooth_convergence`
(Theorem 9.31), `Thm_conv_parab_nbhd`, Theorem 6.20 (compactness of points); Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2` (l.5915–5949).

Convergence of row points is `LimitRowAlongPointsConverge` (`LimitRowAlongCaptureRoute.lean`),
whose body is that of `LimitRowPointsConvergeWithin`; the inclusion of the slice manifold is
`sliceManifoldInclusion'`, with the body of `sliceManifoldInclusion`. Both are restated so that
the import closure of this file avoids the modules of the `NoncollapsedRFLimit*` route.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inclusion of the slice manifold `SliceManifold F t n` into the space-time of `F` (the
body of `sliceManifoldInclusion`). -/
def sliceManifoldInclusion' {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ) (n : ℕ) :
    MetricFlow.SliceManifold F t n → F.SpaceTime :=
  fun z => ((z : F.regularPart) : F.SpaceTime)

/-- The floors at the original time `T - s` on a row point: `r_Rm ≥ ρ` and `f ≤ ρ⁻¹`, where `f`
is the kernel potential of the pole (the body of `LimitRow.RegularScaleFloor`). -/
def LimitRow.RegularScaleFloor' {Y : ℝ} (Z : LimitRow.{u} E Y) (s ρ : ℝ) (x : Z.M) : Prop :=
  ENNReal.ofReal ρ ≤ curvatureRadius Z.S x (Z.T - s) ∧
    kernelPotential Z.S.base.metric Z.K (Z.T - s) Z.T Z.p x ≤ ρ⁻¹

/-- The within-`C` limits of row points with the floors `ρ` at ages `s k → a`, read in the
slice manifold `SliceManifold R.flow (-a) n`. -/
def limitRowRegularScaleLimits' [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (a ρ : ℝ) (n : ℕ) : Set (MetricFlow.SliceManifold R.flow (-a) n) :=
  {z | ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) ∧
    ∃ x : ∀ k, (Z (φ (κ k))).M, (∀ k, (Z (φ (κ k))).RegularScaleFloor' (s k) ρ (x k)) ∧
    LimitRowAlongPointsConverge C κ (fun k => -s k) x (sliceManifoldInclusion' R.flow (-a) n z)}

variable (E) in
/-- **Varying-age subconvergence within `C` of regular-scale row points.** Along an `𝔽`-limit
`(φ, R, C)` of limit rows with tolerances tending to zero, row points `x k` of a subsequence `κ`
with `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at the times `T - s k`, `s k → a > 0`, have a further subsequence
converging within `C` (along the relative times `-s k`) to a point of the limit. -/
def LimitRowRegularScaleSubconvergeStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
        ∀ x : ∀ k, (Z (φ (κ k))).M,
          (∀ k, (Z (φ (κ k))).RegularScaleFloor' (s k) ρ (x k)) →
          ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ p : R.flow.SpaceTime,
            LimitRowAlongPointsConverge C (κ ∘ κ') (fun k => -s (κ' k)) (fun k => x (κ' k)) p

variable (E) in
/-- **Varying-age limits lie in `ℛ_{-a}`, in a chart of dimension `dim E`.** Every within-`C`
limit `p` of row points with the floors `ρ` at ages `s k → a > 0` is (the inclusion of) a point
of `SliceManifold R.flow (-a) (dim E)`. -/
def LimitRowRegularScaleLimitSliceStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
        ∀ x : ∀ k, (Z (φ (κ k))).M,
          (∀ k, (Z (φ (κ k))).RegularScaleFloor' (s k) ρ (x k)) →
          ∀ p : R.flow.SpaceTime, LimitRowAlongPointsConverge C κ (fun k => -s k) x p →
            p ∈ range (sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E))

variable (E) in
/-- **The varying-age regular-scale limits are relatively compact in `ℛ_{-a}`.** -/
def LimitRowRegularScaleLimitPrecompactStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
        IsCompact (closure (limitRowRegularScaleLimits' Z φ R C a ρ (Module.finrank ℝ E)))

variable (E) in
/-- **Varying-age compact capture**: one compact `K ⊆ SliceManifold R.flow (-a) (dim E)`
contains every within-`C` limit of row points with the floors `ρ` at ages `s k → a`. -/
def LimitRowRegularScaleLimitCompactStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
        ∃ K : Set (MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E)), IsCompact K ∧
          ∀ κ : ℕ → ℕ, StrictMono κ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
          ∀ x : ∀ k, (Z (φ (κ k))).M,
            (∀ k, (Z (φ (κ k))).RegularScaleFloor' (s k) ρ (x k)) →
            ∀ p : R.flow.SpaceTime, LimitRowAlongPointsConverge C κ (fun k => -s k) x p →
              ∃ z ∈ K, sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z = p

end RicciFlow.Bamler.Structure
