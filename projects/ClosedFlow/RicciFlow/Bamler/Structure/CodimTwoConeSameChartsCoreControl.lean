/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsExhaustionProof
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsCoreSubseq

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The control transfer child split into its three controls

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

`CodimTwoConeSameChartsControlTransferStatementGen` asks that row points controlled at time
`Tᵢ - a` with `ρ` (`r_Rm ≥ ρ`, `fᵢ ≤ ρ⁻¹`, `qᵢ ≥ ρ`) be controlled at time `Tᵢ - a₀` with one
`ρ' > 0`. The three conditions are independent pieces of geometry, so the child splits into
three children, one per control, each strictly weaker than the parent and jointly equivalent
to it (`codimTwoConeSameChartsControlTransfer_of_children`):

* `CodimTwoConeSameChartsRadiusTransferStatementGen`: a curvature-radius floor at `Tᵢ - a₀`;
* `CodimTwoConeSameChartsPotentialBoundTransferStatementGen`: an upper bound of `fᵢ(Tᵢ - a₀)`;
* `CodimTwoConeSameChartsRadialFloorTransferStatementGen`: a positive floor of `qᵢ(Tᵢ - a₀)`.

The common further subsequence comes from `LimitRowSpacetimeMapsAlong'.subseq` and
`exists_subseq_forall_of_finite`; `ρ'` is the minimum of the three constants.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- The shared shape of the three control children: under the hypotheses of the control
transfer child, for every `ρ > 0` there is one constant `c` with `0 < c`, chosen before the
window and the subsequence, such that along a further subsequence of every subsequence carrying
glued maps, eventually every point controlled at `Tᵢ - a` with `ρ` satisfies `Ctrl c` at
`Tᵢ - a₀`. -/
def CodimTwoConeSameChartsControlShape (n : ℕ)
    (Ctrl : ∀ {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y),
      (Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ) → ℝ → ℝ → X.M → Prop) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ a₀ ∈ Ioo (1 : ℝ) 2, ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧
          ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
          Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
            (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
            (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
            (hcompat : RegularPartsCompatible
              (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
          ∀ ν : ℕ → ℕ, StrictMono ν →
          LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν) →
          ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ᶠ k in atTop,
            ∀ x ∈ (X (φ (s (ν (μ k))))).coneGoodSet (y (φ (s (ν (μ k)))))
                ((X (φ (s (ν (μ k))))).T - a) ρ,
              Ctrl (X (φ (s (ν (μ k))))) (y (φ (s (ν (μ k)))))
                ((X (φ (s (ν (μ k))))).T - a₀) c x

/-- The curvature-radius control `r_Rm(x, t) ≥ c`. -/
def coneRadiusControl {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y)
    (_y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ) (t c : ℝ) (x : X.M) : Prop :=
  ENNReal.ofReal c ≤ curvatureRadius X.S x t

/-- The potential control `fᵢ(x, t) ≤ c⁻¹`. -/
def conePotentialControl {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y)
    (_y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ) (t c : ℝ) (x : X.M) : Prop :=
  X.potential t x ≤ c⁻¹

/-- The radial control `qᵢ(x, t) ≥ c`. -/
def coneRadialControl {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y)
    (y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ) (t c : ℝ) (x : X.M) : Prop :=
  c ≤ X.radial y t x

variable (E) in
/-- **Child (curvature radius at age `a₀`; lines 5915–5935, Paper II Theorems 9.31 and 9.58).**
Points controlled at `Tᵢ - a` with `ρ` have curvature radius `≥ c(ρ) > 0` at `Tᵢ - a₀`,
eventually along a further subsequence.

Why true: controlled points subconverge to cone points of `ℛ_{-a}` with `q∞ ≥ ρ`,
`f∞ ≤ ρ⁻¹`; their `∂_t`-translates to time `-a₀` lie in a compact subset of the static flat
cone part of `ℛ*` (`s² ≥ ρ`, `|y|²` bounded through `f∞ = W∞ + (s² + |y|²)/(4τ)`), where the
curvature radius is `≳ s ≥ √ρ`; `D.radius_lower` on that compact set transfers the floor to
the rows; one `c` for the whole sequence by contradiction along subsequences. -/
def CodimTwoConeSameChartsRadiusTransferStatementGen (n : ℕ) : Prop :=
  CodimTwoConeSameChartsControlShape.{u} E n fun X y t c x => coneRadiusControl X y t c x

variable (E) in
/-- **Child (potential bound at age `a₀`; lines 5915–5935).** Points controlled at `Tᵢ - a`
with `ρ` have `fᵢ(Tᵢ - a₀) ≤ c(ρ)⁻¹`, eventually along a further subsequence.

Why true: on the static self-similar limit `f∞ = W∞ + (s² + |y|²)/(4τ)`, so `4a₀ (f∞(-a₀) - W∞)
= 4a (f∞(-a) - W∞) ≤ 4a (ρ⁻¹ - W∞)` along `∂_t`-orbits; the convergence of `fᵢ ∘ D.map`
(through `D.density_tendsto`) transfers this to the rows. -/
def CodimTwoConeSameChartsPotentialBoundTransferStatementGen (n : ℕ) : Prop :=
  CodimTwoConeSameChartsControlShape.{u} E n fun X y t c x => conePotentialControl X y t c x

variable (E) in
/-- **Child (radial floor at age `a₀`; lines 5915–5935).** Points controlled at `Tᵢ - a` with
`ρ` have `qᵢ(Tᵢ - a₀) ≥ c(ρ) > 0`, eventually along a further subsequence.

Why true: on the static cone limit `q∞ = s²` is constant along `∂_t`-orbits, so the limits
of controlled points have `q∞ ≥ ρ` at time `-a₀` too; the convergence of `qᵢ ∘ D.map` on
compacta of `ℛ*` transfers `qᵢ ≥ ρ/2` to the rows. -/
def CodimTwoConeSameChartsRadialFloorTransferStatementGen (n : ℕ) : Prop :=
  CodimTwoConeSameChartsControlShape.{u} E n fun X y t c x => coneRadialControl X y t c x

/-- The three controls with constants `c₁, c₂, c₃` give membership in the controlled set with
any `0 < ρ' ≤ min c₁ (min c₂ c₃)`. -/
theorem mem_coneGoodSet_of_controls {n : ℕ} {Y : ℝ} {X : CodimTwoBadRowGen.{u} E n Y}
    {y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ} {t c₁ c₂ c₃ ρ' : ℝ} {x : X.M}
    (hρ' : 0 < ρ') (h₁ : ρ' ≤ c₁) (h₂ : ρ' ≤ c₂) (h₃ : ρ' ≤ c₃) (hc₂ : 0 < c₂)
    (hr : coneRadiusControl X y t c₁ x) (hf : conePotentialControl X y t c₂ x)
    (hq : coneRadialControl X y t c₃ x) : x ∈ X.coneGoodSet y t ρ' :=
  ⟨(ENNReal.ofReal_le_ofReal h₁).trans hr, hf.trans ((inv_le_inv₀ hc₂ hρ').2 h₂),
    h₃.trans hq⟩

/-- **The control transfer child from its three controls.** -/
theorem codimTwoConeSameChartsControlTransfer_of_children {n : ℕ}
    (hR : CodimTwoConeSameChartsRadiusTransferStatementGen.{u} E n)
    (hF : CodimTwoConeSameChartsPotentialBoundTransferStatementGen.{u} E n)
    (hQ : CodimTwoConeSameChartsRadialFloorTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsControlTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a₀ ha₀ a ha ρ hρ
  obtain ⟨c₁, hc₁, h₁⟩ := hR hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a₀ ha₀ a ha ρ hρ
  obtain ⟨c₂, hc₂, h₂⟩ := hF hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a₀ ha₀ a ha ρ hρ
  obtain ⟨c₃, hc₃, h₃⟩ := hQ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a₀ ha₀ a ha ρ hρ
  refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃),
    fun w hw M hM hS hI hIn hcompat ν hν D => ?_⟩
  obtain ⟨μ₁, hμ₁, e₁⟩ := h₁ w hw M hM hS hI hIn hcompat ν hν D
  obtain ⟨μ₂, hμ₂, e₂⟩ := h₂ w hw M hM hS hI hIn hcompat (ν ∘ μ₁) (hν.comp hμ₁)
    (D.subseq hμ₁)
  obtain ⟨μ₃, hμ₃, e₃⟩ := h₃ w hw M hM hS hI hIn hcompat (ν ∘ μ₁ ∘ μ₂)
    (hν.comp (hμ₁.comp hμ₂)) ((D.subseq hμ₁).subseq hμ₂)
  refine ⟨μ₁ ∘ μ₂ ∘ μ₃, hμ₁.comp (hμ₂.comp hμ₃), ?_⟩
  filter_upwards [(hμ₂.comp hμ₃).tendsto_atTop.eventually e₁,
    hμ₃.tendsto_atTop.eventually e₂, e₃] with k hk₁ hk₂ hk₃ x hx
  exact mem_coneGoodSet_of_controls (lt_min hc₁ (lt_min hc₂ hc₃)) (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    hc₂ (hk₁ x hx) (hk₂ x hx) (hk₃ x hx)

end RicciFlow.Bamler.Structure
