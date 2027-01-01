/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsCoordProof

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The radial transfer child from the age drift

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

The radial transfer child `CodimTwoConeSameChartsRadialTransferStatementGen` asks that the
age-`a₀` charts read `qᵢ(Tᵢ - a) → s²`. They read `qᵢ(Tᵢ - a₀) → s²`
(`G₀.radial_converges`), so the content is the **age drift** of the radial functions at the
same points of `Mᵢ` (`CodimTwoConeSameChartsRadialDriftStatementGen`).

* `codimTwoConeSameChartsRadialTransfer_of_drift` (headline) and
  `codimTwoConeSameChartsRadialDrift_of_transfer` (the drift child is no stronger).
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
/-- **Child (radial drift; lines 5915–5935, Paper II Theorems 9.31 and 9.58).** Under the
hypotheses of `CodimTwoConeSameChartsRadialTransferStatementGen`, along a further subsequence
`ν ∘ μ` the radial functions `qᵢ = 4τ(fᵢ - Wᵢ) - |yⁱ|²` at ages `a` and `a₀`, read through the
**same** age-`a₀` charts, differ by `o(1)` in `C^∞` on compacta of `{s > 0}`.

Why true: it follows from the target and `G₀.radial_converges` (both ages have the limit `s²`;
`codimTwoConeSameChartsRadialDrift_of_transfer`). Directly: as in the coordinate drift child the
chart images lie in `D.map` of compacta of `ℛ*` whose `∂_t`-orbits between `-a₀` and `-a` stay
in `ℛ*`; after a further subsequence `fᵢ ∘ D.map`, `yⁱ ∘ D.map` converge smoothly, and on the
static self-similar limit `f∞ = W∞ + (s² + |y∞|²)/(4τ)` with `y∞` and `s` constant along `∂_t`,
so `q∞ = s²` is constant along the orbits; the convergence of `Wᵢ` (unit-scale entropy) is
common to both ages. -/
def CodimTwoConeSameChartsRadialDriftStatementGen (n : ℕ) : Prop :=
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
      ∀ s : ℕ → ℕ, StrictMono s → ∀ (Link : Type) [Fintype Link], ∀ a₀ ∈ Ioo (1 : ℝ) 2,
        ∀ G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ b : Link,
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
          ∃ μ : ℕ → ℕ, StrictMono μ ∧
            MapCInfConvergenceOnCompacts {z | 0 < z.1}
              (fun k z => (X (φ (s (ν (μ k))))).radial (y (φ (s (ν (μ k)))))
                  ((X (φ (s (ν (μ k))))).T - a) (G₀.chart (ν (μ k)) b z) -
                (X (φ (s (ν (μ k))))).radial (y (φ (s (ν (μ k)))))
                  ((X (φ (s (ν (μ k))))).T - a₀) (G₀.chart (ν (μ k)) b z))
              (fun _ => 0)

/-- Eventually along `κ`, the radial reads at ages `a` and `a₀` are smooth at the points of
`K`. -/
theorem CodimTwoConeRadialAgeChartsGen.eventually_radial_contDiffAt_pair {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {Link : Type} [Fintype Link] {a₀ : ℝ}
    (G₀ : CodimTwoConeRadialAgeChartsGen X y σ Link a₀)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) (ha₀ : a₀ ∈ Ioo (1 : ℝ) 2) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) (b : Link)
    {K : Set (ConeHalfModel (codimTwoSplitDim n))}
    (hK : IsCompact K) (hKU : K ⊆ {z | 0 < z.1}) {κ : ℕ → ℕ} (hκ : StrictMono κ) (p : ℕ) :
    ∀ᶠ k in atTop, ∀ x ∈ K,
      ContDiffAt ℝ p (fun z => (X (σ (κ k))).radial (y (σ (κ k))) ((X (σ (κ k))).T - a)
        (G₀.chart (κ k) b z)) x ∧
      ContDiffAt ℝ p (fun z => (X (σ (κ k))).radial (y (σ (κ k))) ((X (σ (κ k))).T - a₀)
        (G₀.chart (κ k) b z)) x := by
  have hA := G₀.eventually_contDiffAt_comp b hK hKU
    (F := fun i => (X (σ i)).radial (y (σ i)) ((X (σ i)).T - a))
    ((eventually_coord_radial_contMDiff hσ htol hsplit ha).mono fun _ h => h.2)
  have hB := G₀.eventually_contDiffAt_comp b hK hKU
    (F := fun i => (X (σ i)).radial (y (σ i)) ((X (σ i)).T - a₀))
    ((eventually_coord_radial_contMDiff hσ htol hsplit ha₀).mono fun _ h => h.2)
  filter_upwards [hκ.tendsto_atTop.eventually (hA.and hB)] with k hk x hx
  exact ⟨(hk.1 x hx).of_le (by exact_mod_cast le_top), (hk.2 x hx).of_le
    (by exact_mod_cast le_top)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The radial limit `z ↦ z.1²` is smooth. -/
theorem coneHalfModel_sq_contDiff (k : ℕ) :
    ContDiff ℝ ∞ (fun z : ConeHalfModel k => z.1 ^ 2) :=
  contDiff_fst.pow 2

/-- **The radial transfer child from the radial drift child.** -/
theorem codimTwoConeSameChartsRadialTransfer_of_drift {n : ℕ}
    (hD : CodimTwoConeSameChartsRadialDriftStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b
    w hw M hM hS hI hIn hcompat ν hν D
  obtain ⟨μ, hμ, hd⟩ := hD hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b w hw M hM hS hI hIn hcompat ν hν D
  have hκ : StrictMono (ν ∘ μ) := hν.comp hμ
  refine ⟨μ, hμ, fun K hK hKU p => ?_⟩
  exact mapCPConvergenceOn_of_drift ((G₀.radial_converges b K hK hKU p).comp_subseq hκ)
    (hd K hK hKU p) (fun x _ => (coneHalfModel_sq_contDiff _).contDiffAt.of_le
      (by exact_mod_cast le_top))
    (G₀.eventually_radial_contDiffAt_pair (hRC.1.comp hs) htol hsplit ha₀ ha b hK hKU hκ p)

/-- **The radial drift child is no stronger than the transfer child.** -/
theorem codimTwoConeSameChartsRadialDrift_of_transfer {n : ℕ}
    (hT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialDriftStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b
    w hw M hM hS hI hIn hcompat ν hν D
  obtain ⟨μ, hμ, hc⟩ := hT hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b w hw M hM hS hI hIn hcompat ν hν D
  have hκ : StrictMono (ν ∘ μ) := hν.comp hμ
  refine ⟨μ, hμ, fun K hK hKU p => ?_⟩
  exact mapCPConvergenceOn_drift_of (hc K hK hKU p)
    ((G₀.radial_converges b K hK hKU p).comp_subseq hκ)
    (fun x _ => (coneHalfModel_sq_contDiff _).contDiffAt.of_le (by exact_mod_cast le_top))
    (G₀.eventually_radial_contDiffAt_pair (hRC.1.comp hs) htol hsplit ha₀ ha b hK hKU hκ p)

end RicciFlow.Bamler.Structure
