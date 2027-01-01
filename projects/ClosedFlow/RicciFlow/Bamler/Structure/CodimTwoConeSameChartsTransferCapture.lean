/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsPrimeProof

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # Capture of arbitrary age-`a₀` cone charts by the glued maps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

The unprimed same-chart transfer children of `CodimTwoConeSameChartsGlue.lean` quantify over
**arbitrary** age-`a₀` charts `G₀`. Such charts need not factor through the glued maps `D` of
Theorem 9.31 by one fixed cone map (the primed hypothesis `LimitCompatible` of
`CodimTwoConeSameChartsPrime.lean`): the charts may, for instance, permute the link `Link` with
the index, and their limit points move with the subsequence. They do factor through `D` by
**varying** patch maps `θ_k → θ`, along a further subsequence of every subsequence. This module
states that capture child and proves the analytic lemma that consumes it.

* `CodimTwoConeSameChartsPatchCaptureStatementGen E n` (**child, geometric**): see its docstring.
* `mapCInfConvergenceOnCompacts_precomp_varying` (**proved**): `f_k ∘ θ_k → g ∘ θ` in `C^∞` on
  compacta, for `f_k → g` on an open `O`, eventually smooth near compacta, and `θ_k → θ` on an
  open `U`, eventually smooth, with `θ(U) ⊆ O`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Precomposition with converging inner maps -/

section Varying

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Precomposition with converging inner maps, with smoothness only eventually and near
compacta.** If `f_k → g` in `C^∞` on compacta of an open `O`, every compact subset of `O` has an
open neighbourhood on which the `f_k` are eventually smooth, `g` is smooth on `O`, and
`θ_k → θ` in `C^∞` on compacta of an open `U` with the `θ_k` eventually smooth on `U`, `θ`
smooth on `U` and `θ(U) ⊆ O`, then `f_k ∘ θ_k → g ∘ θ` in `C^∞` on compacta of `U`. -/
theorem mapCInfConvergenceOnCompacts_precomp_varying {U : Set V} {O : Set W} (hU : IsOpen U)
    (hO : IsOpen O) {f : ℕ → W → ℝ} {g : W → ℝ} {θ : ℕ → V → W} {θi : V → W}
    (hconv : MapCInfConvergenceOnCompacts O f g)
    (hf : ∀ K ⊆ O, IsCompact K → ∃ N : Set W, IsOpen N ∧ K ⊆ N ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f k) N)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : MapCInfConvergenceOnCompacts U θ θi)
    (hθk : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ k) U) (hθi : ContDiffOn ℝ ∞ θi U)
    (hmap : MapsTo θi U O) :
    MapCInfConvergenceOnCompacts U (fun k x => f k (θ k x)) (fun x => g (θi x)) := by
  intro K hK hKU p
  obtain ⟨U₁, hU₁, hKU₁, hcl, hclc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  have hθK : IsCompact (θi '' closure U₁) :=
    hclc.image_of_continuousOn (hθi.continuousOn.mono hcl)
  have hθO : θi '' closure U₁ ⊆ O := (hmap.mono_left hcl).image_subset
  obtain ⟨N, hN, hKN, hev⟩ := hf _ hθO hθK
  have hmapi : MapsTo θi (closure U₁) (N ∩ O) := fun x hx =>
    ⟨hKN ⟨x, hx, rfl⟩, hθO ⟨x, hx, rfl⟩⟩
  have hmapk := hθ.eventually_mapsTo hclc hcl (hθi.continuousOn.mono hcl) (hN.inter hO) hmapi
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hev.and hθk).and hmapk)
  have hθ₁ : MapCInfConvergenceOnCompacts U₁ (fun k => θ (k + N₀)) θi :=
    (mapCInfConvergenceOnCompacts_shift_iff U₁ θ θi N₀).mpr
      (fun K' hK' hK'U q => hθ K' hK' (hK'U.trans (subset_closure.trans hcl)) q)
  have hf₁ : MapCInfConvergenceOnCompacts (N ∩ O) (fun k => f (k + N₀)) g :=
    (mapCInfConvergenceOnCompacts_shift_iff (N ∩ O) f g N₀).mpr
      (sameChartsPrime_mapCInf_mono hconv inter_subset_right)
  have hcomp : MapCInfConvergenceOnCompacts U₁
      (fun k x => f (k + N₀) (θ (k + N₀) x)) (fun x => g (θi x)) :=
    hθ₁.comp_of_finiteDimensional hU₁ (hN.inter hO) hf₁
    (fun k => ((hN₀ (k + N₀) (by omega)).1.2).mono (subset_closure.trans hcl))
    (hθi.mono (subset_closure.trans hcl))
    (fun k => ((hN₀ (k + N₀) (by omega)).1.1).mono inter_subset_left)
    (hg.mono inter_subset_right) (hmapi.mono_left subset_closure)
    (fun k => ((hN₀ (k + N₀) (by omega)).2).mono_left subset_closure)
  exact (mapCInfConvergenceOnCompacts_shift_iff U₁ (fun k x => f k (θ k x))
    (fun x => g (θi x)) N₀).mp hcomp K hK hKU₁ p

end Varying

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The capture child -/

variable (E) in
/-- **Child (capture of the age-`a₀` charts by the glued maps; lines 5915–5935, Paper II
Theorems 9.31 and 9.58).** Under the hypotheses of the frozen same-chart children, for glued
maps `D` along `φ ∘ s ∘ ν` on a window `Ioo w 0` (`w < -2`), every link label `b` and every
cone point `z₀` (`s > 0`) have an open neighbourhood `U ⊆ {s > 0}` such that along a further
subsequence `σ ∘ μ` of every subsequence `σ`: there are a regular chart `c` of the limit whose
times contain `[-2, -1]` in their interior, a chart `c'` of its carrier, an open
`V ⊆ c'.target` whose `∂_t`-orbits over `[-2, -1]` lie in `ℛ*`, and maps `θ_k → θ` in `C^∞` on
compacta of `U` (eventually smooth, `θ` smooth with `θ(U) ⊆ V`) with
`G₀.chart k b = Ψ_k(-a₀, ·) ∘ θ_k` on `U` eventually.

Why true: by `coordinate_converges` and `radial_converges` the chart points over a compact
neighbourhood of `z₀` have `yⁱ`, `qᵢ` converging, hence `fᵢ` bounded (`Wᵢ` is bounded by `Y`),
so they subconverge (point compactness) to points of the limit slice `-a₀` with `q∞ = s² > 0`
and `y∞ = y`; these lie in the cone part of `ℛ_{-a₀}`, which is static (`ℛ ⊇ M' × (w, 0)`,
line 5917) and inside `ℛ*`, a compact family covered by finitely many regular charts over
`[-2, -1]` (a Lebesgue number gives one `U` for all subsequences and all of the finitely many
sheets of the link). On such a chart region `Ψ_k(-a₀, ·)` is eventually a diffeomorphism onto
its image containing the chart points, so `θ_k = Ψ_k(-a₀, ·)⁻¹ ∘ G₀.chart k b` is defined on
`U`; both `Ψ_k(-a₀, ·)` and the charts are almost isometries (`D.slice_metric` and
`metric_converges`), so the `θ_k` are bounded in `C^∞` on compacta of `U` and subconverge
(Arzelà–Ascoli) to an isometric immersion `θ` into `V`. The patch data `c`, `c'`, `V` may
depend on the subsequence (the charts may permute the sheets of the link with the index). -/
def CodimTwoConeSameChartsPatchCaptureStatementGen (n : ℕ) : Prop :=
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
          ∀ D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν),
          ∀ z₀ : ConeHalfModel (codimTwoSplitDim n), 0 < z₀.1 →
          ∃ U : Set (ConeHalfModel (codimTwoSplitDim n)),
            IsOpen U ∧ z₀ ∈ U ∧ U ⊆ {z | 0 < z.1} ∧
          ∀ σ : ℕ → ℕ, StrictMono σ → ∃ μ : ℕ → ℕ, StrictMono μ ∧
          ∃ (c : R.flow.RegularChart)
            (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧
            Icc (-2 : ℝ) (-1) ⊆ interior c.times ∧
          ∃ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V ∧ V ⊆ c'.target ∧
            (∀ v ∈ V, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
              c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈
                limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) ∧
          ∃ (θ : ℕ → ConeHalfModel (codimTwoSplitDim n) → EuclideanSpace ℝ (Fin c.dim))
            (θi : ConeHalfModel (codimTwoSplitDim n) → EuclideanSpace ℝ (Fin c.dim)),
            ContDiffOn ℝ ∞ θi U ∧ MapsTo θi U V ∧ MapCInfConvergenceOnCompacts U θ θi ∧
            (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ k) U) ∧
            ∀ᶠ k in atTop, ∀ z ∈ U, ∃ h : -a₀ ∈ c.times,
              G₀.chart (ν (σ (μ k))) b z = lrstSliceRead (D.map (σ (μ k))) c c' (-a₀) h (θ k z)

end RicciFlow.Bamler.Structure
