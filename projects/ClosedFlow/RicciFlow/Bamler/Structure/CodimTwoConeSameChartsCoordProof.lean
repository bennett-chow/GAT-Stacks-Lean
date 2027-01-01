/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsGlue
import RicciFlow.Bamler.Structure.CodimTwoConeRadialAtAgeProof

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The coordinate transfer child from the age drift

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

The coordinate transfer child `CodimTwoConeSameChartsCoordTransferStatementGen` asks that the
age-`a₀` charts `G₀.chart` read the coordinates at age `a` with the limit `z.2 j`. The charts
read the coordinates at age `a₀` with that limit (`G₀.coordinate_converges`), so the content is
the **age drift**: at the same points of `Mᵢ`, `yⁱ(Tᵢ - a) - yⁱ(Tᵢ - a₀) → 0` in `C^∞`
(the child `CodimTwoConeSameChartsCoordDriftStatementGen`, which integrates `∂_t yⁱ = Δ yⁱ → 0`
along the `∂_t`-orbits of the chart images, lines 5915–5935).

* `mapCPConvergenceOn_of_drift`, `mapCPConvergenceOn_drift_of`: `C^p` convergence of `Φ`
  from that of `Φ₀` and of the drift `Φ - Φ₀`, and back, under eventual smoothness;
* `CodimTwoConeRadialAgeChartsGen.eventually_contDiffAt_comp`: eventually the reads of
  smooth functions through the charts are smooth at the points of a compact `K ⊂ {s > 0}`;
* `codimTwoConeSameChartsCoordTransfer_of_drift` (headline) and
  `codimTwoConeSameChartsCoordDrift_of_transfer` (the drift child is no stronger).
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

/-! ## Drift and convergence -/

section Drift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} {p : ℕ}

/-- Differences of `C^p`-convergent maps, eventually `C^p` at the points of `K`, converge. -/
theorem sameCharts_mapCPConvergenceOn_sub {f g : ℕ → V → ℝ} {f₀ g₀ : V → ℝ}
    (hf : MapCPConvergenceOn K p f f₀) (hg : MapCPConvergenceOn K p g g₀)
    (hf₀ : ∀ x ∈ K, ContDiffAt ℝ p f₀ x) (hg₀ : ∀ x ∈ K, ContDiffAt ℝ p g₀ x)
    (hfg : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (f i) x ∧ ContDiffAt ℝ p (g i) x) :
    MapCPConvergenceOn K p (fun i x => f i x - g i x) (fun x => f₀ x - g₀ x) := by
  intro ε hε
  obtain ⟨k1, hk1⟩ := hf (ε / 2) (by positivity)
  obtain ⟨k2, hk2⟩ := hg (ε / 2) (by positivity)
  obtain ⟨k3, hk3⟩ := eventually_atTop.mp hfg
  refine ⟨max (max k1 k2) k3, fun k hk r hr x hx => ?_⟩
  have hk1' : k1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2' : k2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3' : k3 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨hfk, hgk⟩ := hk3 k hk3' x hx
  have hrp : (r : WithTop ℕ∞) ≤ p := by exact_mod_cast hr
  have hsplit : (fun y => (f k y - g k y) - (f₀ y - g₀ y)) =
      (fun y => f k y - f₀ y) - (fun y => g k y - g₀ y) := by
    funext y
    simp only [Pi.sub_apply]
    ring
  change ‖iteratedFDeriv ℝ r (fun y => (f k y - g k y) - (f₀ y - g₀ y)) x‖ ≤ ε
  rw [hsplit, iteratedFDeriv_sub_apply ((hfk.sub (hf₀ x hx)).of_le hrp)
    ((hgk.sub (hg₀ x hx)).of_le hrp)]
  calc _ ≤ ‖iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x‖ +
        ‖iteratedFDeriv ℝ r (fun y => g k y - g₀ y) x‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hk1 k hk1' r hr x hx) (hk2 k hk2' r hr x hx)
    _ = ε := by ring

/-- **Convergence from the drift.** If `Φ₀ → L` and the drift `Φ - Φ₀ → 0` in `C^p` on `K`,
with `Φ` and `Φ₀` eventually `C^p` at the points of `K`, then `Φ → L`. -/
theorem mapCPConvergenceOn_of_drift {Φ Φ₀ : ℕ → V → ℝ} {L : V → ℝ}
    (h₀ : MapCPConvergenceOn K p Φ₀ L)
    (hd : MapCPConvergenceOn K p (fun i x => Φ i x - Φ₀ i x) (fun _ => 0))
    (hL : ∀ x ∈ K, ContDiffAt ℝ p L x)
    (hc : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (Φ i) x ∧ ContDiffAt ℝ p (Φ₀ i) x) :
    MapCPConvergenceOn K p Φ L := by
  have h := mapCPConvergenceOn_add_of_contDiffAt hd h₀ (fun _ _ => contDiffAt_const) hL
    (hc.mono fun _ h x hx => ⟨(h x hx).1.sub (h x hx).2, (h x hx).2⟩)
  simpa only [sub_add_cancel, zero_add] using h

/-- **The drift from convergence.** If `Φ → L` and `Φ₀ → L` in `C^p` on `K`, eventually
`C^p` at the points of `K`, then the drift `Φ - Φ₀ → 0`. -/
theorem mapCPConvergenceOn_drift_of {Φ Φ₀ : ℕ → V → ℝ} {L : V → ℝ}
    (h : MapCPConvergenceOn K p Φ L) (h₀ : MapCPConvergenceOn K p Φ₀ L)
    (hL : ∀ x ∈ K, ContDiffAt ℝ p L x)
    (hc : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (Φ i) x ∧ ContDiffAt ℝ p (Φ₀ i) x) :
    MapCPConvergenceOn K p (fun i x => Φ i x - Φ₀ i x) (fun _ => 0) := by
  have h' := sameCharts_mapCPConvergenceOn_sub h h₀ hL hL hc
  simpa only [sub_self] using h'

end Drift

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Smoothness of the chart reads -/

/-- Eventually the reads through the charts of eventually smooth functions are smooth at the
points of a compact subset of `{s > 0}`. -/
theorem CodimTwoConeRadialAgeChartsGen.eventually_contDiffAt_comp {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ}
    {σ : ℕ → ℕ} {Link : Type} [Fintype Link] {a₀ : ℝ}
    (G₀ : CodimTwoConeRadialAgeChartsGen X y σ Link a₀) (b : Link)
    {K : Set (ConeHalfModel (codimTwoSplitDim n))} (hK : IsCompact K) (hKU : K ⊆ {z | 0 < z.1})
    {F : ∀ i, (X (σ i)).M → ℝ} (hF : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (F i)) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (fun z => F i (G₀.chart i b z)) x := by
  filter_upwards [G₀.chart_local K hK hKU, hF] with i hi hFi
  obtain ⟨U, hU, hKU', hsm, -⟩ := hi
  intro x hx
  exact contMDiffAt_iff_contDiffAt.mp ((hFi (G₀.chart i b x)).comp x
    ((hsm b x (hKU' hx)).contMDiffAt (hU.mem_nhds (hKU' hx))))

omit [FiniteDimensional ℝ E] in
/-- The coordinate `z ↦ z.2 j` of the half-space model is smooth. -/
theorem coneHalfModel_coord_contDiff (k : ℕ) (j : Fin k) :
    ContDiff ℝ ∞ (fun z : ConeHalfModel k => z.2 j) := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin k)) (n := ∞))
  exact h

/-! ## The drift child -/

variable (E) in
/-- **Child (coordinate drift; lines 5915–5935, Paper II Theorems 9.31 and 9.58).** Under the
hypotheses of `CodimTwoConeSameChartsCoordTransferStatementGen`, along a further subsequence
`ν ∘ μ` the coordinates at ages `a` and `a₀`, read through the **same** age-`a₀` charts, differ
by `o(1)` in `C^∞` on compacta of `{s > 0}`.

Why true: it follows from the target and `G₀.coordinate_converges` (both ages have the limit
`z.2 j`; `codimTwoConeSameChartsCoordDrift_of_transfer`). Directly: the chart image of a
compact `K ⊂ {s > 0}` lies eventually in `D.map` of a compact subset of `ℛ*` whose
`∂_t`-orbit between times `-a₀` and `-a` stays in `ℛ*` (static limit, window `w < -2`); there
`yⁱ ∘ D.map` subconverges smoothly to a static `y∞'` with `∇² y∞' = 0`, so
`∂_t yⁱ = Δ yⁱ → 0` in `C^∞` on these orbits (with `D.time_vector`), and integrating in time at
fixed points of `Mᵢ` gives the drift bound. -/
def CodimTwoConeSameChartsCoordDriftStatementGen (n : ℕ) : Prop :=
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
          ∀ (b : Link) (j : Fin (codimTwoSplitDim n)),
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
              (fun k z => y (φ (s (ν (μ k)))) j ((X (φ (s (ν (μ k))))).T - a)
                  (G₀.chart (ν (μ k)) b z) -
                y (φ (s (ν (μ k)))) j ((X (φ (s (ν (μ k))))).T - a₀)
                  (G₀.chart (ν (μ k)) b z))
              (fun _ => 0)

/-! ## The headline -/

/-- Eventually along `κ`, the coordinate reads at ages `a` and `a₀` are smooth at the points
of `K`. -/
theorem CodimTwoConeRadialAgeChartsGen.eventually_coord_contDiffAt_pair {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {Link : Type} [Fintype Link] {a₀ : ℝ}
    (G₀ : CodimTwoConeRadialAgeChartsGen X y σ Link a₀)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) (ha₀ : a₀ ∈ Ioo (1 : ℝ) 2) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) (b : Link)
    (j : Fin (codimTwoSplitDim n)) {K : Set (ConeHalfModel (codimTwoSplitDim n))}
    (hK : IsCompact K) (hKU : K ⊆ {z | 0 < z.1}) {κ : ℕ → ℕ} (hκ : StrictMono κ) (p : ℕ) :
    ∀ᶠ k in atTop, ∀ x ∈ K,
      ContDiffAt ℝ p (fun z => y (σ (κ k)) j ((X (σ (κ k))).T - a) (G₀.chart (κ k) b z)) x ∧
      ContDiffAt ℝ p (fun z => y (σ (κ k)) j ((X (σ (κ k))).T - a₀) (G₀.chart (κ k) b z)) x := by
  have hA := G₀.eventually_contDiffAt_comp b hK hKU
    (F := fun i => y (σ i) j ((X (σ i)).T - a))
    ((eventually_coord_radial_contMDiff hσ htol hsplit ha).mono fun _ h => h.1 j)
  have hB := G₀.eventually_contDiffAt_comp b hK hKU
    (F := fun i => y (σ i) j ((X (σ i)).T - a₀))
    ((eventually_coord_radial_contMDiff hσ htol hsplit ha₀).mono fun _ h => h.1 j)
  filter_upwards [hκ.tendsto_atTop.eventually (hA.and hB)] with k hk x hx
  exact ⟨(hk.1 x hx).of_le (by exact_mod_cast le_top), (hk.2 x hx).of_le
    (by exact_mod_cast le_top)⟩

/-- **The coordinate transfer child from the coordinate drift child.** -/
theorem codimTwoConeSameChartsCoordTransfer_of_drift {n : ℕ}
    (hD : CodimTwoConeSameChartsCoordDriftStatementGen.{u} E n) :
    CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b j
    w hw M hM hS hI hIn hcompat ν hν D
  obtain ⟨μ, hμ, hd⟩ := hD hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b j w hw M hM hS hI hIn hcompat ν hν D
  have hκ : StrictMono (ν ∘ μ) := hν.comp hμ
  refine ⟨μ, hμ, fun K hK hKU p => ?_⟩
  exact mapCPConvergenceOn_of_drift ((G₀.coordinate_converges b j K hK hKU p).comp_subseq hκ)
    (hd K hK hKU p) (fun x _ => (coneHalfModel_coord_contDiff _ j).contDiffAt.of_le
      (by exact_mod_cast le_top))
    (G₀.eventually_coord_contDiffAt_pair (hRC.1.comp hs) htol hsplit ha₀ ha b j hK hKU hκ p)

/-- **The coordinate drift child is no stronger than the transfer child.** -/
theorem codimTwoConeSameChartsCoordDrift_of_transfer {n : ℕ}
    (hT : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsCoordDriftStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b j
    w hw M hM hS hI hIn hcompat ν hν D
  obtain ⟨μ, hμ, hc⟩ := hT hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b j w hw M hM hS hI hIn hcompat ν hν D
  have hκ : StrictMono (ν ∘ μ) := hν.comp hμ
  refine ⟨μ, hμ, fun K hK hKU p => ?_⟩
  exact mapCPConvergenceOn_drift_of (hc K hK hKU p)
    ((G₀.coordinate_converges b j K hK hKU p).comp_subseq hκ)
    (fun x _ => (coneHalfModel_coord_contDiff _ j).contDiffAt.of_le (by exact_mod_cast le_top))
    (G₀.eventually_coord_contDiffAt_pair (hRC.1.comp hs) htol hsplit ha₀ ha b j hK hKU hκ p)

end RicciFlow.Bamler.Structure
