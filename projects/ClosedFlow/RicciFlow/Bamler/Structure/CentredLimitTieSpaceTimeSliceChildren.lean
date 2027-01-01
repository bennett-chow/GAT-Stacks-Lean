/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingPrime

/-! # Child 7a-2(i)′, the space-time slice limit, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, around
lines 7125–7140 (`Lem_conv_P_star`, `Lem_splitting_map_HE_control_beyond`); Bamler II
Theorem 9.31. Units and pointing as in `CentredLimitPastSplittingPrime.lean`: the forward rows
`CentredPastRows.limitRow` are pointed at `(pᵢ, zᵢ + 1/2)`, and shifted time `s` is row time
`zᵢ + 1/2 + s`.

The frozen `CentredLimitTieSpaceTimeSliceStatement` is closed by
`centredLimitTieSpaceTimeSlice_of_children` over two children, cut so that nothing is obtained
twice:

* `CentredLimitSpaceTimeChartFamilyStatement` (producer, row-specific): a time window
  `(-1/2 - ε, -1/2 + ε)` and **one** space-time coordinate family `F`
  (`SpaceTimeCoordFamily`) over the chart `c`: space-time maps `Φᵢ` into the rows whose time
  slices are slice convergences onto `(c.Carrier, g'_s)`, along which the normalized splitting
  coordinates have uniform jet bounds on compacts of every product chart; together with the
  reach of the slice `-1/2` along `κ ∘ κ'`. The reach is stated for this `F`, never for an
  arbitrary slice convergence.
* `SpaceTimeCoordLimitStatement` (consumer, generic): for *every* such family and every
  subsequence `μ`, a further subsequence `κ''` and a jointly smooth `Ψ` exist whose slices are
  coordinate limits on the family's own slices along `μ ∘ κ''` (Arzelà–Ascoli with a diagonal
  extraction over countably many product-chart compacts).

The assembly applies the consumer to the producer's `F` with `μ = κ ∘ κ'`. The consumer is
itself proved (`spaceTimeCoordLimit_of_joint`) from the joint limit in product charts,
`SpaceTimeCoordJointLimitStatement` (b1), by restriction to time slices; so
`centredLimitTieSpaceTimeSlice_of_family_joint` closes the frozen statement over (a) and (b1).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`LimitRowWindowNashTransfer`, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time
nullity, `prop161_frontier`, `cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, 15.80 Gen
file, or 7a-1/3/4/5 statement appears.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The space-time coordinate family -/

/-- **A space-time coordinate family over `(N, (g_s))` on the window `(a, b)`** (Bamler II
Theorem 9.31, read through scalar coordinates `yy`). Space-time maps `map i : N × ℝ → Mᵢ`
(row `X (φ i)`, the second factor the shifted time), defined on open domains exhausting
`N × (a, b)`, such that

* every time slice `s ∈ (a, b)` carries a slice convergence `slice s` onto `(N, g_s)` whose
  charts are `map i (·, s)`;
* the coordinates `uᵢⱼ(q, s) = yy (φ i) j (Tᵢ + s) (map i (q, s))` are smooth on the domains;
* in every product chart `ch × id`, on every compact subset of `ch.target × (a, b)`, each jet of
  `uᵢⱼ ∘ (ch.symm × id)` is eventually bounded uniformly in `i`.

Because the coordinates are eventually smooth on a neighbourhood of every such compact (the
domains are open and exhaust), the jet bounds are bounds on genuine derivatives. -/
structure SpaceTimeCoordFamily {Y : ℝ} (X : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) {d : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (g : ℝ → SmoothRiemannianMetric (𝓡 d) N) {k : ℕ}
    (yy : ∀ i, Fin k → ℝ → (X i).M → ℝ) (a b : ℝ) where
  /-- The open space-time domains. -/
  domain : ℕ → Set (N × ℝ)
  domain_open : ∀ i, IsOpen (domain i)
  /-- The domains exhaust `N × (a, b)`. -/
  exhausts : ∀ K : Set (N × ℝ), IsCompact K → K ⊆ univ ×ˢ Ioo a b →
    ∀ᶠ i in atTop, K ⊆ domain i
  /-- The space-time maps into the rows. -/
  map : ∀ i, N × ℝ → (X (φ i)).M
  /-- The time slices are slice convergences. -/
  slice : ∀ s ∈ Ioo a b, SliceConvergence X φ s (g s)
  slice_chart : ∀ s (hs : s ∈ Ioo a b) i q, (slice s hs).chart i q = map i (q, s)
  /-- The pulled-back coordinates are smooth on the domains. -/
  coord_smooth : ∀ i j, ContMDiffOn ((𝓡 d).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
    (fun x : N × ℝ => yy (φ i) j ((X (φ i)).T + x.2) (map i x)) (domain i)
  /-- Uniform jet bounds of the pulled-back coordinates in every product chart. -/
  coord_bounded : ∀ j, ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin d)) N,
    ∀ K : Set (EuclideanSpace ℝ (Fin d) × ℝ), IsCompact K → K ⊆ ch.target ×ˢ Ioo a b →
    ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x : EuclideanSpace ℝ (Fin d) × ℝ =>
        yy (φ i) j ((X (φ i)).T + x.2) (map i (ch.symm x.1, x.2))) x‖ ≤ C

/-! ## The children -/

/-- **Child (b1): the joint limit in product charts** (generic; Bamler III around lines
7125–7140, `Lem_conv_P_star`: "after passing to a subsequence, the `yᵢ` converge in `C^∞_loc`
on `ℛ`"). For every space-time coordinate family `F` on `(a, b)` and every strictly increasing
`μ`, there are a strictly increasing `κ''` and `Ψ : Fin k → N → ℝ → ℝ`, jointly smooth on
`N × (a, b)`, such that in every product chart `ch × id` the pulled-back coordinates
`uᵢ ∘ (ch.symm × id)` converge along `μ ∘ κ''` to `Ψ ∘ (ch.symm × id)` in `C^∞` on the compact
subsets of `ch.target × (a, b)`.

*Why true (route).* `N × (a, b)` is σ-compact, so countably many product charts and compact
convex boxes in their targets cover it. On each box the maps `uᵢ ∘ (ch.symm × id)` are
eventually smooth on a neighbourhood (`exhausts`, `domain_open`, `coord_smooth`) with every jet
eventually bounded (`coord_bounded`); `exists_common_smooth_closed_set_limits`
(`CommonSmoothClosedSets.lean`) gives one subsequence of `μ` along which all jets converge
uniformly on all boxes. The box limits are limits of the one sequence `uᵢ`, so they agree on
overlaps and glue to `Ψ` (`exists_global_limit_of_local_uniform_limits`), which is smooth in
every product chart. For an arbitrary atlas chart `ch` and compact `K ⊆ ch.target × (a, b)`,
`K` is covered by finitely many box interiors, and the chart change is a fixed smooth map, so
the convergence transfers (`mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth`,
`mapCInfConvergenceOnCompacts_of_eventual_uniform_jets`). Size: 300–400 lines.

*Refute verdict (adversarial).* Not vacuous: `N = ℝ⁴` flat, `map i (q, s) = q` into flat
static rows, linear `yy`; `Ψ` is the linear limit. Junk values: the jet bounds are read only on
compacts inside `ch.target × (a, b)`, where the coordinates are eventually smooth on a
neighbourhood, so `iteratedFDeriv` is not a junk zero; the conclusion is likewise read on such
compacts against a limit smooth there. Subsequence order: along `μ ∘ κ''`, a subsequence of
`μ`; bounds along the full sequence imply bounds along `μ`. One `κ''` serves every chart and
every coordinate index. Quantifier order: universal in `F` and `μ`; existential in `κ''` and
`Ψ` only. -/
def SpaceTimeCoordJointLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (d : ℕ) (N : Type u) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : ℝ → SmoothRiemannianMetric (𝓡 d) N) (k : ℕ)
    (yy : ∀ i, Fin k → ℝ → (X i).M → ℝ) (a b : ℝ) (F : SpaceTimeCoordFamily X φ g yy a b)
    (μ : ℕ → ℕ), StrictMono μ →
    ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧ ∃ Ψ : Fin k → N → ℝ → ℝ,
      (∀ j, ContMDiffOn ((𝓡 d).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ j))
        (univ ×ˢ Ioo a b)) ∧
      ∀ j, ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin d)) N,
        MapCInfConvergenceOnCompacts (ch.target ×ˢ Ioo a b)
          (fun i (x : EuclideanSpace ℝ (Fin d) × ℝ) =>
            yy (φ (μ (κ'' i))) j ((X (φ (μ (κ'' i)))).T + x.2)
              (F.map (μ (κ'' i)) (ch.symm x.1, x.2)))
          (fun x => Ψ j (ch.symm x.1) x.2)

/-- **Smoothness in a product chart.** A function on `N × ℝ` smooth at `(ch.symm x₁, x₂)` is,
read in the product chart `ch × id`, smooth at `x` (for `x₁ ∈ ch.target`). -/
theorem contDiffAt_chart_prod_of_contMDiffAt {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {ch : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {f : N × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d) × ℝ} (hx : x.1 ∈ ch.target)
    (hf : ContMDiffAt ((𝓡 d).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (ch.symm x.1, x.2)) :
    ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) × ℝ => f (ch.symm x.1, x.2)) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) (𝓡 d) ∞
      (fun x : EuclideanSpace ℝ (Fin d) × ℝ => ch.symm x.1) x :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch)).contMDiffAt
      (ch.open_target.mem_nhds hx)).comp x contDiff_fst.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x : EuclideanSpace ℝ (Fin d) × ℝ => x.2) x :=
    contDiff_snd.contMDiff.contMDiffAt
  exact (hf.comp x (h1.prodMk h2)).contDiffAt

/-- **Jets of a time slice are bounded by the space-time jets.** For `D` smooth on an open
`U ∋ (z, s)`, every jet of `z ↦ D(z, s)` at `z` has norm at most that of `D` at `(z, s)`. -/
theorem norm_iteratedFDeriv_timeSlice_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : V × ℝ → W} {U : Set (V × ℝ)} (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ D U) {z : V} {s : ℝ} (hz : (z, s) ∈ U) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun z => D (z, s)) z‖ ≤ ‖iteratedFDeriv ℝ r D (z, s)‖ := by
  set g : V →L[ℝ] V × ℝ := ContinuousLinearMap.inl ℝ V ℝ
  set D' : V × ℝ → W := fun w => D (w + (0, s))
  set U' : Set (V × ℝ) := (fun w => w + ((0 : V), s)) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_id.add continuous_const)
  have hgU' : IsOpen (g ⁻¹' U') := hU'.preimage g.continuous
  have hgz : g z + ((0 : V), s) = (z, s) := by simp [g]
  have hzU' : g z ∈ U' := by
    change g z + ((0 : V), s) ∈ U
    rw [hgz]
    exact hz
  have hD' : ContDiffOn ℝ ∞ D' U' :=
    hD.comp (contDiff_id.add contDiff_const).contDiffOn (fun w hw => hw)
  have hfun : (fun z => D (z, s)) = D' ∘ g := by
    funext z
    simp [D', g]
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right g hD' hU'.uniqueDiffOn
    hgU'.uniqueDiffOn hzU' (i := r) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen r hgU' hzU', iteratedFDerivWithin_of_isOpen r hU' hzU']
    at hcomp
  rw [hfun, hcomp]
  have hD'' : iteratedFDeriv ℝ r D' (g z) = iteratedFDeriv ℝ r D (z, s) := by
    rw [← hgz]
    exact iteratedFDeriv_comp_add_right r _ _
  rw [hD'']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hg1 : ∏ _i : Fin r, ‖g‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ V ℝ)
  calc ‖iteratedFDeriv ℝ r D (z, s)‖ * ∏ _i : Fin r, ‖g‖
      ≤ ‖iteratedFDeriv ℝ r D (z, s)‖ * 1 := by gcongr
    _ = ‖iteratedFDeriv ℝ r D (z, s)‖ := mul_one _

/-- **Child (b): the joint limit of a space-time coordinate family** (generic; Bamler III
around lines 7125–7140, `Lem_conv_P_star`: "after passing to a subsequence, the `yᵢ` converge
in `C^∞_loc` on `ℛ`"). For every space-time coordinate family `F` on `(a, b)` and every strictly
increasing `μ`, there are a strictly increasing `κ''` and `Ψ : Fin k → N → ℝ → ℝ`, jointly
smooth on `N × (a, b)`, such that for every `s ∈ (a, b)` the slice `Ψ(·, s)` is a coordinate
limit of `yy` on the family's own slice convergence `F.slice s` along `μ ∘ κ''`.

*Why true (route).* `N × (a, b)` is σ-compact, so countably many product charts `ch × id` and
compact convex boxes in their targets cover it. On each box the maps `uᵢ ∘ (ch.symm × id)` are
eventually smooth on a neighbourhood (`exhausts`, `domain_open`, `coord_smooth`) with every jet
eventually bounded (`coord_bounded`); `exists_common_smooth_closed_set_limits`
(`CommonSmoothClosedSets.lean`) gives one subsequence of `μ` along which all jets converge
uniformly on all boxes. The box limits agree on overlaps (they are limits of one sequence
`uᵢ`, `exists_global_limit_of_local_uniform_limits`), so they glue to `Ψ`, smooth in every
product chart. For a slice `s` and an atlas chart `ch` of `N`, a compact `K ⊆ ch.target` gives
the compact `K × {s}`; restricting jets along `x ↦ (x, s)` (a norm-`≤ 1` affine inclusion)
turns joint `C^∞` convergence into the slice convergence demanded by
`SliceConvergence.CoordinateLimit` (`slice_chart` identifies the slice charts with
`map i (·, s)`). Size: 300–450 lines. Split done: (b1) `SpaceTimeCoordJointLimitStatement`,
the joint limit in product charts (open); (b2) its slice restrictions, proved here
(`spaceTimeCoordLimit_of_joint`).

*Refute verdict (adversarial).* Not vacuous: `N = ℝ⁴` flat, `map i (q, s) = q` into flat
static rows, linear `yy`; `Ψ` is the linear limit. Junk values: the jet bounds are read only on
compacts inside `ch.target × (a, b)`, where the coordinates are eventually smooth on a
neighbourhood, so `iteratedFDeriv` is not a junk zero. Subsequence order: the conclusion is
along `μ ∘ κ''`, a subsequence of `μ`, and bounds along the full sequence imply bounds along
`μ`; the same `κ''` serves every slice (one extraction, not one per slice). Quantifier order:
universal in `F` and `μ`, existential in `κ''` and `Ψ` only; the slices used are `F.slice s`
themselves, so no choice of charts is made here and no isometry twist can occur. -/
def SpaceTimeCoordLimitStatement (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (d : ℕ) (N : Type u) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : ℝ → SmoothRiemannianMetric (𝓡 d) N) (k : ℕ)
    (yy : ∀ i, Fin k → ℝ → (X i).M → ℝ) (a b : ℝ) (F : SpaceTimeCoordFamily X φ g yy a b)
    (μ : ℕ → ℕ), StrictMono μ →
    ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧ ∃ Ψ : Fin k → N → ℝ → ℝ,
      (∀ j, ContMDiffOn ((𝓡 d).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ j))
        (univ ×ˢ Ioo a b)) ∧
      ∀ s (hs : s ∈ Ioo a b), (F.slice s hs).CoordinateLimit yy (μ ∘ κ'') (fun j q => Ψ j q s)

/-- **Child (b) from child (b1): slice restriction.** The joint `C^∞` convergence in product
charts restricts to each time slice: a compact `K ⊆ ch.target` gives the compact `K × {s}`,
the coordinates are eventually smooth on a compact neighbourhood of it (`exhausts`,
`domain_open`, `coord_smooth`), and the jets of `z ↦ D(z, s)` are bounded by those of `D`
(`norm_iteratedFDeriv_timeSlice_le`). -/
theorem spaceTimeCoordLimit_of_joint (hB1 : SpaceTimeCoordJointLimitStatement.{u} E) :
    SpaceTimeCoordLimitStatement.{u} E := by
  intro Y X φ d N _ _ _ _ _ g k yy a b F μ hμ
  obtain ⟨κ'', hκ'', Ψ, hsm, hconv⟩ := hB1 Y X φ d N g k yy a b F μ hμ
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (N × ℝ)) := isOpen_univ.prod isOpen_Ioo
  refine ⟨κ'', hκ'', Ψ, hsm, fun s hs => ⟨fun j => ?_, fun j ch hch => ?_⟩⟩
  · have hin : ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞ (fun q : N => (q, s)) :=
      contMDiff_id.prodMk contMDiff_const
    intro q
    exact ((hsm j).contMDiffAt (hopen.mem_nhds ⟨mem_univ _, hs⟩)).comp q (hin q)
  intro K hK hKt p
  set σ : EuclideanSpace ℝ (Fin d) × ℝ → N × ℝ := fun x => (ch.symm x.1, x.2)
  have hKs : IsCompact (K ×ˢ ({s} : Set ℝ)) := hK.prod isCompact_singleton
  have hKsW : K ×ˢ ({s} : Set ℝ) ⊆ ch.target ×ˢ Ioo a b := by
    rintro ⟨x, t⟩ ⟨hx, rfl⟩
    exact ⟨hKt hx, hs⟩
  obtain ⟨Lc, hLc, hKL, hLW⟩ := exists_compact_between hKs
    (ch.open_target.prod isOpen_Ioo) hKsW
  have hσc : ContinuousOn σ Lc :=
    ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => (hLW hx).1).prodMk
      continuous_snd.continuousOn)
  have hσL : σ '' Lc ⊆ univ ×ˢ Ioo a b := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_univ _, (hLW hx).2⟩
  have hev : ∀ᶠ n in atTop, σ '' Lc ⊆ F.domain (μ (κ'' n)) :=
    (hμ.comp hκ'').tendsto_atTop.eventually (F.exhausts _ (hLc.image_of_continuousOn hσc) hσL)
  set Gl : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun x => Ψ j (ch.symm x.1) x.2
  have hGl : ContDiffOn ℝ ∞ Gl (interior Lc) := by
    intro x hx
    have hxW := hLW (interior_subset hx)
    refine (contDiffAt_chart_prod_of_contMDiffAt hch hxW.1
      (f := Function.uncurry (Ψ j)) ?_).contDiffWithinAt
    exact (hsm j).contMDiffAt (hopen.mem_nhds ⟨mem_univ _, hxW.2⟩)
  set G : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun n x =>
    yy (φ (μ (κ'' n))) j ((X (φ (μ (κ'' n)))).T + x.2) (F.map (μ (κ'' n)) (ch.symm x.1, x.2))
  have hGs : ∀ n, σ '' Lc ⊆ F.domain (μ (κ'' n)) → ContDiffOn ℝ ∞ (G n) (interior Lc) := by
    intro n hn x hx
    have hxW := hLW (interior_subset hx)
    have hdom : σ x ∈ F.domain (μ (κ'' n)) := hn ⟨x, interior_subset hx, rfl⟩
    refine (contDiffAt_chart_prod_of_contMDiffAt hch hxW.1
      (f := fun x : N × ℝ => yy (φ (μ (κ'' n))) j ((X (φ (μ (κ'' n)))).T + x.2)
        (F.map (μ (κ'' n)) x)) ?_).contDiffWithinAt
    exact (F.coord_smooth (μ (κ'' n)) j).contMDiffAt
      ((F.domain_open (μ (κ'' n))).mem_nhds hdom)
  intro ε hε
  obtain ⟨k0, hk0⟩ := hconv j ch hch _ hKs hKsW p ε hε
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp hev
  refine ⟨max k0 n0, fun n hn r hr z hz => ?_⟩
  have hzL : (z, s) ∈ interior Lc := hKL ⟨hz, rfl⟩
  have hD : ContDiffOn ℝ ∞ (fun x => G n x - Gl x) (interior Lc) :=
    (hGs n (hn0 n (le_of_max_le_right hn))).sub hGl
  have h1 := norm_iteratedFDeriv_timeSlice_le isOpen_interior hD hzL r
  have h2 := hk0 n (le_of_max_le_left hn) r hr (z, s) ⟨hz, rfl⟩
  unfold mapDerivNorm at h2 ⊢
  simp only [Function.comp_apply, F.slice_chart]
  exact h1.trans h2

/-- **Child (a): the space-time chart family of the centred limit, with the reach** (Bamler III
around lines 7125–7140, `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`; Bamler II
Theorem 9.31). With all binders of `CentredLimitTieSpaceTimeSliceStatement`: there are `ε > 0`
with `[-1/2 - ε, -1/2 + ε] ⊆ c.times` and one space-time coordinate family `F` over
`(c.Carrier, g')` on `(-1/2 - ε, -1/2 + ε)` for the forward rows and the normalized splitting
coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))`, whose maps at time `-1/2` reach the chart: for every `q'`,
`F.map (κ ∘ κ' n) (q', -1/2)` converges within `C`, along `κ ∘ κ'`, to `c(q', -1/2)`.

*Why true (route).* `-1/2` is an interior chart time, so some `ε ∈ (0, 1/2)` has
`[-1/2 - ε, -1/2 + ε] ⊆ c.times ⊆ (-∞, 0]`. Bamler II Theorem 9.31 applied to the `𝔽`-limit
`C` (`IsLimitRowSlabLimit`) gives time-preserving maps of an exhaustion of the regular part
into the rows with `C^∞_loc` convergence of the metrics and of the time vector field; on the
chart image `c(c.Carrier × (-1/2 - ε, -1/2 + ε)) ⊆ ℛ` they give `map i`, and a point `x` of `ℛ`
is the within-`C` limit of `map i (x)` along the whole sequence, hence along `κ ∘ κ'` (the
reach). Each time slice, with the curvature-radius and kernel floors of `limitRowSliceEngine`,
is a `SliceConvergence` (row times `zᵢ + 1/2 + s` with `s < 0` inside the regular slab of
`CentredPastRows.limitRow`). The coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` are smooth heat solutions
on `[zᵢ - δᵢ⁻¹, zᵢ + 1]` (`CentredPastRows.smooth`, `heat`); they are bounded on compacts
(`Lem_splitting_map_HE_control_beyond`: the image points stay at bounded `P*`-distance from the
centre `(pᵢ, zᵢ)`, which converges within `C` to `c₀(q₀, -1/2)` by `hconv`), and interior
parabolic estimates for the pulled-back heat equation, whose coefficients converge smoothly,
bound every jet. Size: beyond 400 lines. Next split: (a1) the space-time maps with slices and
reach (Theorem 9.31 with the floors); (a2) the jet bounds, universal over (a1)'s maps together
with their time-field convergence.

*Refute verdict (adversarial).* Not vacuous: static flat `ℝ⁴` rows, `c` the identity chart of
the flat limit, `map i` the identity, linear `y`. The reach is asserted only for the produced
`F`, together with it (for an arbitrary slice convergence it is false: its charts may be
twisted by an isometry of `g'_{-1/2}`); the consumer (b) is universal over families, so `F`
is obtained once and passed on. Subsequence order: the reach is along `κ ∘ κ'` itself, which is
the order the tie of the assembly needs; the jet bounds are along the full sequence (`∀ᶠ i`).
Junk values: jets are read on compacts inside open sets where the coordinates are eventually
smooth; row times `zᵢ + 1/2 + s` with `s ∈ (-1/2 - ε, -1/2 + ε)`, `ε < 1/2`, lie inside
`[zᵢ - δᵢ⁻¹, zᵢ + 1/2)`, where `y` is smooth. Quantifier order: universal in `κ'` and `c`, as in
the parent; `ε` and `F` may depend on all binders. -/
def CentredLimitSpaceTimeChartFamilyStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 →
      ∃ ε : ℝ, 0 < ε ∧ Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ c.times ∧
        ∃ F : SpaceTimeCoordFamily (h.limitRow Y hent) φ c.metric
            (centredPoleCoords B y (fun i => (z i).time) p) (-1 / 2 - ε) (-1 / 2 + ε),
          ∀ q' : c.Carrier, CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
            (fun n => F.map ((κ ∘ κ') n) (q', -1 / 2)) (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-! ## The assembly -/

/-- **Child 7a-2(i)′ over the chart family and the joint limit.** The producer (a) gives `ε`,
one family `F` and its reach at `-1/2`; the consumer (b), applied to that `F` along
`κ ∘ κ'`, gives `κ''` and `Ψ`. The slice convergence at `-1/2` is `F.slice (-1/2)`, whose
charts are `F.map i (·, -1/2)` (`slice_chart`), so the reach transfers; every slice
`s ∈ (-1/2 - ε, -1/2)` uses `F.slice s` along `κ ∘ κ' ∘ κ''`. -/
theorem centredLimitTieSpaceTimeSlice_of_children
    (hA : CentredLimitSpaceTimeChartFamilyStatement.{u} E)
    (hB : SpaceTimeCoordLimitStatement.{u} E) :
    CentredLimitTieSpaceTimeSliceStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv
    κ' hκ' c hc hci hcd _
  obtain ⟨ε, hε, hsub, F, hreach⟩ := hA hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv κ' hκ' c hc hci hcd
  obtain ⟨κ'', hκ'', Ψ, hsm, hcl⟩ := hB Y (h.limitRow Y hent) φ c.dim c.Carrier c.metric 2
    _ _ _ F (κ ∘ κ') (hκ.comp hκ')
  have hm : (-1 / 2 : ℝ) ∈ Ioo (-1 / 2 - ε) (-1 / 2 + ε) := ⟨by linarith, by linarith⟩
  refine ⟨Ψ, ε, hε, hsub, hsm, ⟨F.slice _ hm, fun q' => ?_, κ'', hκ'', hcl _ hm⟩,
    fun s hs => ⟨F.slice s ⟨hs.1, by linarith [hs.2]⟩, (κ ∘ κ') ∘ κ'',
      (hκ.comp hκ').comp hκ'', hcl _ _⟩⟩
  have hfun : (fun n => (F.slice _ hm).chart ((κ ∘ κ') n) q') =
      fun n => F.map ((κ ∘ κ') n) (q', -1 / 2) :=
    funext fun n => F.slice_chart _ hm _ q'
  rw [hfun]
  exact hreach q'

/-- **Child 7a-2(i)′ over the chart family (a) and the joint limit in product charts (b1).**
Child (b) is proved from (b1) by slice restriction (`spaceTimeCoordLimit_of_joint`). -/
theorem centredLimitTieSpaceTimeSlice_of_family_joint
    (hA : CentredLimitSpaceTimeChartFamilyStatement.{u} E)
    (hB1 : SpaceTimeCoordJointLimitStatement.{u} E) :
    CentredLimitTieSpaceTimeSliceStatement.{u} E :=
  centredLimitTieSpaceTimeSlice_of_children hA (spaceTimeCoordLimit_of_joint hB1)

end RicciFlow.Bamler.Structure
