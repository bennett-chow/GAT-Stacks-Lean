/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTail
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialChart
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceGlueChart
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoStar
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowFloorPointsCloseProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMapsSliceCaptureProof
import RicciFlow.Analysis.Heat.SmoothKernelLipschitzLocal

/-! # The subsequential bad-row slice convergence, directly over two named children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430, (a), (c), (f)); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 and
Theorem 15.45(c)′ (`ℛ ⊆ ℛ*`).

`codimTwoBadRowSliceConvergenceAlong_of_children` proves the frozen
`CodimTwoBadRowSliceConvergenceAlongStatement E n` (`CodimTwoBadRowSliceConvergence.lean`)
without the whole-sequence or tail statements. Given `s`, it takes the proved glued maps of
Theorem 9.31 with exhaustion and part (c) (`limitRowSpacetimeGlueAlongTendsto_of_core
limitRowGlueMapsCoreTendsto' limitRowGlueFloorsWorldline`) along `σ = s ∘ (· + N')` on the
window `Ioo (-a - 1) 0`, where `N'` puts `-a` into every slab; the further subsequence is
`ψ = (· + N') ∘ ns`. The slice convergence `L` is the slice at `-a` of these maps
(`LimitRowSpacetimeMapsAlong'.sliceConvergenceAlong`, the construction of
`LimitRowSpacetimeMapsAlong'.sliceConvergence` (`CodimTwoBadRowSliceGlueChart.lean`) for maps
along any `κ` instead of `κ = id`), the potential is
the explicit `f∞ = -log((4πa)^{n/2} v^∞)` (`rowSliceGlueLimitPotentialGen`, smooth since
`v^∞ > 0` on `ℛ*`, `limitRowStarDensityPos`).

* Clause (3) (Theorem 9.31(c), forward) is the point clause of the maps, reindexed.
* Clause (4) (Theorem 9.31(c), converse) needs **no floor on the given points**: the
  floors are put on the other sequence, the images `ψ_k(z)`, which carry them by the
  curvature-radius and kernel floors of the maps on the compact `{z} ⊆ ℛ*`. Then
  `limitRowFloorPointsClose'` (row distance → 0 for two sequences with a common limit, floor
  on one of them) and the slice capture `limitRowSpacetimeMapsSliceCapture` give the
  preimages.

The two named children, both stated for glued maps along an arbitrary subsequence:

* `CodimTwoBadRowGluePotentialAlongStatement E n` (clause (1)): the potentials at `Tᵢ - a`
  read through the slices of the maps converge in `C^∞_loc` to `f∞`;
* `CodimTwoBadRowSliceMassAlongStatement E n` (clause (2)): `(4πa)^{-n/2} e^{-f∞} = v^∞` has
  finite mass on `ℛ_{-a}`.

The parent `codimTwoBadRowSliceConvergenceAlong_of_children` uses neither
`LimitRowSpacetimeWholeSequenceStatement'` nor a chart-comparison or uniqueness lemma.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic tools -/

/-- **A sequence realising an eventual property in every neighbourhood.** In a first countable
space, if every neighbourhood `V` of `z` eventually contains a point `z'` with `P k z'`, then
some sequence `zs → z` has `P k (zs k)` eventually. -/
theorem exists_seq_tendsto_of_forall_nhds_eventually_along {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {z : α} {P : ℕ → α → Prop}
    (h : ∀ V ∈ 𝓝 z, ∀ᶠ k in atTop, ∃ z' ∈ V, P k z') :
    ∃ zs : ℕ → α, Tendsto zs atTop (𝓝 z) ∧ ∀ᶠ k in atTop, P k (zs k) := by
  classical
  obtain ⟨V, hV⟩ := (𝓝 z).exists_antitone_basis
  have hN : ∀ m, ∃ N, ∀ k ≥ N, ∃ z' ∈ V m, P k z' := fun m =>
    eventually_atTop.1 (h (V m) (hV.mem m))
  choose N hN using hN
  let g : ℕ → ℕ := fun k => Nat.findGreatest (fun m => ∀ j ≤ m, N j ≤ k) k
  have hg : ∀ k, N 0 ≤ k → N (g k) ≤ k := fun k hk =>
    Nat.findGreatest_spec (P := fun m => ∀ j ≤ m, N j ≤ k) (Nat.zero_le k)
      (fun j hj => by rwa [Nat.le_zero.1 hj]) (g k) le_rfl
  have hgm : ∀ m, ∀ k ≥ m + ∑ j ∈ Finset.range (m + 1), N j, m ≤ g k := by
    intro m k hk
    refine Nat.le_findGreatest (by omega) fun j hj => ?_
    have := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    exact this.trans ((Nat.le_add_left _ m).trans hk)
  have hgood : ∀ k, N 0 ≤ k → ∃ z' ∈ V (g k), P k z' := fun k hk => hN (g k) k (hg k hk)
  let zs : ℕ → α := fun k => if hk : ∃ z' ∈ V (g k), P k z' then hk.choose else z
  have hzs : ∀ k, N 0 ≤ k → zs k ∈ V (g k) ∧ P k (zs k) := fun k hk => by
    simp only [zs]
    split_ifs with h
    · exact h.choose_spec
    · exact absurd (hgood k hk) h
  refine ⟨zs, hV.1.tendsto_right_iff.2 fun m _ => ?_, eventually_atTop.2 ⟨N 0, fun k hk =>
    (hzs k hk).2⟩⟩
  filter_upwards [eventually_ge_atTop (N 0),
    eventually_ge_atTop (m + ∑ j ∈ Finset.range (m + 1), N j)] with k hk hk'
  exact hV.2 (hgm m k hk') (hzs k hk).1

/-! ## The slice convergence of glued maps along any subsequence -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRowSpacetimeMapsAlong'

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {w : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)} {κ : ℕ → ℕ}

/-- **The slice convergence of glued maps along `κ` at the slice `t`** (rows `Z (φ (κ i))`):
domains `ι⁻¹(Uᵢ)`, charts `z ↦ ψᵢ(ι z)`, with `ι` the inclusion of the slice manifold. -/
def sliceConvergenceAlong (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ)
    (t : ℝ) (n : ℕ)
    (hstar : ∀ z : SliceManifold R.flow t n, sliceManifoldInclusion R.flow t n z ∈
      limitRowStar Z φ R C M w hI hIn hcompat) :
    SliceConvergence Z (fun i => φ (κ i)) t (SliceManifold.metric R.flow t n) :=
  have hcont := (isEmbedding_sliceManifoldInclusion R.flow t n).continuous
  have htw : ∀ z : SliceManifold R.flow t n,
      ((sliceManifoldInclusion R.flow t n z).time : ℝ) = t :=
    fun z => SliceManifold.time_val z
  have himg : ∀ K : Set (SliceManifold R.flow t n),
      sliceManifoldInclusion R.flow t n '' K ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
    rintro K _ ⟨z, -, rfl⟩
    exact hstar z
  { domain := fun i => sliceManifoldInclusion R.flow t n ⁻¹' D.domain i
    domain_open := fun i => (D.domain_open i).preimage hcont
    exhausts := fun K hK => (D.exhausts _ (hK.image hcont) (himg K)).mono
      fun i hi z hz => hi ⟨z, hz, rfl⟩
    chart := fun i z => D.map i (sliceManifoldInclusion R.flow t n z)
    chart_smooth := fun i z hz => by
      have hta := z.mem_openTimes_regularChartAt
      have hdz := z.dim_regularChartAt
      have hU : IsOpen (z.regularChartAt.toSliceManifold hta hdz ⁻¹'
          (sliceManifoldInclusion R.flow t n ⁻¹' D.domain i)) :=
        ((D.domain_open i).preimage hcont).preimage
          (z.regularChartAt.continuous_toSliceManifold hta hdz)
      have hpz : z.pointAt ∈ z.regularChartAt.toSliceManifold hta hdz ⁻¹'
          (sliceManifoldInclusion R.flow t n ⁻¹' D.domain i) := by
        rw [mem_preimage, SliceManifold.toSliceManifold_pointAt]
        exact hz
      have h2 : ContMDiffAt (𝓡 z.regularChartAt.dim) 𝓘(ℝ, E) ∞
          ((fun z => D.map i (sliceManifoldInclusion R.flow t n z)) ∘
            z.regularChartAt.toSliceManifold hta hdz) z.pointAt :=
        ((D.slice_smooth z.regularChartAt i t hta.1).mono fun _ hy => hy).contMDiffAt
          (hU.mem_nhds hpz)
      have h3 := SliceManifold.contMDiffAt_of_comp_toSliceManifold _ hta hdz h2
      rw [SliceManifold.toSliceManifold_pointAt] at h3
      exact h3.contMDiffWithinAt
    chart_injOn := fun i z hz z' hz' h =>
      (isEmbedding_sliceManifoldInclusion R.flow t n).injective
        (D.injOn i _ hz _ hz' ((htw z).trans (htw z').symm) h)
    metric_converges := by
      rintro c ⟨φc, ht, hn, a0, rfl⟩ K hKc hK p
      set c₀ := chartAt (EuclideanSpace ℝ (Fin φc.dim)) a0
      set L := (SliceManifold.euclideanCast hn).symm
      have hK' : L '' K ⊆ c₀.target := by
        rintro _ ⟨z, hz, rfl⟩
        exact (sliceManifoldChart_symm_eqGen φc ht hn a0 (hKc hz)).1
      have hconv := D.slice_metric φc t ht.1 c₀ (chart_mem_atlas _ a0) (L '' K) hK'
        (hK.image L.continuous) (fun y _ => hstar (φc.toSliceManifold ht hn (c₀.symm y))) p
      have hsub : coordIso3 L '' (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) ⊆
          (L '' K) ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) := by
        rintro _ ⟨q, ⟨hz, hv, hw⟩, rfl⟩
        refine ⟨mem_image_of_mem L hz, ?_, ?_⟩
        · change L q.2.1 ∈ Metric.closedBall 0 1
          rw [mem_closedBall_zero_iff, L.norm_map]
          exact mem_closedBall_zero_iff.1 hv
        · change L q.2.2 ∈ Metric.closedBall 0 1
          rw [mem_closedBall_zero_iff, L.norm_map]
          exact mem_closedBall_zero_iff.1 hw
      have h1 := MapCPConvergenceOn.comp_linearIsometryEquivGen (coordIso3 L)
        (K := K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) (hconv.mono_set hsub)
      refine h1.congr_eventually
        (U := (φc.sliceManifoldChart ht hn a0).target ×ˢ univ)
        ((φc.sliceManifoldChart ht hn a0).open_target.prod isOpen_univ) ?_
        (Eventually.of_forall fun i q hq => ?_) fun q hq => ?_
      · rintro q ⟨hq, -⟩
        exact ⟨hKc hq, mem_univ _⟩
      · exact rowSliceMetricCoord_sliceManifoldChart φc ht hn a0 _ _ hq.1
      · exact sliceMetricCoord_sliceManifoldChart φc ht hn a0 hq.1
    radius_lower := fun K hK => by
      obtain ⟨r, hr, h⟩ := D.radius_lower _ (hK.image hcont) (himg K)
      refine ⟨r, hr, h.mono fun i hi z hz => ?_⟩
      have := hi _ ⟨z, hz, rfl⟩
      rwa [htw] at this
    density_lower := fun K hK => by
      obtain ⟨η, hη, c, hc, h⟩ := D.density_lower _ (hK.image hcont) (himg K)
      refine ⟨η, hη, c, hc, h.mono fun i hi σ hσ z hz => ?_⟩
      have := hi σ hσ _ ⟨z, hz, rfl⟩
      rwa [htw] at this }

end LimitRowSpacetimeMapsAlong'

/-! ## The children -/

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **Child (the potentials converge to `f∞` through the slices of glued maps along any
subsequence; Bamler II Theorem 9.31(a), (f)).** Along an `𝔽`-limit `(φ, R, C)` of bad rows with
tolerances tending to zero, at an age `a ∈ (1, 2)`, for a window `Ioo w 0 ∋ -a` on which
`Setting` holds and glued maps `D` along any subsequence `κ` whose `ℛ*` contains the slice
`ℛ_{-a} = SliceManifold R.flow (-a) n`, the potentials `fᵢ = (X (φ (κ i))).potential` at
`Tᵢ - a`, read through `z ↦ ψᵢ(ι z)`, converge in `C^∞` on compacta of every atlas chart of
`ℛ_{-a}` to `f∞ = -log((4πa)^{n/2} v^∞)` (`rowSliceGlueLimitPotentialGen`).

Why true. `fᵢ(ψᵢ(ι z)) = -log Kᵢ(pᵢ, Tᵢ; ψᵢ(ι z), Tᵢ - a) - (n/2) log(4πa)` (`dim E = n`).
By `density_joint` of `D`, read at the fixed chart time `-a`, `Kᵢ(pᵢ, Tᵢ; ψᵢ(c(·, -a)), Tᵢ - a)`
converges in `C^∞` on compacta to `D.densityLimit`, which equals `v^∞` on chart slices (both
are continuous densities of `ν^∞_{-a}` against `dg^∞_{-a}`, `density_eq` and
`limitRowStarDensity_density_eq`), exactly as in the proved
`rowSliceGluePotentialSliceDensityGen` (whose argument uses only the fields of `D` and the
smoothness of the row kernels before the pole time). The slice time is exactly `Tᵢ - a`, so no
time-variation step is needed. `v^∞ > 0` on `ℛ*` (`limitRowStarDensityPos`) and the kernel floor
`density_lower` keep `-log` smooth with uniform bounds, and atlas charts of `ℛ_{-a}` are slice
charts of regular charts read through a fixed linear isometry. Nothing depends on `κ = id`. -/
def CodimTwoBadRowGluePotentialAlongStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      ∀ hRC : IsBadRowSlabLimit X φ R C, ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (w : ℝ) (M : ℕ), w < -a →
      (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w))
        (κ : ℕ → ℕ), StrictMono κ →
      ∀ D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat κ,
      (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceManifoldInclusion R.flow (-a) n z ∈
        limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) →
      ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) (MetricFlow.SliceManifold R.flow (-a) n),
        MapCInfConvergenceOnCompacts c.target
          (fun i z => (X (φ (κ i))).potential ((X (φ (κ i))).T - a)
            (D.map i (sliceManifoldInclusion R.flow (-a) n (c.symm z))))
          (fun z => rowSliceGlueLimitPotentialGen R hRC.2.1 a n (c.symm z))

variable (E) in
/-- **Child (finite mass of the limit density on `ℛ_{-a}`; Bamler II Theorem 9.31(a), (f)).**
Along an `𝔽`-limit `(φ, R, C)` of bad rows with tolerances tending to zero, at an age
`a ∈ (1, 2)`, the density `(4πa)^{-n/2} e^{-f∞}` of the explicit limit potential
`f∞ = -log((4πa)^{n/2} v^∞)` has finite integral on `ℛ_{-a}` against the slice volume.

Why true. On `ℛ_{-a} ⊆ ℛ*` we have `v^∞ > 0` (`limitRowStarDensityPos`), so
`(4πa)^{-n/2} e^{-f∞} = v^∞` (`heatNormalizationGen_mul_exp_neg_rowSliceGlueLimitPotentialGen`).
In every regular chart `c` with `-a` relatively interior to its times,
`dν^∞_{-a} = v^∞ dg^∞_{-a}` on the chart slice (`limitRowStarDensity_density_eq`); covering the
second countable `ℛ_{-a}` by countably many disjoint measurable pieces of chart slices and
summing, `∫_{ℛ_{-a}} v^∞ dg^∞_{-a} = ν^∞_{-a}(ℛ_{-a}) ≤ ν^∞_{-a}(𝒳_{-a}) = 1 < ⊤`. -/
def CodimTwoBadRowSliceMassAlongStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      ∀ hRC : IsBadRowSlabLimit X φ R C, ∀ a ∈ Ioo (1 : ℝ) 2,
      haveI := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
      (∫⁻ z, badRowSliceDensity n a (rowSliceGlueLimitPotentialGen R hRC.2.1 a n) z
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
            (MetricFlow.SliceManifold R.flow (-a) n)
            (MetricFlow.SliceManifold.metric R.flow (-a) n)) ≠ ⊤

/-! ## The parent -/

/-- **The subsequential bad-row slice convergence over its two children.** -/
theorem codimTwoBadRowSliceConvergenceAlong_of_children {n : ℕ}
    (hpot : CodimTwoBadRowGluePotentialAlongStatement.{u} E n)
    (hmass : CodimTwoBadRowSliceMassAlongStatement.{u} E n) :
    CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha s hs
  have ha0 : 0 < a := zero_lt_one.trans ha.1
  have hR : R.times = Iic 0 := hRC.2.1
  have hZ : IsLimitRowSlabLimit (fun i => (X i).toLimitRow) φ R C :=
    isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have htolZ : Tendsto (fun i => ((X i).toLimitRow).tolerance) atTop (𝓝 0) := htol
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htolZ hZ (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  -- past `N'`, every slab contains `-a`
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (eventually_shiftStart_le htol ha0)
  have hσ : StrictMono (fun i => s (i + N')) := hs.comp (strictMono_id.add_const N')
  obtain ⟨ns, hns, D, hexh, hpt⟩ := limitRowSpacetimeGlueAlongTendsto_of_core
    limitRowGlueMapsCoreTendsto'.{u} limitRowGlueFloorsWorldline.{u} Y
    (fun i => (X i).toLimitRow) htolZ φ R C hZ (-a - 1) N hlt hS hI hIn hcompat _ hσ
  have hψ : StrictMono (fun i => ns i + N') := fun i j h => Nat.add_lt_add_right (hns h) N'
  have hsψ : StrictMono (fun i => s (ns i + N')) := hs.comp hψ
  have htw : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      ((sliceManifoldInclusion R.flow (-a) n z).time : ℝ) = -a :=
    fun z => MetricFlow.SliceManifold.time_val z
  have hwin : -a ∈ Ioo (-a - 1) 0 := ⟨by linarith, by linarith⟩
  have hreg : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      sliceManifoldInclusion R.flow (-a) n z ∈ R.flow.regularPart :=
    fun z => (z : R.flow.regularPart).2
  have hstar : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      sliceManifoldInclusion R.flow (-a) n z ∈
        limitRowStar (fun i => (X i).toLimitRow) φ R C N (-a - 1) hI hIn hcompat := by
    intro z
    have hK := hexh {sliceManifoldInclusion R.flow (-a) n z} isCompact_singleton
      (singleton_subset_iff.2 (hreg z)) (by
        rintro _ rfl
        rw [htw z]
        exact hwin)
    obtain ⟨i, hi⟩ := hK.exists
    exact D.domain_subset i (hi rfl)
  -- the slab of every row along `σ ∘ ns` contains `-a`
  have hslab : ∀ k, -a ∈ Ico ((X (φ (s (ns k + N')))).toLimitRow.shiftStart) 0 := by
    intro k
    refine ⟨hN' _ ?_, by linarith⟩
    exact (Nat.le_add_left N' (ns k)).trans ((hRC.1.comp hs).id_le (ns k + N'))
  -- the point clause at the constant time `-a`
  have hpt' : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      LimitRowAlongPointsConverge (Z := fun i => (X i).toLimitRow) C (fun i => s (ns i + N'))
        (fun _ => -a)
        (fun k => D.map k (sliceManifoldInclusion R.flow (-a) n z))
        (sliceManifoldInclusion R.flow (-a) n z) := fun z =>
    hpt _ (hreg z) (by rw [htw z]; exact hwin) (fun _ => -a)
      (by rw [htw z]; exact tendsto_const_nhds) hslab
  -- the potential
  have hpos : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      0 < limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z) := fun z =>
    limitRowStarDensityPos Y (fun i => (X i).toLimitRow) htolZ φ R C hZ (-a - 1) N hlt hS hI
      hIn hcompat _ (hstar z)
  have hf := contMDiff_rowSliceGlueLimitPotentialGen R hR ha0 n hpos
  have hfconv := hpot hdim Y X htol φ R C hRC a ha (-a - 1) N (by linarith) hlt hS hI hIn
    hcompat _ hsψ D hstar
  have hv := hmass hdim Y X htol φ R C hRC a ha
  refine ⟨fun i => ns i + N', hψ, D.sliceConvergenceAlong (-a) n hstar,
    rowSliceGlueLimitPotentialGen R hR a n, ⟨hf, hfconv⟩, hv, fun κ hκ z => ?_,
    fun κ hκ x z hc => ?_⟩
  · -- clause (3): Theorem 9.31(c), forward
    obtain ⟨xs, hxs, hcv⟩ := hpt' z
    exact ⟨fun k => xs (κ k), fun k => hxs (κ k), pointConvergesWithin_reindex_comp hκ hcv⟩
  · -- clause (4): Theorem 9.31(c), converse; the floors sit on the images `ψ_k(z)`
    subst hdim
    have hK1 : IsCompact {sliceManifoldInclusion R.flow (-a) (Module.finrank ℝ E) z} :=
      isCompact_singleton
    have hK2 : {sliceManifoldInclusion R.flow (-a) (Module.finrank ℝ E) z} ⊆
        limitRowStar (fun i => (X i).toLimitRow) φ R C N (-a - 1) hI hIn hcompat :=
      singleton_subset_iff.2 (hstar z)
    obtain ⟨r, hr, hrl⟩ := D.radius_lower _ hK1 hK2
    obtain ⟨η, hη, c, hc0, hdl⟩ := D.density_lower _ hK1 hK2
    set B : ℝ := -Real.log c - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * a)
      with hBdef
    set ρ : ℝ := min r (|B| + 1)⁻¹ with hρdef
    have hρ : 0 < ρ := lt_min hr (inv_pos.2 (by positivity))
    have hBρ : B ≤ ρ⁻¹ := by
      have h := inv_anti₀ hρ (min_le_right r (|B| + 1)⁻¹)
      rw [inv_inv] at h
      linarith [le_abs_self B]
    obtain ⟨Nf, hNf⟩ := eventually_atTop.1 (hrl.and hdl)
    have hfl : ∀ j, Nf ≤ j → (X (φ (s (ns j + N')))).toLimitRow.RegularScaleFloor' a ρ
        (D.map j (sliceManifoldInclusion R.flow (-a) (Module.finrank ℝ E) z)) := by
      intro j hj
      obtain ⟨h1, h2⟩ := hNf j hj
      have h1' := h1 _ rfl
      have h2' := h2 0 ⟨by linarith, by linarith⟩ _ rfl
      rw [htw z] at h1' h2'
      rw [add_zero, ← sub_eq_add_neg] at h2'
      rw [← sub_eq_add_neg] at h1'
      unfold LimitRow.RegularScaleFloor'
      refine ⟨(ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans h1', ?_⟩
      simp only [kernelPotential, sub_sub_cancel]
      have := neg_le_neg (Real.log_le_log hc0 h2')
      simp only [Function.comp_apply] at this
      linarith
    have hσ' : StrictMono (fun k : ℕ => k + Nf) := strictMono_id.add_const Nf
    have hxp : LimitRowAlongPointsConverge (Z := fun i => (X i).toLimitRow) C
        (fun k => s (ns (κ (k + Nf)) + N')) (fun _ => -a)
        (fun k => D.map (κ (k + Nf)) (sliceManifoldInclusion R.flow (-a) _ z))
        (sliceManifoldInclusion R.flow (-a) _ z) := by
      obtain ⟨xs, hxs, hcv⟩ := hpt' z
      exact ⟨fun k => xs (κ (k + Nf)), fun k => hxs _,
        pointConvergesWithin_reindex_comp (hκ.comp hσ') hcv⟩
    have hd := limitRowFloorPointsClose' Y (fun i => (X i).toLimitRow) htolZ φ R C hZ a ha0 ρ
      hρ (fun k => s (ns (κ k) + N')) (hsψ.comp hκ) (fun k => k + Nf) hσ' (fun _ => -a) x
      (fun k => D.map (κ (k + Nf)) (sliceManifoldInclusion R.flow (-a) _ z)) _
      (Eventually.of_forall fun _ => rfl)
      (fun k => hfl _ ((Nat.le_add_left Nf k).trans (hκ.id_le _))) hc hxp
    have hcap := limitRowSpacetimeMapsSliceCapture Y (fun i => (X i).toLimitRow) φ R C N
      (-a - 1) hI hIn hcompat _ D (-a) z (hstar z) (fun k => κ (k + Nf)) (hκ.comp hσ')
      (fun k => x (k + Nf)) (fun r hr => by
        filter_upwards [hd r hr] with k hk
        rw [← sub_eq_add_neg]
        exact (RicciFlow.Analysis.Heat.SmoothKernel.riemannianEDistOf_comm_local _ _ _).trans_lt
          hk)
    have _ : SecondCountableTopology
        (MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E)) :=
      MetricFlow.SliceManifold.secondCountableTopology (by rw [hR]; exact ordConnected_Iic)
        (by rw [hR]; exact ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩)
    refine exists_seq_tendsto_of_forall_nhds_eventually_along
      (P := fun k z' => z' ∈ (D.sliceConvergenceAlong (-a) _ hstar).domain (κ k) ∧
        x k = (D.sliceConvergenceAlong (-a) _ hstar).chart (κ k) z') fun V hV => ?_
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hcap V hV)
    refine eventually_atTop.2 ⟨K0 + Nf, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + Nf := ⟨k - Nf, by omega⟩
    obtain ⟨z', hz'V, hz'D, he⟩ := hK0 j (by omega)
    exact ⟨z', hz'V, hz'D, he⟩

end RicciFlow.Bamler.Structure
