/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimageLocalLimitDiag
import RicciFlow.Bamler.Structure.CodimTwoSliceWindowChildrenProof
import RicciFlow.Analysis.Calculus.IsometrySubconvergence
import RicciFlow.Analysis.Manifold.ChartReadLimit

/-! # Arzelà–Ascoli near one point for the preimages, over a capture child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5800–5838 (the points
`(x'_i, t'_i) → x'_∞` within `𝒞`, l.5815), with Bamler II, Theorem 9.31.
`CodimTwoSlicePreimagePointSubseqStatementGen` (`CodimTwoSlicePreimageLocalLimitDiag.lean`) is
proved here (`codimTwoSlicePreimagePointSubseq_of_capture`) over one Bamler-specific child:

* `CodimTwoSlicePreimagePointCaptureStatementGen` (the capture): every `x ∈ N` has a
  coordinate neighbourhood `U` in the chart `e` at `x`, fixed before the subsequence, such that
  every subsequence `ψ₀` has a further subsequence `ψ₁`, a regular chart `c` (with `-a` interior
  to its times and `c.dim = n`), an atlas chart `c'` of `c.Carrier`, an open `V ⊆ c'.target`
  whose time-`(-a)` chart points lie in `ℛ*`, and maps `F_j : ℝⁿ → ℝ^{c.dim}` with
  `θ_{ψ₀ ψ₁ j}(e⁻¹ z) = c(c'⁻¹(F_j z), -a)` and `F_j` smooth at `z` on compacta of `U` for large
  `j`, and `F_j` mapping compacta of `U` into compacta of `V`.

Proved here, with the generic steps in `Analysis`:

* the isometry equation `F_j^* (D.map_j ∘ c(c'⁻¹ ·, -a))^* g_j = (L'.chart_j ∘ e⁻¹)^* g_j`,
  from `L'.chart_j = D.map_j ∘ θ_j` (the hypothesis on `θ`) by the chain rule
  (`rowSliceMetricCoord_eq_comp_chart`); the eventual smoothness of both coordinate metrics
  (`D.slice_smooth`, `D.exhausts`, `D.domain_mono`; `L'.chart_smooth`, `L'.exhausts`); their
  `C^∞` convergence (`D.slice_metric`, `L'.metric_converges`);
* the subconvergence of the `F_j` in `C^∞` to an isometry with injective differential
  (`exists_isometry_subseq_cInf_of_eq`, generic: the isometry bootstrap
  `isometryDerivBounds_of_mapsTo` and Arzelà–Ascoli);
* the conclusions: pointwise convergence (continuity of the regular chart), `ι x' ∈ ℛ*`, the
  isometric patch (`inner_eq_of_chart_read_isometry`, generic) and the local read convergence
  (`localReadConvergenceAt_of_chart_read_of_eq`, generic).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth slice reads of the glued maps near a compact set.** For a compact set `K` of chart
coordinates whose time-`s` chart points lie in `ℛ*`, there is an open `O ⊇ K` on which
`D.map_k ∘ c(c'⁻¹ ·, s)` is smooth for large `k` (`D.exhausts`, `D.domain_mono`,
`D.slice_smooth`). -/
theorem LimitRowSpacetimeMapsAlong'.exists_slice_read_smooth [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)} {κ : ℕ → ℕ}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ) (c : R.flow.RegularChart)
    {s : ℝ} (hs : s ∈ c.times)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {K : Set (EuclideanSpace ℝ (Fin c.dim))} (hK : IsCompact K) (hKt : K ⊆ c'.target)
    (hKd : ∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat) :
    ∃ O : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen O ∧ K ⊆ O ∧ ∀ᶠ k in atTop,
      ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
        ((fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm) O := by
  set x : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun z => c.toSpaceTime (c'.symm z, ⟨s, hs⟩) with hxdef
  have hxc : ContinuousOn x c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  have hLc : IsCompact (x '' K) := hK.image_of_continuousOn (hxc.mono hKt)
  have hLs : x '' K ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKd z hz
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (D.exhausts _ hLc hLs)
  refine ⟨c'.target ∩ x ⁻¹' D.domain k₀,
    hxc.isOpen_inter_preimage c'.open_target (D.domain_open k₀),
    fun z hz => ⟨hKt hz, hk₀ k₀ le_rfl ⟨z, hz, rfl⟩⟩, ?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk
  refine (D.slice_smooth c k s hs).comp ((contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas hc')).mono inter_subset_left) ?_
  intro z hz
  exact D.domain_mono hk hz.2

variable (E) in
/-- **Child (the capture; Bamler III l.5815, Bamler II Theorem 9.31(a)).** In the situation of
`CodimTwoSlicePreimagePointSubseqStatementGen`, write `e` for the chart of `N` at `x`. There is
an open `U ∋ e x` of coordinates, fixed before the subsequence, such that every subsequence
`ψ₀` has a further subsequence `ψ₁`, a regular chart `c` with `-a` interior to its times and
`c.dim = n`, an atlas chart `c'` of `c.Carrier`, an open `V ⊆ c'.target` with
`c(c'⁻¹ z, -a) ∈ ℛ*` for `z ∈ V`, and maps `F_j : ℝⁿ → ℝ^{c.dim}` such that each compact
`K ⊆ U` is mapped by `F_j` into one compact `K₂ ⊆ V` for large `j`, and for large `j`, at every
`z ∈ K`, `F_j` is smooth at `z` and `θ_{ψ₀ ψ₁ j}(e⁻¹ z) = c(c'⁻¹(F_j z), -a)`.

Why true. Take a compact neighbourhood `K` of `x` and `K' ⊆ ℛ*_{-a}` from the hypothesis on
`θ`. Cover `K'` by finitely many regular charts with `-a` interior to their times (`ℛ*` is open
and lies in `ℛ`, `isOpen_limitRowStar`, `D.star_subset_regular`; `c.dim = n` by `D.dim_eq`),
and fix a Lebesgue number `4ρ` of this cover for `d_{g'_{-a}}`. On `K`, `θ_j = (D.map_j|)⁻¹ ∘
L'.chart_j` (`D.injOn` at the common time `-a`); `L'.chart_j` and `D.map_j` (near `K'`) are
almost isometric for `g_j(T_j - a)` (`L'.metric_converges`, `D.slice_metric`), and `D.map_j` is
a local diffeomorphism near `K'` (inverse function theorem, equal dimensions); so `θ_j` is
`2`-Lipschitz from `g` to `g'_{-a}` near `x` for large `j`. Take `U` the `e`-image of the
`g`-ball of radius `ρ/2` around `x` (inside `e.source` and `K`). Given `ψ₀`, the compactness of
`K'` in the first countable natural topology gives `ψ₁` with `θ_{ψ₀ ψ₁ j} x → y ∈ K'`; take a
chart `c` of the cover containing the `4ρ`-ball around `y`, `c'` an atlas chart of `c.Carrier`
around the chart point of `y`, and `V` the coordinates of the `3ρ`-ball around `y` (inside
`ℛ*`). Then `θ_{ψ₀ ψ₁ j}` maps the `ρ/2`-ball around `x` into the `2ρ`-ball around `y` for
large `j`, and `F_j = c' ∘ c_{-a}⁻¹ ∘ θ_{ψ₀ ψ₁ j} ∘ e⁻¹` is smooth there (a composition of
`L'.chart_j` with a smooth local inverse of `D.map_j ∘ c(c'⁻¹ ·, -a)`), with values in the
compact coordinates of the closed `2ρ`-ball.

Strictly smaller than `CodimTwoSlicePreimagePointSubseqStatementGen`: no limit is taken, and
neither the isometry equation nor any derivative bound is asserted. -/
def CodimTwoSlicePreimagePointCaptureStatementGen (n : ℕ) : Prop :=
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
      ∀ (w : ℝ) (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
        (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          κ), w < -a →
        ∀ θ : ℕ → N → R.flow.SpaceTime, (∀ K : Set N, IsCompact K →
          ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧
            K' ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
            (∀ z ∈ K', (z.time : ℝ) = -a) ∧
            ∀ᶠ j in atTop, ∀ x ∈ K, θ j x ∈ K' ∧ θ j x ∈ D.domain j ∧
              L'.chart j x = D.map j (θ j x)) →
        ∀ x : N, ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧
          U ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
          chartAt (EuclideanSpace ℝ (Fin n)) x x ∈ U ∧
          ∀ ψ₀ : ℕ → ℕ, StrictMono ψ₀ → ∃ ψ₁ : ℕ → ℕ, StrictMono ψ₁ ∧
          ∃ (c : R.flow.RegularChart)
            (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
            (hs : -a ∈ c.times),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ -a ∈ interior c.times ∧
            c.dim = n ∧
            ∃ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V ∧ V ⊆ c'.target ∧
              (∀ z ∈ V, c.toSpaceTime (c'.symm z, ⟨-a, hs⟩) ∈
                limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) ∧
            ∃ F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c.dim),
              (∀ K ⊆ U, IsCompact K → ∃ K₂ ⊆ V, IsCompact K₂ ∧
                ∀ᶠ j in atTop, MapsTo (F j) K K₂) ∧
              ∀ K ⊆ U, IsCompact K → ∀ᶠ j in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (F j) z ∧
                θ (ψ₀ (ψ₁ j)) ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm z) =
                  c.toSpaceTime (c'.symm (F j z), ⟨-a, hs⟩)

/-- **Arzelà–Ascoli near one point** (`CodimTwoSlicePreimagePointSubseqStatementGen`) over the
capture child. See the module docstring. -/
theorem codimTwoSlicePreimagePointSubseq_of_capture {n : ℕ}
    (hP : CodimTwoSlicePreimagePointCaptureStatementGen.{u} E n) :
    CodimTwoSlicePreimagePointSubseqStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D hwa θ hθ x
  obtain ⟨U, hU, hUe, hxU, hcap⟩ := hP hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS
    hI hIn hcompat κ hκ a ha N g L' D hwa θ hθ x
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he_def
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) N := chart_mem_atlas _ x
  obtain ⟨r, hr, hrU⟩ := (nhds_basis_closedBall (x := e x)).mem_iff.1 (hU.mem_nhds hxU)
  set U₀ := ball (e x) r with hU₀def
  have hU₀c : IsCompact (closure U₀) := by
    rw [hU₀def, closure_ball _ hr.ne']
    exact isCompact_closedBall _ _
  have hU₀U : closure U₀ ⊆ U := by
    rw [hU₀def, closure_ball _ hr.ne']
    exact hrU
  have hO : IsOpen (e.source ∩ e ⁻¹' U₀) := e.isOpen_inter_preimage isOpen_ball
  refine ⟨e.source ∩ e ⁻¹' U₀, hO, ⟨mem_chart_source _ x, mem_ball_self hr⟩,
    fun ψ₀ hψ₀ => ?_⟩
  obtain ⟨ψ₁, hψ₁, c, c', hs, hc', hint, hdim, V, hV, hVt, hVstar, F, hFmaps, hFeq⟩ :=
    hcap ψ₀ hψ₀
  set σ : ℕ → ℕ := fun j => ψ₀ (ψ₁ j) with hσdef
  have hσ : StrictMono σ := hψ₀.comp hψ₁
  have hem := IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) he
  -- eventual smoothness of the coordinate metric of `D.map`
  have hDsm : ∀ K ⊆ V, IsCompact K → ∃ O : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen O ∧
      K ⊆ O ∧ ∀ᶠ j in atTop, ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
        ((fun y => D.map (σ j) (c.toSpaceTime (y, ⟨-a, hs⟩))) ∘ c'.symm) O := by
    intro K hKV hK
    obtain ⟨O, hO', hKO, hev⟩ := D.exists_slice_read_smooth c hs hc' hK (hKV.trans hVt)
      (fun z hz => hVstar z (hKV hz))
    exact ⟨O, hO', hKO, hσ.tendsto_atTop.eventually hev⟩
  -- the data of the generic subconvergence step
  obtain ⟨ψ₂, hψ₂, Flim, hFlim, hFs, hconv, hFV, hid, hinj⟩ :=
    RicciFlow.Analysis.exists_isometry_subseq_cInf_of_eq n c.dim hdim U U₀ V F
      (fun j => rowSliceMetricCoord ((X (φ (κ (σ j)))).toLimitRow.S.base.metric
          ((X (φ (κ (σ j)))).toLimitRow.T + -a))
        (fun y => D.map (σ j) (c.toSpaceTime (y, ⟨-a, hs⟩))) c')
      (fun j => rowSliceMetricCoord ((X (φ (κ (σ j)))).toLimitRow.S.base.metric
          ((X (φ (κ (σ j)))).toLimitRow.T + -a)) (L'.chart (σ j)) e)
      (sliceMetricCoord (c.metric (-a)) c') (sliceMetricCoord g e) hU hV
      ((sliceMetricCoord_contDiffOn (c.metric (-a)) hc').mono
        (prod_mono hVt subset_rfl))
      (fun z hz v hv => sliceMetricCoord_pos (c.metric (-a)) hc' (hVt hz) hv)
      (fun z => ⟨((c.metric (-a)).inner (c'.symm z)).bilinearComp
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z),
        fun v w => rfl⟩)
      ((sliceMetricCoord_contDiffOn g he).mono (prod_mono hUe subset_rfl))
      (fun z hz v hv => sliceMetricCoord_pos g he (hUe hz) hv)
      (fun z => ⟨(g.inner (e.symm z)).bilinearComp
        (mfderiv (𝓡 n) (𝓡 n) e.symm z) (mfderiv (𝓡 n) (𝓡 n) e.symm z), fun v w => rfl⟩)
      (fun j z => ⟨(((X (φ (κ (σ j)))).toLimitRow.S.base.metric
          ((X (φ (κ (σ j)))).toLimitRow.T + -a)).inner
          (D.map (σ j) (c.toSpaceTime (c'.symm z, ⟨-a, hs⟩)))).bilinearComp
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
          ((fun y => D.map (σ j) (c.toSpaceTime (y, ⟨-a, hs⟩))) ∘ c'.symm) z)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
          ((fun y => D.map (σ j) (c.toSpaceTime (y, ⟨-a, hs⟩))) ∘ c'.symm) z),
        fun v w => rfl⟩)
      (fun j z => ⟨(((X (φ (κ (σ j)))).toLimitRow.S.base.metric
          ((X (φ (κ (σ j)))).toLimitRow.T + -a)).inner (L'.chart (σ j) (e.symm z))).bilinearComp
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (L'.chart (σ j) ∘ e.symm) z)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (L'.chart (σ j) ∘ e.symm) z), fun v w => rfl⟩)
      (fun K hKV hK p => (D.slice_metric c (-a) hs c' hc' K (hKV.trans hVt) hK
        (fun z hz => hVstar z (hKV hz)) p).comp_subseq hσ)
      (fun K hKU hK p => (L'.metric_converges e he K (hKU.trans hUe) hK p).comp_subseq hσ)
      (fun K hKV hK => by
        obtain ⟨O, hO', hKO, hev⟩ := hDsm K hKV hK
        filter_upwards [hev] with j hj z hz v w
        exact (rowSliceMetricCoord_contDiffOn _ _ c' hO' hj).contDiffAt
          ((hO'.prod isOpen_univ).mem_nhds ⟨hKO hz, trivial⟩))
      (fun K hKU hK => by
        have hKN : IsCompact (e.symm '' K) :=
          hK.image_of_continuousOn (e.continuousOn_symm.mono (hKU.trans hUe))
        filter_upwards [hσ.tendsto_atTop.eventually (L'.exhausts _ hKN)] with j hj z hz v w
        have hO' : IsOpen (e.target ∩ e.symm ⁻¹' L'.domain (σ j)) :=
          e.isOpen_inter_preimage_symm (L'.domain_open _)
        have hsm : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L'.chart (σ j) ∘ e.symm)
            (e.target ∩ e.symm ⁻¹' L'.domain (σ j)) :=
          (L'.chart_smooth (σ j)).comp ((contMDiffOn_symm_of_mem_maximalAtlas hem).mono
            inter_subset_left) fun _ hq => hq.2
        exact (rowSliceMetricCoord_contDiffOn _ _ e hO' hsm).contDiffAt
          ((hO'.prod isOpen_univ).mem_nhds ⟨⟨hUe (hKU hz), hj ⟨z, hz, rfl⟩⟩, trivial⟩))
      (fun K hKU hK => by
        obtain ⟨r₁, hr₁, hr₁U⟩ := hK.exists_cthickening_subset_open hU hKU
        have hK₁ : IsCompact (cthickening r₁ K) := hK.cthickening
        obtain ⟨K₂, hK₂V, hK₂, hmK₁⟩ := hFmaps _ hr₁U hK₁
        obtain ⟨O₂, hO₂, hK₂O₂, hsmD⟩ := hDsm K₂ hK₂V hK₂
        have hK₁N : IsCompact (e.symm '' cthickening r₁ K) :=
          hK₁.image_of_continuousOn (e.continuousOn_symm.mono (hr₁U.trans hUe))
        obtain ⟨K', -, -, -, hev⟩ := hθ _ hK₁N
        filter_upwards [hFeq _ hr₁U hK₁, hmK₁, hsmD, hσ.tendsto_atTop.eventually hev]
          with j hj hjm hjs hjθ z hz
        have hzK₁ : z ∈ cthickening r₁ K := self_subset_cthickening K hz
        refine ⟨(hj z hzK₁).1, fun v w => ?_⟩
        refine rowSliceMetricCoord_eq_comp_chart _ (L'.chart (σ j))
          (fun y => D.map (σ j) (c.toSpaceTime (y, ⟨-a, hs⟩))) e c' (F j) v w ?_
          ((hjs.contMDiffAt (hO₂.mem_nhds (hK₂O₂ (hjm hzK₁)))).mdifferentiableAt (by simp))
          ((hj z hzK₁).1.differentiableAt (by simp))
        filter_upwards [ball_mem_nhds z hr₁] with z' hz'
        have hz'K₁ : z' ∈ cthickening r₁ K :=
          mem_cthickening_of_dist_le z' z r₁ K hz (mem_ball.1 hz').le
        rw [(hjθ _ ⟨z', hz'K₁, rfl⟩).2.2, (hj z' hz'K₁).2])
      hFmaps isOpen_ball hU₀c hU₀U
  -- the limit and its properties
  set eY : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun q => c.toSpaceTime (c'.symm q, ⟨-a, hs⟩) with heYdef
  have heYc : ContinuousOn eY c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  have hΘ : ∀ᶠ j in atTop, ∀ x' ∈ e.source ∩ e ⁻¹' U₀,
      θ (ψ₀ ((ψ₁ ∘ ψ₂) j)) x' = eY (F (ψ₂ j) (e x')) := by
    filter_upwards [hψ₂.tendsto_atTop.eventually (hFeq _ hU₀U hU₀c)] with j hj x' hx'
    have h := (hj (e x') (subset_closure hx'.2)).2
    rw [e.left_inv hx'.1] at h
    exact h
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, fun x' => eY (Flim (e x')), fun x' hx' => ⟨?_, ?_, ?_, ?_⟩⟩
  · -- pointwise convergence
    have hz : e x' ∈ U₀ := hx'.2
    have hlim := ((heYc.continuousAt (c'.open_target.mem_nhds (hVt (hFV hz)))).tendsto).comp
      (tendsto_of_cInf hconv hz)
    refine hlim.congr' ?_
    filter_upwards [hΘ] with j hj
    exact (hj x' hx').symm
  · exact hVstar _ (hFV hx'.2)
  · -- the isometric patch
    refine ⟨c, c', hc', hint, e.source ∩ e ⁻¹' U₀, V, fun z => Flim (e z), hO, hx', hV, hVt,
      (contMDiffOn_iff_contDiffOn.2 hFlim).comp
        ((contMDiffOn_of_mem_maximalAtlas hem).mono inter_subset_left) fun _ hq => hq.2,
      fun _ hq => hFV hq.2, fun _ _ => ⟨hs, rfl⟩, ?_⟩
    exact inner_eq_of_chart_read_isometry g (c.metric (-a)) he hc' isOpen_ball hFlim
      (fun _ hq => hVt (hFV hq)) (fun z hz u u' => hid z hz u u')
  · -- the local read convergence
    exact localReadConvergenceAt_of_chart_read_of_eq hdim he isOpen_ball eY
      (fun j => F (ψ₂ j)) Flim hFs hFlim hconv hinj (fun j => θ (ψ₀ ((ψ₁ ∘ ψ₂) j)))
      (fun x' => eY (Flim (e x'))) hΘ (fun _ _ => rfl) x' hx'

end RicciFlow.Bamler.Structure
