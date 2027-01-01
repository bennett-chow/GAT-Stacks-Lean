/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceConeDataAtAgeCompatProof
import RicciFlow.Bamler.Spacetime.SliceTransition

/-! # The two age-compatibility children, over smaller children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the Claim `eq_tdrrm_q_bound` and the
splitting (lines 5803–5838) in the proof of `Thm_limit_from_almost_cone`; the static Claim of
line 5926 in the proof of `Prop_eps_reg_codim_2`; Bamler II, Theorems 9.12(a), 9.31, 9.58.

The two children `CodimTwoSliceGlueIdentifyStatementGen E n` and
`CodimTwoRegularChartStaticExtendStatementGen E n` of
`CodimTwoRegularSliceConeDataAtAgeCompatProof.lean` are closed here.

## The static extension (`codimTwoRegularChartStaticExtend_of_static`)

Over one child, `CodimTwoRegularPointStaticChartStatementGen E n`: a point `c(y, -a)` of a
regular chart with `-a` interior to its times lies in the image of a regular chart whose times
contain `[-2, -1]` in their interior. The transition `τ` and its smoothness are **proved**:
`RegularChart.exists_sliceTransition_isometry` gives a smooth slice transition `χ` at the time
`-a` near the point (no chart compatibility needed), and `τ = c₂' ∘ χ ∘ c'⁻¹` with
`c₂' = chartAt` of the image point.

## The identification (`codimTwoSliceGlueIdentify_of_children`)

Split at whether `-a` is a window time.

* `-a ∈ (w, 0)`: the child `CodimTwoSliceGlueIdentifyWindowStatementGen E n` (the target with
  `w < -a`; Theorem 9.31 uniqueness proper).
* `-a ≤ w`: **proved** over the child `CodimTwoSliceRegularEmbedStatementGen E n` (the limit of
  a slice convergence at `-a` embeds injectively in `ℛ_{-a}`, reading smoothly through regular
  charts). Since no point of `ℛ*` of the window has time `-a`, the glued maps can be redefined
  at time `-a` (`LimitRowSpacetimeMapsAlong'.redefineAt`) to equal `L'.chart ∘ ι⁻¹` on
  `ι(N)`, without changing any field; then `ψ = id`, `L = L'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The static extension -/

variable (E) in
/-- **Child (static limit: regular points at time `-a` lie in charts over `[-2, -1]`; Bamler
III, the Claim of line 5926 with `Thm_limit_from_almost_cone`, lines 5742–5776).** In the
situation of `CodimTwoRegularChartStaticExtendStatementGen`, every point `c(y, -a)` of a regular
chart `c` with `-a` interior to its times is `c₂(y₂, -a)` for a regular chart `c₂` whose times
contain `[-2, -1]` in their interior.

Why true. It is the pointwise part of `CodimTwoRegularChartStaticExtendStatementGen` (take
`v = c'(y)` there, `y₂ = c₂'⁻¹(τ v)`). The limit is static (`ℛ = (M'∞ × ℝ^{n-1}) × ℝ₋`,
`∂_t`-invariant with time-independent metric), so a small ball around `c(y, -a)` in `ℛ_{-a}`
flows along `∂_t` to a product `B × (-3, 0) ⊆ ℛ`, which is a regular chart. -/
def CodimTwoRegularPointStaticChartStatementGen (n : ℕ) : Prop :=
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
      ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (c : R.flow.RegularChart) (y₀ : c.Carrier) (h : -a ∈ c.times),
        -a ∈ interior c.times →
        ∃ (c₂ : R.flow.RegularChart) (h₂ : -a ∈ c₂.times) (y₂ : c₂.Carrier),
          Icc (-2 : ℝ) (-1) ⊆ interior c₂.times ∧
          c.toSpaceTime (y₀, ⟨-a, h⟩) = c₂.toSpaceTime (y₂, ⟨-a, h₂⟩)

/-- **The static extension of regular charts** over the pointwise static child: the smooth
transition is the slice transition of `RegularChart.exists_sliceTransition_isometry`. -/
theorem codimTwoRegularChartStaticExtend_of_static {n : ℕ}
    (hStat : CodimTwoRegularPointStaticChartStatementGen.{u} E n) :
    CodimTwoRegularChartStaticExtendStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC a ha c c' hc' h hint v hv
  obtain ⟨c₂, h₂, y₂, hI2, heq⟩ :=
    hStat hE Y X y δ htol hδ hsplit hst hss φ R C hRC a ha c (c'.symm v) h hint
  obtain ⟨-, χ, U, hU, hyU, hχy, hχeq, hχd, -⟩ := c.exists_sliceTransition_isometry c₂ h h₂ heq
  set c₂' := chartAt (EuclideanSpace ℝ (Fin c₂.dim)) y₂ with hc₂'
  have hχs : ContMDiffOn (𝓡 c.dim) (𝓡 c₂.dim) ∞ χ U := hχd.contMDiffOn
  have hsymm : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hV₀ : IsOpen (c'.target ∩ c'.symm ⁻¹' (U ∩ χ ⁻¹' c₂'.source)) :=
    c'.continuousOn_symm.isOpen_inter_preimage c'.open_target
      (hχs.continuousOn.isOpen_inter_preimage hU c₂'.open_source)
  refine ⟨c₂, c₂', chart_mem_atlas _ _, hI2, c'.target ∩ c'.symm ⁻¹' (U ∩ χ ⁻¹' c₂'.source),
    c₂'.target, fun v' => c₂' (χ (c'.symm v')), hV₀, ⟨hv, hyU, ?_⟩, inter_subset_left,
    c₂'.open_target, subset_rfl, ?_, fun v' hv' => c₂'.map_source hv'.2.2, fun v' hv' => ?_⟩
  · rw [Set.mem_preimage, hχy]
    exact mem_chart_source _ y₂
  · have hm : ContMDiffOn (𝓡 c.dim) (𝓡 c₂.dim) ∞ (fun v' => c₂' (χ (c'.symm v')))
        (c'.target ∩ c'.symm ⁻¹' (U ∩ χ ⁻¹' c₂'.source)) :=
      (contMDiffOn_chart (x := y₂)).comp
        (hχs.comp (hsymm.mono inter_subset_left) fun v' hv' => hv'.2.1) fun v' hv' => hv'.2.2
    exact contMDiffOn_iff_contDiffOn.mp hm
  · refine ⟨h₂, ?_⟩
    rw [c₂'.left_inv hv'.2.2]
    exact hχeq _ hv'.2.1

/-! ## Redefining glued maps at a time off the window -/

/-- Points of `ℛ*` of the window `Ioo w 0` do not have a time `t₀ ≤ w`. -/
theorem limitRowStar_time_ne [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)} {t₀ : ℝ} (ht₀ : t₀ ≤ w)
    {z : R.flow.SpaceTime} (hz : z ∈ limitRowStar Z φ R C M w hI hIn hcompat) :
    (z.time : ℝ) ≠ t₀ := by
  obtain ⟨hsw, -⟩ := hz
  exact (ht₀.trans_lt hsw.1).ne'

/-- **Glued maps redefined at a time `t₀ ≤ w`.** Every field of the glued maps on the window
`Ioo w 0` reads the maps only at points (or germs of points) of times in `(w, 0)`, so maps that
agree with `D.map` at every time `≠ t₀` are again glued maps. -/
def LimitRowSpacetimeMapsAlong'.redefineAt [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)} {κ : ℕ → ℕ}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ) {t₀ : ℝ} (ht₀ : t₀ ≤ w)
    (map' : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M)
    (hagree : ∀ k z, (z.time : ℝ) ≠ t₀ → map' k z = D.map k z) :
    LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ where
  domain := D.domain
  map := map'
  densityLimit := D.densityLimit
  domain_open := D.domain_open
  domain_mono := D.domain_mono
  domain_subset := D.domain_subset
  exhausts := D.exhausts
  injOn k x hx y hy hxy hm := D.injOn k x hx y hy hxy (by
    rwa [hagree k x (limitRowStar_time_ne ht₀ (D.domain_subset k hx)),
      hagree k y (limitRowStar_time_ne ht₀ (D.domain_subset k hy))] at hm)
  star_subset_regular := D.star_subset_regular
  dim_eq := D.dim_eq
  slice_smooth c k s hs := by
    by_cases hsa : s = t₀
    · intro y hy
      exact (limitRowStar_time_ne ht₀ (D.domain_subset k hy) hsa).elim
    · exact (D.slice_smooth c k s hs).congr fun y _ => hagree k _ hsa
  slice_metric c s hs c' hc' K hKt hKc hKs p := by
    by_cases hsa : s = t₀
    · refine (D.slice_metric c s hs c' hc' K hKt hKc hKs p).congr (U := ∅) isOpen_empty ?_
        (fun _ _ h => h.elim) (fun _ h => h.elim)
      intro q hq
      exact (limitRowStar_time_ne ht₀ (hKs q.1 hq.1) hsa).elim
    · have hf : ∀ k, (fun y => map' k (c.toSpaceTime (y, ⟨s, hs⟩))) =
          fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩)) :=
        fun k => funext fun y => hagree k _ hsa
      refine (D.slice_metric c s hs c' hc' K hKt hKc hKs p).congr isOpen_univ (subset_univ _)
        (fun k q _ => ?_) (fun _ _ => rfl)
      rw [hf k]
  joint_smooth c k c' hc' := by
    refine (D.joint_smooth c k c' hc').congr fun q hq => ?_
    simp only [lrstRead, lrstSliceRead]
    split_ifs with h
    · exact hagree k _ (limitRowStar_time_ne ht₀ (D.domain_subset k (hq.2.2 h)))
    · rfl
  joint_metric c c' hc' := by
    intro K hK hKU p
    refine (D.joint_metric c c' hc' K hK hKU p).congr (U := {q | q.1 ≠ t₀})
      (by exact isOpen_ne_fun continuous_fst continuous_const) ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      exact limitRowStar_time_ne ht₀ ((hKU hq).2.2 (interior_subset (hKU hq).1))
    · intro k q hq
      simp only [lrstRowMetricCoord]
      split_ifs with h
      · rw [show lrstSliceRead (map' k) c c' q.1 h = lrstSliceRead (D.map k) c c' q.1 h from
          funext fun z => hagree k _ hq]
      · rfl
  time_vector c c' hc' := by
    intro K hK hKU p
    refine (D.time_vector c c' hc' K hK hKU p).congr (U := {q | q.1 ≠ t₀})
      (by exact isOpen_ne_fun continuous_fst continuous_const) ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      exact limitRowStar_time_ne ht₀ ((hKU hq).2.2 (interior_subset (hKU hq).1))
    · intro k q hq
      have hrd : ∀ q' : ℝ × EuclideanSpace ℝ (Fin c.dim), q'.1 ≠ t₀ →
          lrstRead (map' k) (Z (φ (κ k))).p c c' q' =
            lrstRead (D.map k) (Z (φ (κ k))).p c c' q' := by
        intro q' hq'
        simp only [lrstRead, lrstSliceRead]
        split_ifs with h
        · exact hagree k _ hq'
        · rfl
      have h2 : (fun z => lrstRead (map' k) (Z (φ (κ k))).p c c' (q.1, z)) =
          fun z => lrstRead (D.map k) (Z (φ (κ k))).p c c' (q.1, z) :=
        funext fun z => hrd (q.1, z) hq
      have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun σ => lrstRead (map' k) (Z (φ (κ k))).p c c' (σ, q.2.1)) q.1 =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun σ => lrstRead (D.map k) (Z (φ (κ k))).p c c' (σ, q.2.1)) q.1 :=
        Filter.EventuallyEq.mfderiv_eq (by
          filter_upwards [compl_singleton_mem_nhds hq] with σ hσ
          exact hrd (σ, q.2.1) hσ)
      simp only [lrstTimeCoord]
      rw [hrd (q.1, q.2.1) hq, h2, h3]
  radius_lower K hK hKs := by
    obtain ⟨r, hr, h⟩ := D.radius_lower K hK hKs
    refine ⟨r, hr, h.mono fun k hk x hx => ?_⟩
    rw [hagree k x (limitRowStar_time_ne ht₀ (hKs hx))]
    exact hk x hx
  density_lower K hK hKs := by
    obtain ⟨η, hη, c, hc, h⟩ := D.density_lower K hK hKs
    refine ⟨η, hη, c, hc, h.mono fun k hk σ hσ x hx => ?_⟩
    rw [hagree k x (limitRowStar_time_ne ht₀ (hKs hx))]
    exact hk σ hσ x hx
  density_tendsto K hK hKs ε hε := by
    refine (D.density_tendsto K hK hKs ε hε).mono fun k hk x hx => ?_
    rw [hagree k x (limitRowStar_time_ne ht₀ (hKs hx))]
    exact hk x hx
  density_joint c c' hc' := by
    intro K hK hKU p
    refine (D.density_joint c c' hc' K hK hKU p).congr (U := {q | q.1 ≠ t₀})
      (by exact isOpen_ne_fun continuous_fst continuous_const) ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      exact limitRowStar_time_ne ht₀ ((hKU hq).2.2 (interior_subset (hKU hq).1))
    · intro k q hq
      beta_reduce
      split_ifs with h
      · rw [show lrstSliceRead (map' k) c c' q.1 h = lrstSliceRead (D.map k) c c' q.1 h from
          funext fun z => hagree k _ hq]
      · rfl
  density_eq := D.density_eq
  kernel_pairs K hK hKs ε hε := by
    refine (D.kernel_pairs K hK hKs ε hε).mono fun i hi z hz => ?_
    rw [hagree i z.1 (limitRowStar_time_ne ht₀ (hKs z hz).1),
      hagree i z.2 (limitRowStar_time_ne ht₀ (hKs z hz).2.1)]
    exact hi z hz

/-! ## The identification -/

variable (E) in
/-- **Off-route (false as stated for constant `χ`; see
`Checks/ClaudeAGlueConstChi001`). Use the primed sibling
`CodimTwoSliceGlueIdentifyWindowStatementGen'` (`CodimTwoSliceGlueIdentifyStrictProof.lean`) with
`StrictMono χ`.**

**Child (Theorem 9.31 uniqueness at a window time; Bamler III lines 5803–5838; Paper II,
Theorems 9.12(a), 9.31).** `CodimTwoSliceGlueIdentifyStatementGen` when `-a` is a window time,
`w < -a`.

Why true. The case `w < -a` of `CodimTwoSliceGlueIdentifyStatementGen` (see its docstring):
the chart images of compacta under `L'` are captured in `D.map i` of compacta of `ℛ*_{-a}`;
`D.map_i⁻¹ ∘ L'.chart_i` converge after a subsequence to an isometric embedding
`ι : N → ℛ_{-a}`, and `L.chart i = D.map i ∘ ι` is a slice convergence with the transfers. -/
def CodimTwoSliceGlueIdentifyWindowStatementGen (n : ℕ) : Prop :=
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
        ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ,
        ∃ (D' : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn
            hcompat (fun i => κ (ψ i)))
          (ι : N → R.flow.SpaceTime)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ (ψ i))) (-a) g),
          (-a ∈ Ioo w 0 → D' = D.subseq hψ) ∧
          (∀ i (x : N), L.chart i x = D'.map i (ι x)) ∧
          (∀ x : N, ∃ (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier
              (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ -a ∈ interior c.times ∧
            ∃ (W : Set N) (V : Set (EuclideanSpace ℝ (Fin c.dim)))
              (θ : N → EuclideanSpace ℝ (Fin c.dim)),
              IsOpen W ∧ x ∈ W ∧ IsOpen V ∧ V ⊆ c'.target ∧
              ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) ∞ θ W ∧ MapsTo θ W V ∧
              ∀ x' ∈ W, ∃ h : -a ∈ c.times, ι x' = c.toSpaceTime (c'.symm (θ x'), ⟨-a, h⟩)) ∧
          (∀ K : Set N, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
            ∀ᶠ i in atTop, L'.chart (ψ i) '' K ⊆ L.chart i '' K') ∧
          ∀ (Q : ∀ i, (X i).M → ℝ) (χ : ℕ → ℕ) (q : N → ℝ),
            L.FunctionLimit Q χ q → L'.FunctionLimit Q (fun i => ψ (χ i)) q

variable (E) in
/-- **Child (the limit of a slice convergence embeds in the regular slice; Paper II, Theorems
9.31 and 9.58, the capture; Bamler III lines 5803–5838).** In the bad-row situation, for a
slice convergence `L'` at time `-a`, `a ∈ (1, 2)`, onto `(N, g)` there is an injective
`ι : N → R.flow.SpaceTime` that near each point reads smoothly at time `-a` through a regular
chart whose times contain `-a` in their interior.

Why true. It is implied by `CodimTwoSliceGlueIdentifyStatementGen` on any window `w' < -a` (a
window `Setting` exists, `IsBadRowSlabLimit.exists_setting_restrict`, and glued maps by Theorem
9.31): `ι` there is injective, since `L.chart i = D'.map i ∘ ι` is injective on `L.domain i`
and every pair of points lies in `L.domain i` for large `i`. Directly: by the capture of
Theorem 9.31, `L'.chart_i` of compacta lie in `D.map_i` of compacta of `ℛ*_{-a}`, and
`D.map_i⁻¹ ∘ L'.chart_i` converge (Arzelà–Ascoli) to an isometric embedding `N → ℛ_{-a}`,
smooth through the regular charts (Theorem 9.12(a)). -/
def CodimTwoSliceRegularEmbedStatementGen (n : ℕ) : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (_L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g),
        ∃ ι : N → R.flow.SpaceTime, Function.Injective ι ∧
          ∀ x : N, ∃ (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier
              (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ -a ∈ interior c.times ∧
            ∃ (W : Set N) (V : Set (EuclideanSpace ℝ (Fin c.dim)))
              (θ : N → EuclideanSpace ℝ (Fin c.dim)),
              IsOpen W ∧ x ∈ W ∧ IsOpen V ∧ V ⊆ c'.target ∧
              ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) ∞ θ W ∧ MapsTo θ W V ∧
              ∀ x' ∈ W, ∃ h : -a ∈ c.times, ι x' = c.toSpaceTime (c'.symm (θ x'), ⟨-a, h⟩)

/-- **The identification of a slice convergence with the slice of glued maps**, over the
window case and the embedding child. Off the window (`-a ≤ w`) the glued maps are redefined
at time `-a` to be `L'.chart ∘ ι⁻¹` on `ι(N)`, and `ψ = id`, `L = L'`. -/
theorem codimTwoSliceGlueIdentify_of_children {n : ℕ}
    (hW : CodimTwoSliceGlueIdentifyWindowStatementGen.{u} E n)
    (hEm : CodimTwoSliceRegularEmbedStatementGen.{u} E n) :
    CodimTwoSliceGlueIdentifyStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D
  by_cases hwa : w < -a
  · exact hW hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
      N g L' D hwa
  have hwa' : -a ≤ w := not_lt.mp hwa
  obtain ⟨ι, hinj, hpatch⟩ := hEm hE Y X y δ htol hδ hsplit hst hss φ R C hRC κ hκ a ha N g L'
  have hιt : ∀ x, ((ι x).time : ℝ) = -a := fun x => by
    obtain ⟨c, c', -, -, W, V, θ, -, hxW, -, -, -, -, he⟩ := hpatch x
    obtain ⟨h, hx⟩ := he x hxW
    rw [hx]
    rfl
  classical
  let map' := fun (k : ℕ) (z : R.flow.SpaceTime) =>
    if h : ∃ x, ι x = z then L'.chart k h.choose else D.map k z
  have hagree : ∀ k z, (z.time : ℝ) ≠ -a → map' k z = D.map k z := fun k z hz =>
    dite_eq_right fun ⟨x, hx⟩ => hz (hx ▸ hιt x)
  refine ⟨id, strictMono_id, D.redefineAt hwa' map' hagree, ι, L',
    fun h => absurd h.1 hwa, fun i x => ?_, hpatch,
    fun K hK => ⟨K, hK, Eventually.of_forall fun i => fun _ hz => hz⟩, fun Q χ q h => h⟩
  have h : ∃ x', ι x' = ι x := ⟨x, rfl⟩
  change L'.chart i x = map' i (ι x)
  rw [show map' i (ι x) = L'.chart i h.choose from dite_eq_left h, hinj h.choose_spec]

end RicciFlow.Bamler.Structure
