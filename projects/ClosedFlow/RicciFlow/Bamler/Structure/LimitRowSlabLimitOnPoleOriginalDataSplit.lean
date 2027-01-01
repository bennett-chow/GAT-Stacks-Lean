/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnPoleSublevelCoverProof

/-! # Split of (W3a-D): full-row sources, right-null transport, assembly

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the setting of Subsection
`subsec_setup_limit` (l.4471–4480) with `I_i = (-T_i, 0]`, `I_∞ = (-S, 0]`, and Lemma 15.16(a)
(l.4741–4748).

`limitRowSlabLimitOnPoleOriginalData_of_children` proves the frozen child (W3a-D)
`LimitRowSlabLimitOnPoleOriginalDataStatement E` of `LimitRowSlabLimitOnPoleSublevelCoverProof.lean`
over three children, along the three parts of its docstring:

* (D1) `LimitRowFullRowSourceStatement`: every row ending at its pole has a full-row source
  (the translated row on `D - T`, read in `ℝ^{dim E}`) with the row's entropy and curvature
  radius, and a right-null flow isometry onto its slab pair on `(shiftStart, 0)` carrying the
  pole kernel to the slab conjugate.
* (D2) `RightNullTransportStatement`: transport of a correspondence along flow isometries whose
  complement is null only on the target side (`RightNullFlowIsometry`, i.e. `AEFlowIsometry`
  without `null_left`), with the `𝔽`-distance comparison and the pull-back of point convergence
  under the containments `I_∞ ⊆ I_i ⊆ S_i`.
* (D3) `LimitRowPoleOriginalAssemblyStatement`: the distance and radius clauses of (W3a-D) from
  the data of (D1) and a correspondence with the two properties of (D2).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*` or `Lem_tdrrm`(g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal ENNReal Topology

universe u

namespace RicciFlow.Bamler.Structure

/-! ## Right-null flow isometries -/

/-- **A right-null flow isometry**: a flow isometry over a common set of times whose complement
in the SECOND time set is Lebesgue-null. It is `AEFlowIsometry` without `null_left`: the first
(source) time set may be larger. -/
structure RightNullFlowIsometry {I₁ I₂ : Set ℝ} (G : MetricFlow.{u} I₁) (F : MetricFlow.{u} I₂)
    where
  /-- The common set of times. -/
  times : Set ℝ
  /-- The common times lie in the source time set. -/
  subset_left : times ⊆ I₁
  /-- The common times lie in the target time set. -/
  subset_right : times ⊆ I₂
  /-- The target time set differs from the common times by a null set. -/
  null_right : volume (I₂ \ times) = 0
  /-- The flow isometry over the common times. -/
  iso : FlowIsometryOver G F subset_left subset_right

/-- The image of a point at a common time under a right-null flow isometry. -/
def RightNullFlowIsometry.image {I₁ I₂ : Set ℝ} {G : MetricFlow.{u} I₁}
    {F : MetricFlow.{u} I₂} (e : RightNullFlowIsometry G F) (x : G.SpaceTime)
    (h : (x.time : ℝ) ∈ e.times) : F.SpaceTime :=
  ⟨⟨x.time, e.subset_right h⟩, e.iso.slice ⟨x.time, h⟩ x.point⟩

/-- The family `F none, G 0, G 1, …`: the limit of `F` with the sources `G i`. -/
abbrev rightNullSourceFamily {I : Option ℕ → Set ℝ} (F : ∀ o, MetricFlow.{u} (I o))
    {S : ℕ → Set ℝ} (G : ∀ i, MetricFlow.{u} (S i)) :
    ∀ o : Option ℕ, MetricFlow.{u} (o.elim (I none) S)
  | none => F none
  | some i => G i

/-! ## The children -/

/-- **Child (D2): transport along right-null flow isometries.** Let `C` be a correspondence of
flows `F o` over `A`, and `e i : G i → F (some i)` right-null flow isometries. Then there is a
correspondence `C'` over `A' = A` of the family `F none, G 0, G 1, …` in which
(i) `𝔽`-distances on compact windows of conjugate flows compatible through `e` are at most those
in `C`, and
(ii) if `I_∞ ⊆ I_i ⊆ S_i`, point convergence within `C'` gives point convergence within `C` of
the images (eventually at common times of `e i`).
*Source:* Bamler II (arXiv 2008.09298v2), Definitions 3.7, 5.4–5.5, 6.7, 6.10.
*Why true:* take `C' = C.transportAEFlowIsometry` with `e none = id` (the same construction:
times `C.times i ∩ (e i).times`, embeddings `C.embedding i ∘ (e i).iso.slice`). (i) is
`fDistanceWithin_restrictTime_transportAEFlowIsometry_le`, whose only use of nullity is
`volume_diff_commonTimes_transport`, which uses `null_right` alone. (ii) is
`thm1528Pole_pointConvergesWithin_of_transport` with the set equalities `I_i ∩ (-∞, t) =
S_i ∩ (-∞, t)` replaced by: every `[a, b] ⊆ I_∞ ∩ (-∞, t_∞)` lies in `I_i`, and
`I_i ∩ (-∞, t_i) ⊆ S_i ∩ (-∞, t_i)`; the agreement clause
`(I_i ∩ (-∞,t_i) ∩ A_{ab}) \ E = (I_∞ ∩ (-∞,t_∞) ∩ A_{ab}) \ E` follows from the transported one
by these two inclusions, and the Wasserstein clause is the transported one restricted to
`t ∈ I_i`. *Size:* ~150. -/
def RightNullTransportStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (F : ∀ o, MetricFlow.{0} (I o)) {A : Set ℝ}
    (C : Correspondence.{0, 0} F A) {S : ℕ → Set ℝ} (G : ∀ i, MetricFlow.{0} (S i))
    (e : ∀ i, RightNullFlowIsometry (G i) (F (some i))) (A' : Set ℝ), A' = A →
    (∀ i, I (some i) ⊆ S i) → (∀ i, I none ⊆ I (some i)) →
    ∃ C' : Correspondence.{0, 0} (rightNullSourceFamily F G) A',
      (∀ (μ : ∀ o, (F o).ConjugateHeatFlow) (ν : ∀ i, (G i).ConjugateHeatFlow),
        (∀ i, (e i).iso.mapConjugateHeatFlow ((ν i).restrict _ (e i).subset_left) =
          (μ (some i)).restrict _ (e i).subset_right) →
        ∀ a b : ℝ,
        Tendsto (fun k => (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
          (some k) none (μ (some k)) (μ none) ∅) atTop (𝓝 0) →
        Tendsto (fun k =>
          (C'.restrictTime (inter_subset_left : A' ∩ Icc a b ⊆ A')).fDistanceWithin
            (some k) none (ν k) (μ none) ∅) atTop (𝓝 0)) ∧
      ∀ (T : ∀ o : Option ℕ, (o.elim (I none) S : Set ℝ))
        (x : ∀ o, (rightNullSourceFamily F G o).Slice (T o)) (J : Set ℝ),
        C'.PointConvergesWithin T x J → ∀ y : ∀ o, (F o).SpaceTime,
        y none = ⟨T none, x none⟩ →
        (∀ᶠ k in atTop, ∃ h : (T (some k) : ℝ) ∈ (e k).times,
          y (some k) = (e k).image ⟨T (some k), x (some k)⟩ h) →
        C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (D1): the full-row source of a row ending at its pole.** For a row `X` with
`IsGreatest X.D X.T` there are a time domain `D` (order-connected, regular interior, greatest
time `0`, containing `-1` and the slab `[shiftStart, 0]`), a Ricci flow `Sol` on
`ModelChanged E X.M`
with heat kernel `K` on `D`, whose entropy at the pole is `≥ -Y` and whose curvature radius is the
row radius `r_Rm^{X}(x, T + t)` exactly, and a right-null flow isometry onto the slab pair on
`(shiftStart, 0)` which is the identity on points and carries the pole kernel to the slab
conjugate.
In TeX: the translated row $(M, (g_{T + t})_{t \in D - T})$ of l.4471–4480.
*Why true:* `D = D_X - T_X` with `parabolicSolution X.S X.T 1` read through
`modelChangedSolution`, kernel `X.shiftKernel` (the rescaled full kernel
`rescaledKernel _ X.K 1 X.T`),
`interval`/`regular`/`flow`/`kernel` of `X` transported by the parabolic rescaling; entropy as
`LimitRow.pole_entropy`; radius by `curvatureRadius_parabolicSolution` and
`curvatureRadius_modelChanged` (as in `LimitRow.pole_curvatureRadius_ge`, without the carrier
comparison); slab inclusion `shift_slab_subset`; the isometry and kernel compatibility as
`LimitRow.poleAEFlowIsometry` / `poleAEFlowIsometry_map` (same metric and kernel on
`(shiftStart, 0)`), dropping `null_left`. *Size:* ~120. -/
def LimitRowFullRowSourceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (X : LimitRow.{0} E Y), IsGreatest X.D.carrier X.T →
  ∃ (D : RealTimeInterval)
    (Sol : SolutionOn (I := 𝓡 (Module.finrank ℝ E)) (M := ModelChanged E X.M) D)
    (hi : OrdConnected D.carrier) (_hreg : interior D.carrier ⊆ D.regular)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn Sol.base.metric D.carrier)
    (K : KernelFunction (ModelChanged E X.M))
    (hK : IsEvolvingHeatKernelOn Sol.base.metric D.carrier K)
    (hT : IsGreatest D.carrier 0),
    (0 : ℝ) - 1 ∈ D.carrier ∧
    -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy Sol.base.metric K (0 - 1) 0
      (X.p : ModelChanged E X.M) ∧
    Icc X.shiftStart 0 ⊆ D.carrier ∧
    (∀ (x : ModelChanged E X.M) (t : ℝ),
      curvatureRadius Sol x t = curvatureRadius X.S x (X.T + t)) ∧
    ∃ e : RightNullFlowIsometry (metricFlowOfRicciFlowOn hi hf hK) X.slabPair.flow,
      e.times = Ioo X.shiftStart 0 ∧
      (∀ (t : e.times) (x : ModelChanged E X.M),
        ((e.iso.slice t x : X.slabPair.flow.Slice ⟨t, e.subset_right t.2⟩).val : X.M) = x) ∧
      e.iso.mapConjugateHeatFlow
          (((metricFlowOfRicciFlowOn hi hf hK).conjugateHeatKernelOfGreatest hT
            (X.p : ModelChanged E X.M)).restrict _ e.subset_left) =
        X.slabPair.conjugate.restrict _ e.subset_right

variable (E) in
/-- **Child (D3): assembly of the distance and radius clauses of (W3a-D).** Given the data of
(W3a-D), full-row sources as in (D1) for the rows `Z (φ i)`, and a correspondence `C'` of the
limit and the sources over `R.times` with the two properties of (D2), the pole kernels converge
on every compact `[a, b] ⊆ (-S, 0]` (eventually inside `D_i`) and source radii at points
converging to `z` (time `< 0`) converge to `r̃ z`.
*Why true:* port of `thm1528FullSublevelCoverPole`'s `hdist` / `hR`. Distances: `[a, b] ⊆
(-S, 0] ⊆ [shiftStart_i, 0] ⊆ D_i` (`shiftStart = -ε_i⁻¹ < -S`); (D2)(i) with
`μ = limitRowFamilyOn` conjugates, `ν` the source pole kernels (compatible by (D1)), and
`R.conjugate = ν_{p∞}` (`thm1528_conjugate_eq_poleKernel`); the `C`-distances tend to `0` by
`IsLimitRowSlabLimitOn`. Radii: a converging source sequence has times eventually in
`(a', 0) ⊆ (-S, 0) ⊆ (shiftStart_i, 0) = (e i).times`, `-S < a' < t(z)`; (D2)(ii) gives point
convergence in `C` of the images (identity on points), hence within the window `(a', 0)` of a
tail (`restrictCorrespondence_pointConvergesWithin_of_mem`), and `IsThm1528RadiusOn` gives the
limit of the row radii, which are the source radii by (D1). *Size:* ~150. -/
def LimitRowPoleOriginalAssemblyStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y),
    (∀ i, IsGreatest (Z i).D.carrier (Z i).T) →
    ∀ S : ℝ, (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ rad : R.flow.SpaceTime → ℝ≥0∞,
      (∀ (a : ℝ) (M : ℕ), -S < a →
        Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
        IsThm1528RadiusOn Z φ R C M a rad) →
    ∀ (hTinf : IsGreatest R.times 0) (pinf : R.flow.Slice ⟨0, hTinf.1⟩)
      (D : ℕ → RealTimeInterval)
      (Sol : ∀ i, SolutionOn (I := 𝓡 (Module.finrank ℝ E))
        (M := ModelChanged E (Z (φ i)).M) (D i))
      (hi : ∀ i, OrdConnected (D i).carrier)
      (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (Sol i).base.metric (D i).carrier)
      (K : ∀ i, KernelFunction (ModelChanged E (Z (φ i)).M))
      (hK : ∀ i, IsEvolvingHeatKernelOn (Sol i).base.metric (D i).carrier (K i))
      (hT : ∀ i, IsGreatest (D i).carrier 0),
    (∀ i, Icc (Z (φ i)).shiftStart 0 ⊆ (D i).carrier) →
    (∀ i (x : ModelChanged E (Z (φ i)).M) (t : ℝ),
      curvatureRadius (Sol i) x t = curvatureRadius (Z (φ i)).S x ((Z (φ i)).T + t)) →
    ∀ e : ∀ i, RightNullFlowIsometry (metricFlowOfRicciFlowOn (hi i) (hf i) (hK i))
      (Z (φ i)).slabPair.flow,
    (∀ i, (e i).times = Ioo (Z (φ i)).shiftStart 0) →
    (∀ i (t : (e i).times) (x : ModelChanged E (Z (φ i)).M),
      (((e i).iso.slice t x : (Z (φ i)).slabPair.flow.Slice ⟨t, (e i).subset_right t.2⟩).val :
        (Z (φ i)).M) = x) →
    (∀ i, (e i).iso.mapConjugateHeatFlow
        (((metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)).conjugateHeatKernelOfGreatest (hT i)
          ((Z (φ i)).p : ModelChanged E (Z (φ i)).M)).restrict _ (e i).subset_left) =
      (Z (φ i)).slabPair.conjugate.restrict _ (e i).subset_right) →
    ∀ C' : MetricFlow.Correspondence.{0, 0}
      (rightNullSourceFamily (fun o => (limitRowFamilyOn Z φ R o).flow)
        (fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i))) R.times,
    (∀ (μ : ∀ o, (limitRowFamilyOn Z φ R o).flow.ConjugateHeatFlow)
        (ν : ∀ i, (metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)).ConjugateHeatFlow),
      (∀ i, (e i).iso.mapConjugateHeatFlow ((ν i).restrict _ (e i).subset_left) =
        (μ (some i)).restrict _ (e i).subset_right) →
      ∀ a b : ℝ,
      Tendsto (fun k => (C.restrictTime
        (inter_subset_left : Ioc (-S) 0 ∩ Icc a b ⊆ Ioc (-S) 0)).fDistanceWithin
        (some k) none (μ (some k)) (μ none) ∅) atTop (𝓝 0) →
      Tendsto (fun k =>
        (C'.restrictTime (inter_subset_left : R.times ∩ Icc a b ⊆ R.times)).fDistanceWithin
          (some k) none (ν k) (μ none) ∅) atTop (𝓝 0)) →
    (∀ (T : ∀ o : Option ℕ, (o.elim R.times (fun i => (D i).carrier) : Set ℝ))
        (x : ∀ o, (rightNullSourceFamily (fun o => (limitRowFamilyOn Z φ R o).flow)
          (fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)) o).Slice (T o)) (J : Set ℝ),
        C'.PointConvergesWithin T x J →
        ∀ y : ∀ o, (limitRowFamilyOn Z φ R o).flow.SpaceTime,
        y none = ⟨T none, x none⟩ →
        (∀ᶠ k in atTop, ∃ h : (T (some k) : ℝ) ∈ (e k).times,
          y (some k) = (e k).image ⟨T (some k), x (some k)⟩ h) →
        C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J) →
    (∀ a b : ℝ, Icc a b ⊆ R.times →
      (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
      Tendsto (fun i => (C'.restrictTime
        (inter_subset_left : R.times ∩ Icc a b ⊆ R.times)).fDistanceWithin
        (some i) none
        ((metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)).conjugateHeatKernelOfGreatest
          (hT i) ((Z (φ i)).p : ModelChanged E (Z (φ i)).M))
        (R.flow.conjugateHeatKernelOfGreatest hTinf pinf) ∅) atTop (𝓝 0)) ∧
    ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 →
      ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, ModelChanged E (Z (φ i)).M),
        C'.PointConvergesWithin
          (fun o => match o with | none => z.time | some i => t i)
          (fun o => match o with | none => z.point | some i => x i) ∅ →
        Tendsto (fun i => curvatureRadius (Sol i) (x i) (t i)) atTop (𝓝 (rad z))

/-! ## (D1) proved: the full translated row -/

/-- Around each time of an order-connected set `J` that contains a nondegenerate slab there is a
nondegenerate slab inside `J` which is a `J`-neighbourhood of that time (copy of
`exists_slab_nhdsWithin_of_ordConnected`, whose file imports Nash modules). -/
private theorem j341_exists_slab_nhdsWithin {J : Set ℝ} (hJ : OrdConnected J) {a b : ℝ}
    (hab : a < b) (habJ : Icc a b ⊆ J) {t : ℝ} (ht : t ∈ J) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ J ∧ t ∈ Icc c d ∧ ∃ N ∈ 𝓝 t, J ∩ N ⊆ Icc c d := by
  have ha : a ∈ J := habJ ⟨le_rfl, hab.le⟩
  have hb : b ∈ J := habJ ⟨hab.le, le_rfl⟩
  by_cases h1 : ∃ s ∈ J, s < t
  · obtain ⟨s, hs, hst⟩ := h1
    by_cases h2 : ∃ s' ∈ J, t < s'
    · obtain ⟨s', hs', hts'⟩ := h2
      exact ⟨s, s', hst.trans hts', hJ.out hs hs', ⟨hst.le, hts'.le⟩, Ioo s s',
        Ioo_mem_nhds hst hts', fun z hz => Ioo_subset_Icc_self hz.2⟩
    · push Not at h2
      exact ⟨s, t, hst, hJ.out hs ht, ⟨hst.le, le_rfl⟩, Ioi s, Ioi_mem_nhds hst,
        fun z hz => ⟨hz.2.le, h2 z hz.1⟩⟩
  · push Not at h1
    have h2 : t < b := (h1 a ha).trans_lt hab
    exact ⟨t, b, h2, hJ.out ht hb, ⟨le_rfl, h2.le⟩, Iio b, Iio_mem_nhds h2,
      fun z hz => ⟨h1 z hz.1, hz.2.le⟩⟩

/-- Model change of a Ricci flow on an order-connected time set containing a nondegenerate slab
(copy of `isRicciFlowOn_modelChanged_of_ordConnected`). -/
private theorem j341_isRicciFlowOn_modelChanged_of_ordConnected {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {J : Set ℝ} (hJ : OrdConnected J) {a b : ℝ}
    (hab : a < b) (habJ : Icc a b ⊆ J) (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn (fun t => modelChangedMetric (g t)) J := by
  refine ⟨fun q hq => ?_, fun t ht x v w => ?_⟩
  · obtain ⟨c, d, hcd, hsub, hq1, N, hN, hJN⟩ := j341_exists_slab_nhdsWithin hJ hab habJ hq.1
    obtain ⟨U, hU, l, hl, heq⟩ :=
      (isRicciFlowOn_modelChanged hcd (hg.mono hsub)).metric_local_extension q ⟨hq1, trivial⟩
    refine ⟨U ∩ (N ×ˢ univ), inter_mem hU (prod_mem_nhds hN univ_mem), l,
      hl.mono inter_subset_left, fun z hz hzJ => heq z hz.1 ⟨hJN ⟨hzJ.1, hz.2.1⟩, trivial⟩⟩
  · obtain ⟨c, d, hcd, hsub, ht1, N, hN, hJN⟩ := j341_exists_slab_nhdsWithin hJ hab habJ ht
    have hslab := isRicciFlowOn_modelChanged hcd (hg.mono hsub)
    refine (hslab.equation t ht1 x v w).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨N, hN, fun z hz => hJN ⟨hz.2, hz.1⟩⟩

namespace LimitRow

variable {Y : ℝ} (X : LimitRow.{0} E Y)

private local instance : MeasurableSpace X.M := borel _
private local instance : BorelSpace X.M := ⟨rfl⟩

theorem fullSource_T_mem : X.T ∈ X.D.carrier := X.window ⟨X.start_lt.le, le_rfl⟩

/-- The translated time domain `D - T` of the whole row. -/
def fullInterval : RealTimeInterval := parabolicInterval X.D X.T 1 X.fullSource_T_mem

/-- The whole translated row, read in the model `ℝ^{dim E}`. -/
def fullSolution :
    SolutionOn (I := 𝓡 (Module.finrank ℝ E)) (M := ModelChanged E X.M) X.fullInterval :=
  modelChangedSolution (parabolicSolution X.S X.T 1 one_pos X.fullSource_T_mem)

theorem full_ordConnected : OrdConnected X.fullInterval.carrier :=
  parabolicInterval_ordConnected X.interval X.T 1 one_pos _

theorem full_regular : interior X.fullInterval.carrier ⊆ X.fullInterval.regular :=
  parabolicInterval_interior_subset_regular X.regular X.T 1 one_pos _

theorem full_slab_subset : Icc X.shiftStart 0 ⊆ X.fullInterval.carrier :=
  X.shift_slab_subset

theorem full_isRicciFlowOn :
    RicciFlow.Geometry.Flow.IsRicciFlowOn X.fullSolution.base.metric X.fullInterval.carrier :=
  j341_isRicciFlowOn_modelChanged_of_ordConnected X.full_ordConnected X.shiftStart_lt
    X.full_slab_subset (X.flow.parabolic 1 one_pos X.T)

theorem full_isEvolvingHeatKernelOn :
    IsEvolvingHeatKernelOn X.fullSolution.base.metric X.fullInterval.carrier
      (X.shiftKernel : KernelFunction (ModelChanged E X.M)) :=
  isEvolvingHeatKernelOn_modelChanged
    (X.kernel.parabolic_rescale X.flow.metric_local_extension 1 one_pos X.T)
    (X.flow.parabolic 1 one_pos X.T).metric_local_extension

theorem isGreatest_full (hTD : IsGreatest X.D.carrier X.T) :
    IsGreatest X.fullInterval.carrier 0 := by
  refine ⟨?_, fun s hs => ?_⟩
  · change X.T + 0 / 1 ∈ X.D.carrier
    simpa using hTD.1
  · have hs' : X.T + s / 1 ∈ X.D.carrier := hs
    rw [div_one] at hs'
    linarith [hTD.2 hs']

/-- The curvature radius of the full source is the row radius. -/
theorem full_curvatureRadius (x : X.M) (t : ℝ) :
    curvatureRadius X.fullSolution (x : ModelChanged E X.M) t =
      curvatureRadius X.S x (X.T + t) := by
  have h := curvatureRadius_parabolicSolution X.S X.T 1 one_pos X.fullSource_T_mem t x
  have hp : parabolicTime X.T 1 t = X.T + t := by simp [parabolicTime]
  rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul, hp] at h
  change curvatureRadius (modelChangedSolution (D := parabolicInterval X.D X.T 1 X.fullSource_T_mem)
    (parabolicSolution X.S X.T 1 one_pos X.fullSource_T_mem)) (x : ModelChanged E X.M) t = _
  rw [curvatureRadius_modelChanged, ← h]

variable [NeZero (Module.finrank ℝ E)]

/-- The metric flow of the full source. -/
def fullFlow : MetricFlow.{0} X.fullInterval.carrier :=
  metricFlowOfRicciFlowOn X.full_ordConnected X.full_isRicciFlowOn X.full_isEvolvingHeatKernelOn

/-- **The full source is the row's slab pair on `(shiftStart, 0)`**, null only on the slab
side. -/
def fullRightNull : RightNullFlowIsometry X.fullFlow X.slabPair.flow where
  times := Ioo X.shiftStart 0
  subset_left := Ioo_subset_Icc_self.trans X.full_slab_subset
  subset_right := Ioo_subset_Icc_self
  null_right := by
    apply measure_mono_null (t := {X.shiftStart, 0})
    · intro t ht
      rcases eq_or_lt_of_le ht.1.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (eq_of_le_of_not_lt ht.1.2 fun h' => ht.2 ⟨h, h'⟩)
    · exact (Set.toFinite _).measure_zero _
  iso :=
    (modelChangeFlowIsometry ordConnected_Ioo
      (X.shift_isRicciFlowOn.mono Ioo_subset_Icc_self)
      (X.shift_isEvolvingHeatKernelOn.mono Ioo_subset_Icc_self)
      (X.full_isRicciFlowOn.mono (Ioo_subset_Icc_self.trans X.full_slab_subset))
      (X.full_isEvolvingHeatKernelOn.mono (Ioo_subset_Icc_self.trans X.full_slab_subset))).trans
    (ofConjugateHeatFlowSupportFlowIsometry X.slabConjugate Ioo_subset_Icc_self
      X.thm1528Pole_slabConjugate_support_eq_univ).symm

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf in
/-- The full-source kernel from the pole is carried to the slab pair's distinguished flow. -/
theorem fullRightNull_map (hTD : IsGreatest X.D.carrier X.T) :
    X.fullRightNull.iso.mapConjugateHeatFlow
        ((X.fullFlow.conjugateHeatKernelOfGreatest (X.isGreatest_full hTD)
          (show ModelChanged E X.M from X.p)).restrict _ X.fullRightNull.subset_left) =
      X.slabPair.conjugate.restrict _ X.fullRightNull.subset_right := by
  apply MetricFlow.ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  refine (MetricFlow.FlowIsometry.mapConjugateHeatFlow_probability _ _ t).trans ?_
  have ht : (t : ℝ) ∈ Icc X.shiftStart 0 := Ioo_subset_Icc_self t.2
  apply (X.slabConjugate.restrictSupport_measurableEmbedding ⟨t, ht⟩).map_injective
  refine (Measure.map_map
    (X.slabConjugate.restrictSupport_measurableEmbedding ⟨t, ht⟩).measurable
    (X.fullRightNull.iso.slice t).continuous.measurable).trans ?_
  refine Measure.map_id'.trans ?_
  refine Eq.trans ?_ (X.slabConjugate.map_onSupport_probability ⟨t, ht⟩).symm
  have hsrc := (MetricFlow.conjugateHeatKernelOfGreatest_probability _ (X.isGreatest_full hTD)
    (show ModelChanged E X.M from X.p) ⟨t, X.fullRightNull.subset_left t.2⟩).trans
      (metricFlowOfRicciFlowOn_kernel X.full_ordConnected X.full_isRicciFlowOn
        X.full_isEvolvingHeatKernelOn _ _)
  have hslab := (MetricFlow.conjugateHeatKernelOfGreatest_probability _ X.isGreatest_slab
    (show X.M from X.p) ⟨t, ht⟩).trans (metricFlowOfRicciFlowOn_kernel ordConnected_Icc
      X.shift_isRicciFlowOn X.shift_isEvolvingHeatKernelOn _ _)
  refine (hsrc.trans ?_).trans hslab.symm
  have hv : sliceVolume X.fullSolution.base.metric = sliceVolume X.shiftMetric :=
    funext (sliceVolume_modelChanged X.shiftMetric)
  unfold conjugateKernelMeasure
  rw [hv]
  rfl

end LimitRow

/-- **(D1) proved.** The full translated row `D - T`, read in `ℝ^{dim E}`, with kernel
`shiftKernel`. -/
theorem limitRowFullRowSource : LimitRowFullRowSourceStatement E := by
  intro _ Y X hTD
  exact ⟨X.fullInterval, X.fullSolution, X.full_ordConnected, X.full_regular,
    X.full_isRicciFlowOn, _, X.full_isEvolvingHeatKernelOn, X.isGreatest_full hTD,
    X.full_slab_subset ⟨X.thm1528Pole_shiftStart_lt_neg_one.le, by norm_num⟩, X.pole_entropy,
    X.full_slab_subset, fun x t => X.full_curvatureRadius x t, X.fullRightNull, rfl, fun _ _ => rfl,
    X.fullRightNull_map hTD⟩

/-! ## (W3a-D) over (D1), (D2), (D3) -/

/-- Every limit time lies in each row slab: `(-S, 0] ⊆ [-ε_k⁻¹, 0] = [shiftStart, 0]`. -/
theorem limitRowPole_Ioc_subset_slab {Y : ℝ} (X : LimitRow.{0} E Y) {S : ℝ}
    (hS : S < X.tolerance⁻¹) : Ioc (-S) 0 ⊆ Icc X.shiftStart 0 := by
  intro t ht
  have h : X.shiftStart = -X.tolerance⁻¹ := by
    simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  exact ⟨by rw [h]; linarith [ht.1], ht.2⟩

/-- **(W3a-D) over (D1), (D2), (D3).** Choose the full-row sources of (D1) for the rows
`Z (φ i)`, transport `C` along their right-null isometries by (D2), and read off the distance
and radius clauses by (D3). -/
theorem limitRowSlabLimitOnPoleOriginalData_of_children
    (h1 : LimitRowFullRowSourceStatement E) (h2 : RightNullTransportStatement)
    (h3 : LimitRowPoleOriginalAssemblyStatement E) :
    LimitRowSlabLimitOnPoleOriginalDataStatement E := by
  intro _ Y Z hTZ S hS φ R C hZ rad hrad hTinf pinf
  choose D Sol hi hreg hf K hK hT hanc hN hslab hradeq e he hslice hcomp using
    fun i => h1 (Z (φ i)) (hTZ (φ i))
  have hRt : R.times = Ioc (-S) 0 := hZ.2.1
  obtain ⟨C', hd, hp⟩ := h2 (fun o => (limitRowFamilyOn Z φ R o).flow) C
    (fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)) e R.times hRt hslab
    (fun i => show R.times ⊆ Icc (Z (φ i)).shiftStart 0 by
      rw [hRt]; exact limitRowPole_Ioc_subset_slab (Z (φ i)) (hS (φ i)))
  exact ⟨D, Sol, hi, hreg, hf, K, hK, hT, hanc, hN, C',
    h3 Z hTZ S hS φ R C hZ rad hrad hTinf pinf D Sol hi hf K hK hT hslab hradeq e he hslice
      hcomp C' hd hp⟩

end RicciFlow.Bamler.Structure
