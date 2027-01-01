/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import RicciFlow.Bamler.MetricFlow.LimitMapDensityIdentity
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Geometry.Operator.HeatLocalIsometry
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Topology.SigmaCompactOpen

/-!
# Restriction of an atlas member to an open part of its image (lane item A0b)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21 in the owner's atlas form (`ConvergenceChart`, frozen in `ConvergenceChart`). The
atlas theorem (lane L9, item A2) shrinks atlas members to make the atlas locally finite and to
place chart images inside prescribed open sets; this file supplies the restriction, as planned by
scout S-L9 (the project notes, probe l.209–240). It proves no claim of the paper; all
results are infrastructure (label P).

## Main definitions and results

- `RegularChart.restrictOpen`: **a regular chart restricted** to an open subset `V` of its chart
  manifold and to a relatively open order-connected set of times `T ⊆ φ.times` (Definition 9.11,
  conditions (2)–(5), for the restricted data). The data are the probe's: carrier `↥V`, times
  `T`, metric `(φ.metric t).restrictOpen V`, slices `φ.slice ⟨t, _⟩ p.1`; the space-time map is
  that of `φ` on `V × T` (`RegularChart.toSpaceTime_restrictOpen`, by `rfl`). The probe's
  placeholder name was `restrictS9`.
- `MetricTendsto.restrict`, `ConvergesIff.restrict`, `ConjugateTendsto.restrict`: the chartwise
  forms of Theorem 9.21(a) (metric line), (c) and (f) pass to the restricted limit chart, with the
  stage charts unchanged and the maps `toCarrier n ∘ Subtype.val` (P-L9A's route), for arbitrary
  data, hence along every further subsequence.
- `ConvergenceChart.restrict`, `ConvergenceChart.exists_restrict` (probe l.235): **an atlas
  member restricted to an open part `φ_∞(V × T)` of its image** is an atlas member.

Generic lemmas: `localPullMetric_comp_subtype_val` (pull-backs along `f ∘ val` are restrictions),
`inner_mfderiv_subtype_val`, `isHeatOn_restrictOpen` and `isConjugateHeatOn_restrictOpen` (heat
and conjugate heat flows restrict to open subsets), `RegularChart.sigmaCompactSpace_opens`,
`RegularChart.comap_slice_val_eq_withDensity` (density identities restrict),
`CInfLocConvergesOn.mono` and `CInfLocConvergesOn.comp_val` (`C^∞_loc` convergence restricted to
an open subset `ℝ × V`, transported under `id × val`). The open-inclusion local diffeomorphism
`isLocalDiffeomorph_subtype_val` is DifferentialGeometry's.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-! ## Generic lemmas -/

section Generic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- **Pull-backs along a map restricted to an open subset are restrictions**: for a local
diffeomorphism `f : M → N` and an open `U ⊆ M`, the pull-back of `g` along `f ∘ val` is the
restriction to `U` of the pull-back along `f` (`localPullMetric_comp`,
`localPullMetric_subtype_val`). With `metricDerivNormSupOn_restrictOpen` it moves `C^m` estimates
of pulled-back metrics from `M` to `U`. -/
theorem localPullMetric_comp_subtype_val (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (U : TopologicalSpace.Opens M)
    (hfU : IsLocalDiffeomorph I J ∞ (f ∘ (Subtype.val : U → M))) :
    localPullMetric g (f ∘ (Subtype.val : U → M)) hfU =
      (localPullMetric g f hf).restrictOpen U := by
  rw [← localPullMetric_subtype_val (localPullMetric g f hf) U,
    localPullMetric_comp g f Subtype.val hf (isLocalDiffeomorph_subtype_val U) hfU]

/-- **The inclusion of an open subset is an isometry onto its image**: the metric `g` read through
the differential of `val : U → M` is the restriction `g|_U` (`localPullMetric_subtype_val`). -/
theorem inner_mfderiv_subtype_val (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (a : U) (v₁ v₂ : TangentSpace I a) :
    g.inner (a : M) (mfderiv I I (Subtype.val : U → M) a v₁)
        (mfderiv I I (Subtype.val : U → M) a v₂) =
      (g.restrictOpen U).inner a v₁ v₂ := by
  rw [← localPullMetric_subtype_val g U, localPullMetric_inner]

end Generic

section HeatRestrict

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **Heat flows restrict to open subsets**: if `w` solves the heat equation of `g` on `[c, d]`,
then `w|_U` solves that of `g|_U` (`IsHeatOn.comp_isLocalDiffeomorph` along the isometric
inclusion `val : U → M`). -/
theorem isHeatOn_restrictOpen {g : ℝ → SmoothRiemannianMetric (𝓡 n) M}
    (U : TopologicalSpace.Opens M) {c d : ℝ} {hcd : c ≤ d} {w : ℝ → M → ℝ}
    (hw : DifferentialGeometry.Analysis.Parabolic.IsHeatOn
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closed c d hcd)
      (leviCivitaFamily g) w) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatOn
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closed c d hcd)
      (leviCivitaFamily fun t => (g t).restrictOpen U) (fun t => w t ∘ (Subtype.val : U → M)) :=
  IsHeatOn.comp_isLocalDiffeomorph (χ := (Subtype.val : U → M)) hw
    (isLocalDiffeomorph_subtype_val U) fun r _ a v₁ v₂ => inner_mfderiv_subtype_val (g r) U a v₁ v₂

/-- **Conjugate heat flows restrict to open subsets**: if `w` solves the conjugate heat equation
of `g` on `[c, d]` and `g` is differentiable in time at the open times, then `w|_U` solves that
of `g|_U` (`IsConjugateHeatOn.comp_isLocalDiffeomorph` along `val : U → M`). -/
theorem isConjugateHeatOn_restrictOpen {g : ℝ → SmoothRiemannianMetric (𝓡 n) M}
    (U : TopologicalSpace.Opens M) {c d : ℝ} {w : ℝ → M → ℝ} (hw : IsConjugateHeatOn g c d w)
    (hdiff : ∀ t ∈ Ioo c d, ∀ (y : M) (v₁ v₂ : TangentSpace (𝓡 n) y),
      DifferentiableAt ℝ (fun s => (g s).inner y v₁ v₂) t) :
    IsConjugateHeatOn (fun t => (g t).restrictOpen U) c d
      (fun t => w t ∘ (Subtype.val : U → M)) :=
  IsConjugateHeatOn.comp_isLocalDiffeomorph (χ := (Subtype.val : U → M)) hw
    (isLocalDiffeomorph_subtype_val U)
    (fun r _ a v₁ v₂ => inner_mfderiv_subtype_val (g r) U a v₁ v₂) hdiff

end HeatRestrict

/-- **`C^∞_loc` convergence restricts to smaller sets.** -/
theorem CInfLocConvergesOn.mono {n : ℕ} {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {S S' : Set (ℝ × M)} {f : ℕ → ℝ × M → ℝ}
    {fInf : ℝ × M → ℝ} (h : CInfLocConvergesOn (n := n) S f fInf) (hS : S' ⊆ S) :
    CInfLocConvergesOn (n := n) S' f fInf :=
  ⟨h.1.mono hS, fun c hc K hK hKU => h.2 c hc K hK fun _ hx => ⟨(hKU hx).1, hS (hKU hx).2⟩⟩

/-- **`C^∞_loc` convergence restricted to an open subset**: if `f_k → f_∞` in `C^∞_loc` on
`S ⊆ ℝ × M`, `V ⊆ M` is open and `S' ⊆ ℝ × V` is open with `(id × val)(S') ⊆ S`, then the
functions `g_k = f_k ∘ (id × val)` converge in `C^∞_loc` on `S'` to any `g_∞` that agrees with
`f_∞ ∘ (id × val)` on `S'`. A chart `c` of `ℝ × V` is moved to the chart `(id × val)⁻¹ ≫ c` of
`ℝ × M`, with the same target and inverse `(id × val) ∘ c⁻¹`; the limits agree near every point
of the open set `c.target ∩ c⁻¹(S')`, so their iterated derivatives agree there. -/
theorem CInfLocConvergesOn.comp_val {n : ℕ} {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (V : TopologicalSpace.Opens M)
    {S : Set (ℝ × M)} {f : ℕ → ℝ × M → ℝ} {fInf : ℝ × M → ℝ}
    (h : CInfLocConvergesOn (n := n) S f fInf) {S' : Set (ℝ × V)} (hS' : IsOpen S')
    (hmaps : ∀ z ∈ S', ((z.1, (z.2 : M)) : ℝ × M) ∈ S) {g : ℕ → ℝ × V → ℝ}
    (hg : ∀ k z, g k z = f k (z.1, z.2)) {gInf : ℝ × V → ℝ}
    (hgInf : ∀ z ∈ S', gInf z = fInf (z.1, z.2)) :
    CInfLocConvergesOn (n := n) S' g gInf := by
  set ι : ℝ × V → ℝ × M := Prod.map id Subtype.val with hιdef
  have hgι : g = fun k => f k ∘ ι := funext fun k => funext fun z => hg k z
  subst hgι
  refine ⟨(h.1.comp ι (fun z hz => hmaps z hz)
    (continuous_id.prodMap continuous_subtype_val).continuousOn).congr_right
      fun z hz => (hgInf z hz).symm, fun c hc => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · intro K _ hKU p ε _
    exact ⟨0, fun _ _ _ _ x hx => isEmptyElim (c.symm x).2⟩
  have hιo : IsOpenEmbedding ι := IsOpenEmbedding.id.prodMap V.isOpen.isOpenEmbedding_subtypeVal
  let e := hιo.toOpenPartialHomeomorph ι
  let c₀ := e.symm.trans c
  have hsymm : ∀ z, c₀.symm z = ι (c.symm z) := fun z => rfl
  have htarget : ∀ z ∈ c.target, z ∈ c₀.target := fun z hz => ⟨hz, mem_univ _⟩
  have hιs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ ι :=
    contMDiff_id.prodMap contMDiff_subtype_val
  have hc₀ : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ c₀.symm
      c₀.target :=
    ((hιs.comp_contMDiffOn hc).mono inter_subset_left).congr fun z _ => hsymm z
  have hW : IsOpen (c.target ∩ c.symm ⁻¹' S') :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hS'
  intro K hK hKU p ε hε
  have hK₀ : K ⊆ c₀.target ∩ c₀.symm ⁻¹' S := fun x hx =>
    ⟨htarget x (hKU hx).1, by rw [mem_preimage, hsymm]; exact hmaps _ (hKU hx).2⟩
  obtain ⟨k₀, hk₀⟩ := h.2 c₀ hc₀ K hK hK₀ p ε hε
  refine ⟨k₀, fun k hk r hr x hx => ?_⟩
  have hloc : (fun y => (f k ∘ ι) (c.symm y) - gInf (c.symm y)) =ᶠ[𝓝 x]
      fun y => f k (c₀.symm y) - fInf (c₀.symm y) := by
    filter_upwards [hW.mem_nhds (hKU hx)] with y hy
    rw [hgInf _ hy.2, hsymm]
    rfl
  have key := (hloc.iteratedFDeriv (𝕜 := ℝ) r).eq_of_nhds
  change ‖iteratedFDeriv ℝ r (fun y => (f k ∘ ι) (c.symm y) - gInf (c.symm y)) x‖ ≤ ε
  rw [key]
  exact hk₀ k hk r hr x hx

/-! ## The restricted regular chart -/

/-- **Open subsets of the manifold of a regular chart are σ-compact** (the chart manifold is a
σ-compact manifold modelled on `ℝⁿ`). -/
theorem RegularChart.sigmaCompactSpace_opens {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (φ : F.RegularChart) (V : TopologicalSpace.Opens φ.Carrier) : SigmaCompactSpace V :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen (𝓡 φ.dim) V.isOpen)

attribute [local instance] RegularChart.sigmaCompactSpace_opens

/-- **Density identities restrict to open subsets of a chart manifold**: if `φ_t^* ν = f dg'_t`,
then `(φ_t ∘ val)^* ν = f|_V d(g'_t|_V)` for an open `V ⊆ φ.Carrier`
(`Lemma923Map.comap_val_eq_withDensity_restrictOpen` with the measurable embedding `φ_t`). This is
condition (5) for `RegularChart.restrictOpen`. -/
theorem RegularChart.comap_slice_val_eq_withDensity {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (φ : F.RegularChart) (V : TopologicalSpace.Opens φ.Carrier) {t : ℝ} (ht : t ∈ φ.times)
    (ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)) {f : φ.Carrier → ℝ≥0∞}
    (hν : ν.comap (φ.slice ⟨t, ht⟩) =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity f) :
    ν.comap (fun p : V => φ.slice ⟨t, ht⟩ p) =
      (riemannianVolumeMeasure (𝓡 φ.dim) V ((φ.metric t).restrictOpen V)).withDensity
        fun p => f p := by
  exact Lemma923Map.comap_val_eq_withDensity_restrictOpen (φ.metric t) V
    (φ.measurableEmbedding_slice_of_sigmaCompact ht) ν hν

/-- **Chart restriction** (S-L9 probe l.211, there `restrictS9`): a regular chart `φ` of `F`
restricted to an open subset `V` of its chart manifold and to a relatively open (`hTo`)
order-connected (`hTc`) set of times `T ⊆ φ.times` is a regular chart of `F` (journal Definition
9.11, conditions (2)–(5)). Data: dimension `φ.dim`, carrier `↥V`, times `T`, metric
`(φ.metric t).restrictOpen V`, slices `p ↦ φ.slice ⟨t, _⟩ p.1`. Conditions: (2) the space-time map
is that of `φ` composed with the open embedding `V × T ↪ φ.Carrier × φ.times`; (3) from that of
`φ` and the local equality of the distances of `g` and `g|V`; (4), (5) by pulling back along the
isometric local diffeomorphism `Subtype.val : V → φ.Carrier`. Infrastructure for the atlas form
of Theorem 9.21 (P). -/
def RegularChart.restrictOpen {I' : Set ℝ} {F : MetricFlow.{u} I'} (φ : F.RegularChart)
    (V : TopologicalSpace.Opens φ.Carrier) (T : Set ℝ) (hT : T ⊆ φ.times)
    (hTc : T.OrdConnected) (hTo : ∀ t ∈ T, T ∈ 𝓝[φ.times] t) : F.RegularChart where
  dim := φ.dim
  Carrier := V
  sigmaCompactSpace := RegularChart.sigmaCompactSpace_opens φ V
  times := T
  ordConnected_times := hTc
  times_subset := hT.trans φ.times_subset
  metric t := (φ.metric t).restrictOpen V
  isRicciFlowOn := (φ.isRicciFlowOn.restrictOpen V).mono hT
  slice t p := φ.slice ⟨t, hT t.2⟩ p.1
  isOpenEmbedding := by
    have hincl : IsOpenEmbedding (Set.inclusion hT) := by
      refine ⟨IsEmbedding.inclusion hT, ?_⟩
      rw [range_inclusion]
      refine isOpen_iff_mem_nhds.2 fun t ht => mem_nhds_subtype_iff_nhdsWithin.2 ?_
      exact mem_of_superset (inter_mem (hTo t ht) self_mem_nhdsWithin)
        fun s hs => ⟨⟨s, hs.2⟩, hs.1, rfl⟩
    exact φ.isOpenEmbedding.comp (V.isOpen.isOpenEmbedding_subtypeVal.prodMap hincl)
  localIsometry t p := by
    have : LocallyCompactSpace φ.Carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡 φ.dim)
    obtain ⟨U₀, hU₀, hU₀eq⟩ := φ.localIsometry ⟨t, hT t.2⟩ p.1
    obtain ⟨W, hW, hWeq⟩ :=
      Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq (φ.metric t) V p
    refine ⟨Subtype.val ⁻¹' (U₀ ∩ W),
      continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hU₀ hW),
      fun a ha b hb => ?_⟩
    rw [hWeq a b ha.2 hb.2]
    exact hU₀eq a ha.1 b hb.1
  heat J hJ hJc hJl u hu v hv c hc d hd hcd := by
    classical
    let w : ℝ → φ.Carrier → ℝ := fun t y =>
      if hy : y ∈ V then v t ⟨y, hy⟩ else
        if ht : t ∈ J then u.value ⟨t, ht⟩ (φ.slice ⟨t, hT (hJ ht)⟩ y) else 0
    have hw := φ.heat J (hJ.trans hT) hJc hJl u hu w (fun t ht y => by
      by_cases hy : y ∈ V
      · simp only [w, dite_eq_left hy]
        exact hv t ht ⟨y, hy⟩
      · simp only [w, dite_eq_right hy, dite_eq_left ht]) c hc d hd hcd
    have h := isHeatOn_restrictOpen V hw
    have hwv : (fun t => w t ∘ (Subtype.val : V → φ.Carrier)) = v := by
      funext t y
      simp only [Function.comp_apply, w, dite_eq_left y.2]
    rwa [hwv] at h
  conjugate J hJ hJc hJr μ := by
    obtain ⟨w, hw0, hwμ, hwh⟩ := φ.conjugate J (hJ.trans hT) hJc hJr μ
    refine ⟨fun t y => w t y, fun t ht y => hw0 t ht y, fun t ht => ?_,
      fun c hc d hd hcd => ?_⟩
    · exact RegularChart.comap_slice_val_eq_withDensity φ V (hT (hJ ht))
        (μ.probability ⟨t, ht⟩).toMeasure (f := fun y => ENNReal.ofReal (w t y)) (hwμ t ht)
    · have hIoo : Ioo c d ⊆ φ.times :=
        Ioo_subset_Icc_self.trans (φ.ordConnected_times.out (hT (hJ hc)) (hT (hJ hd)))
      exact isConjugateHeatOn_restrictOpen V (hwh c hc d hd hcd)
        fun _ ht y v₁ v₂ => φ.isRicciFlowOn.differentiableAt_inner hIoo ht y v₁ v₂

/-- **The space-time map of a restricted chart** is that of the chart on `V × T` (S-L9 probe
l.228, there `toSpaceTime_restrictS9`). -/
theorem RegularChart.toSpaceTime_restrictOpen {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (φ : F.RegularChart) (V : TopologicalSpace.Opens φ.Carrier) (T : Set ℝ) (hT : T ⊆ φ.times)
    (hTc : T.OrdConnected) (hTo : ∀ t ∈ T, T ∈ 𝓝[φ.times] t) (p : V) (t : T) :
    (RegularChart.restrictOpen φ V T hT hTc hTo).toSpaceTime (p, t) =
      φ.toSpaceTime (p.1, ⟨t, hT t.2⟩) :=
  rfl

section Data

variable {I' : Set ℝ} {F : MetricFlow.{u} I'} (φ : F.RegularChart)
  (V : TopologicalSpace.Opens φ.Carrier) (T : Set ℝ) (hT : T ⊆ φ.times) (hTc : T.OrdConnected)
  (hTo : ∀ t ∈ T, T ∈ 𝓝[φ.times] t)

/-- The times of a restricted chart are `T`. -/
@[simp] theorem RegularChart.restrictOpen_times :
    (RegularChart.restrictOpen φ V T hT hTc hTo).times = T :=
  rfl

/-- The dimension of a restricted chart is that of the chart. -/
@[simp] theorem RegularChart.restrictOpen_dim :
    (RegularChart.restrictOpen φ V T hT hTc hTo).dim = φ.dim :=
  rfl

/-- The metric of a restricted chart is the restriction of the chart metric to `V`. -/
theorem RegularChart.restrictOpen_metric (t : ℝ) :
    (RegularChart.restrictOpen φ V T hT hTc hTo).metric t = (φ.metric t).restrictOpen V :=
  rfl

/-- The slices of a restricted chart are those of the chart on `V`. -/
theorem RegularChart.restrictOpen_slice (t : T) (p : V) :
    (RegularChart.restrictOpen φ V T hT hTc hTo).slice t p = φ.slice ⟨t, hT t.2⟩ p.1 :=
  rfl

/-- **The image of a restricted chart** is the image of `V × T` under the chart. -/
theorem RegularChart.range_toSpaceTime_restrictOpen :
    range (RegularChart.restrictOpen φ V T hT hTc hTo).toSpaceTime =
      φ.toSpaceTime '' {q | q.1 ∈ V ∧ (q.2 : ℝ) ∈ T} := by
  refine Set.ext fun z => ?_
  constructor
  · rintro ⟨⟨p, t⟩, rfl⟩
    exact ⟨(p.1, ⟨t, hT t.2⟩), ⟨p.2, t.2⟩, rfl⟩
  · rintro ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
    exact ⟨(⟨p, hp⟩, ⟨t, ht⟩), rfl⟩

end Data

/-! ## The chartwise fields of Theorem 9.21 on a restricted limit chart -/

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {lim : (P none).flow.RegularChart} {chart : ∀ n : ℕ, (P (some n)).flow.RegularChart}
  {toCarrier : ∀ n : ℕ, lim.Carrier → (chart n).Carrier}

/-- **Theorem 9.21(a), metric line, on a restricted limit chart**: the chartwise metric
convergence passes to `RegularChart.restrictOpen lim V T`, with the stage charts unchanged and
the maps `toCarrier n ∘ val` (a compact `K ⊆ V` is the compact `val '' K` of `lim`;
`localPullMetric_comp_subtype_val` and `metricDerivNormSupOn_restrictOpen`). -/
theorem MetricTendsto.restrict (h : MetricTendsto P lim chart toCarrier)
    (V : TopologicalSpace.Opens lim.Carrier) (T : Set ℝ) (hT : T ⊆ lim.times)
    (hTc : T.OrdConnected) (hTo : ∀ t ∈ T, T ∈ 𝓝[lim.times] t) :
    MetricTendsto P (RegularChart.restrictOpen lim V T hT hTc hTo) chart
      (fun n p => toCarrier n p.1) := by
  intro K hK a b hab m ε hε
  filter_upwards [h (Subtype.val '' K) (hK.image continuous_subtype_val) a b (hab.trans hT) m ε
    hε] with n ⟨hn, hlt⟩
  have hn' : IsLocalDiffeomorph (𝓡 lim.dim) (𝓡 (chart n).dim) ∞
      (toCarrier n ∘ (Subtype.val : V → lim.Carrier)) :=
    isLocalDiffeomorph_comp hn (isLocalDiffeomorph_subtype_val V)
  refine ⟨hn', fun t ht => ?_⟩
  have key : metricDerivNormSupOn (M := V) K m (localPullMetric ((chart n).metric t)
      (toCarrier n ∘ (Subtype.val : V → lim.Carrier)) hn')
      ((lim.metric t).restrictOpen V) ((lim.metric t).restrictOpen V) < ε := by
    rw [localPullMetric_comp_subtype_val _ _ hn]
    exact (metricDerivNormSupOn_restrictOpen _ _ _ V K m).trans_lt (hlt t ht)
  exact key

/-- **Theorem 9.21(c) on a restricted limit chart** (P-L9A's route): `ConvergesIff` passes to
`RegularChart.restrictOpen lim V T` with the stage charts unchanged and the maps
`toCarrier n ∘ val`. At `(p, t)` it is the statement for `lim` at `(p.1, t)`: chart coordinates
converging to `(p.1, t)` eventually lie in `V` (open) and, being eventually chart times of `lim`,
in `T` (`hTo`). -/
theorem ConvergesIff.restrict (h : ConvergesIff P C J lim chart toCarrier)
    (V : TopologicalSpace.Opens lim.Carrier) (T : Set ℝ) (hT : T ⊆ lim.times)
    (hTc : T.OrdConnected) (hTo : ∀ t ∈ T, T ∈ 𝓝[lim.times] t) :
    ConvergesIff P C J (RegularChart.restrictOpen lim V T hT hTc hTo) chart
      (fun n p => toCarrier n p.1) := by
  classical
  intro p t xs
  refine (h p.1 ⟨t, hT t.2⟩ xs).trans ⟨fun ⟨q, hq, hlim⟩ => ?_, fun ⟨q, hq, hlim⟩ => ?_⟩
  · have hV : ∀ᶠ n in atTop, (q n).1 ∈ V :=
      (continuous_fst.tendsto _ |>.comp hlim).eventually (V.isOpen.mem_nhds p.2)
    have hsnd : Tendsto (fun n => (q n).2) atTop (𝓝[lim.times] (t : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).comp hlim,
        hq.mono fun n hn => hn.2.1⟩
    have hTn : ∀ᶠ n in atTop, (q n).2 ∈ T := hsnd.eventually (hTo t t.2)
    let q' : ℕ → V × ℝ := fun n => if hv : (q n).1 ∈ V then (⟨(q n).1, hv⟩, (q n).2) else (p, t)
    have hq' : ∀ n (hv : (q n).1 ∈ V), q' n = (⟨(q n).1, hv⟩, (q n).2) :=
      fun n hv => dite_eq_left hv
    refine ⟨q', ?_, ?_⟩
    · filter_upwards [hq, hV, hTn] with n ⟨hn, _, heq⟩ hv ht
      rw [hq' n hv]
      exact ⟨hn, ht, heq⟩
    · have hfst : Tendsto (fun n => ((q' n).1 : lim.Carrier)) atTop (𝓝 p.1) :=
        ((continuous_fst.tendsto _).comp hlim).congr' (hV.mono fun n hv => by
          simp only [Function.comp_apply, hq' n hv])
      have hsnd' : Tendsto (fun n => (q' n).2) atTop (𝓝 (t : ℝ)) :=
        ((continuous_snd.tendsto _).comp hlim).congr' (hV.mono fun n hv => by
          simp only [Function.comp_apply, hq' n hv])
      exact (tendsto_subtype_rng.2 hfst).prodMk_nhds hsnd'
  · refine ⟨fun n => ((q n).1.1, (q n).2), ?_, ?_⟩
    · filter_upwards [hq] with n ⟨hn, hlt, heq⟩
      exact ⟨hn, hT hlt, heq⟩
    · exact ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).continuousAt.tendsto.comp hlim

/-- **Theorem 9.21(f) on a restricted limit chart**: `ConjugateTendsto` passes to
`RegularChart.restrictOpen lim V T` with the stage charts unchanged and the maps
`toCarrier n ∘ val` (`CInfLocConvergesOn.comp_val`); the read-off limit densities agree at the
times of `interior T ⊆ T`. -/
theorem ConjugateTendsto.restrict (h : ConjugateTendsto P C lim chart toCarrier)
    (V : TopologicalSpace.Opens lim.Carrier) (T : Set ℝ) (hT : T ⊆ lim.times)
    (hTc : T.OrdConnected) (hTo : ∀ t ∈ T, T ∈ 𝓝[lim.times] t) :
    ConjugateTendsto P C (RegularChart.restrictOpen lim V T hT hTc hTo) chart
      (fun n p => toCarrier n p.1) := by
  intro T' hT' μ v J₀ hμ hv
  refine CInfLocConvergesOn.comp_val V (h T' hT' μ v J₀ hμ hv) ?_ ?_ (fun _ _ => rfl) ?_
  · exact ((isOpen_interior.preimage continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))
  · rintro z ⟨hz, hzT⟩
    exact ⟨interior_mono hT hz, hzT⟩
  · rintro z ⟨hz, -⟩
    classical
    have hzT : z.1 ∈ T := interior_subset hz
    change (if h : z.1 ∈ T then v none (lim.toSpaceTime (z.2.1, ⟨z.1, hT h⟩)) else 0) =
      if h : z.1 ∈ lim.times then v none (lim.toSpaceTime (z.2.1, ⟨z.1, h⟩)) else 0
    rw [dite_eq_left hzT, dite_eq_left (hT hzT)]

/-! ## Restriction of an atlas member -/

/-- **An atlas member restricted to an open part of its image**: the limit chart
`RegularChart.restrictOpen K.lim V T`, the stage charts of `K` and the maps
`K.toCarrier n ∘ val`; (a) and the hereditary (c), (f) along every `κ` by
`MetricTendsto.restrict`, `ConvergesIff.restrict` and `ConjugateTendsto.restrict`. The plan is
S-L9's (probe l.235), the route P-L9A's. Infrastructure (P). -/
def ConvergenceChart.restrict (K : ConvergenceChart P C J)
    (V : TopologicalSpace.Opens K.lim.Carrier) (T : Set ℝ) (hT : T ⊆ K.lim.times)
    (hTc : T.OrdConnected) (hTo : ∀ t ∈ T, T ∈ 𝓝[K.lim.times] t) : ConvergenceChart P C J where
  lim := RegularChart.restrictOpen K.lim V T hT hTc hTo
  chart := K.chart
  toCarrier n p := K.toCarrier n p.1
  eventually_embedding := K.eventually_embedding.mono fun n ⟨hsub, hinj, hloc⟩ =>
    ⟨hT.trans hsub, hinj.comp Subtype.val_injective,
      (isLocalDiffeomorph_comp hloc (isLocalDiffeomorph_subtype_val V) :
        IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart n).dim) ∞
          (K.toCarrier n ∘ (Subtype.val : V → K.lim.Carrier)))⟩
  metric_tendsto := K.metric_tendsto.restrict V T hT hTc hTo
  converges_iff κ hκ := (K.converges_iff κ hκ).restrict V T hT hTc hTo
  conjugate_tendsto κ hκ := (K.conjugate_tendsto κ hκ).restrict V T hT hTc hTo

section RestrictData

variable (K : ConvergenceChart P C J) (V : TopologicalSpace.Opens K.lim.Carrier) (T : Set ℝ)
  (hT : T ⊆ K.lim.times) (hTc : T.OrdConnected) (hTo : ∀ t ∈ T, T ∈ 𝓝[K.lim.times] t)

/-- The limit chart of a restricted atlas member is the restricted limit chart. -/
@[simp] theorem ConvergenceChart.restrict_lim :
    (K.restrict V T hT hTc hTo).lim = RegularChart.restrictOpen K.lim V T hT hTc hTo :=
  rfl

/-- The stage charts of a restricted atlas member are those of the member. -/
@[simp] theorem ConvergenceChart.restrict_chart (n : ℕ) :
    (K.restrict V T hT hTc hTo).chart n = K.chart n :=
  rfl

/-- The maps of a restricted atlas member are those of the member on `V`. -/
theorem ConvergenceChart.restrict_toCarrier (n : ℕ) (p : V) :
    (K.restrict V T hT hTc hTo).toCarrier n p = K.toCarrier n p.1 :=
  rfl

end RestrictData

/-- **Restriction of an atlas member to an open part of its image** (S-L9 probe l.235, with
`restrictS9` renamed `RegularChart.restrictOpen`): for an open `V` of the limit chart manifold
and a relatively open order-connected set of chart times `T`, there is an atlas member with limit
chart `RegularChart.restrictOpen K.lim V T` (`ConvergenceChart.restrict`; the stage charts are
those of `K`). Infrastructure for the atlas form of Theorem 9.21 (P). -/
theorem ConvergenceChart.exists_restrict (K : ConvergenceChart P C J)
    (V : TopologicalSpace.Opens K.lim.Carrier) (T : Set ℝ) (hT : T ⊆ K.lim.times)
    (hTc : T.OrdConnected) (hTo : ∀ t ∈ T, T ∈ 𝓝[K.lim.times] t) :
    ∃ K' : ConvergenceChart P C J,
      K'.lim = RegularChart.restrictOpen K.lim V T hT hTc hTo :=
  ⟨K.restrict V T hT hTc hTo, rfl⟩

end Bamler.MetricFlow.SmoothConvergence
