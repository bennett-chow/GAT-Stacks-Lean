/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingMass
import RicciFlow.Bamler.MetricFlow.ParabolicStage
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Geometry.Measure.ComapWithDensityLocal
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSetBounds
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-!
# The supremum clause of Theorem 9.24(b) at one stage

Lane B8 of Theorem 9.24 (Bamler, *Compactness theory of the space of super Ricci flows*,
`Thm_conv_parab_nbhd`, arXiv v2 `synthflow31-arxiv-2.tex`), pieces B8.M and B8.1, planned by
scout S-924B (§2, B8) and refined by S-924C (§2; probe l.326, l.402). The proof of part (b)
(TeX l.6275–6287) passes from vanishing mass of the flowed slices `B(x_∞, D')(t)` to vanishing
supremum of a density `ṽ` there, through the smooth extension of `ṽ` over a stage of Hamilton's
limit (Claim 9.24.1(c), TeX l.6249) and the identification of that stage with an open set of
`R^∞` (Claim 9.24.1 (a), (b), TeX l.6247–6248). V-9's corrections: `t* > t(x_∞) + T*`, the limit
`t ↗ t(x_∞) + T*`, and `μ̃_t(B(t)) = ∫_{B(t)} ṽ dg`.

## Main results

- `StageIdentification`: B8's hypothesis bundle at one stage (inputs from B4ab and B6). Label D.
- `measure_setOf_eq_lintegral_of_isChartDensityBefore` (B8.M): the slice-mass identity. Label P.
- `supTendstoZero_of_stage_extension` (B8.1): the supremum clause at one stage. Label P.

## Deviations from S-924C

- `StageIdentification` carries the lead's three changes: B4ab's chartwise isometry `isometry`
  replaces `measure_image` (whose content is now B8.M); `mem_smoothSet` is `R*` of the stage's
  own sequence; `continuousOn` and `time_eq` are dropped (unused, and implied by `isometry`).
- `isometry` adds `φ.dim = St.dim` to B4ab's frozen clause. Without it B8.M is false (an isometric
  immersion of a lower-dimensional stage has a null image). Neither B3's nor B4ab's statement
  exports it (their proofs obtain it and drop it); the SI bridge supplies it from Air's
  `ParabolicStage.dim_eq_of_pointConvergesWithin` (B6-1) with Claim 9.24.1(b), `R*` membership
  and a later time of `I^∞` (review R-B8P, F1). B4ab is unchanged.
- B8.1 drops the unused binders `hvt0 : 0 ≤ ṽ` and `hw0 : 0 ≤ w` (`#lint unusedArguments`).

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `eventually_volume_le_two_mul` from
`eventually_mul_riemannianVolumeMeasure_le_on_compact` in
`Analysis/Integration/Measure/Family/CompactSetBounds.lean`. Changes: the upper bound `2 · vol` in
place of the lower bound `a · vol`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Curvature (chartGramMatrix_joint_contMDiffOn)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

universe u v

attribute [local instance] borelOf

/-! ## Measure-theoretic and geometric helpers -/

/-- A measurable embedding of a measurable set `Y`, extended by the second summand off `Y`, is a
measurable embedding. Infrastructure for B8.M (P). -/
private theorem measurableEmbedding_dite {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {Y : Set Z} [DecidablePred (· ∈ Y)] (hY : MeasurableSet Y) {e : Y → X}
    (he : MeasurableEmbedding e) :
    MeasurableEmbedding fun z => if h : z ∈ Y then (Sum.inl (e ⟨z, h⟩) : X ⊕ Z) else Sum.inr z := by
  refine ⟨fun x y hxy => ?_, Measurable.dite (measurable_inl.comp he.measurable)
    (measurable_inr.comp measurable_subtype_coe) hY, fun s hs => ?_⟩
  · by_cases hx : x ∈ Y <;> by_cases hy : y ∈ Y <;>
      simp only [hx, hy, dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
    · exact congrArg Subtype.val (he.injective hxy)
    · exact hxy
  · have : (fun z => if h : z ∈ Y then (Sum.inl (e ⟨z, h⟩) : X ⊕ Z) else Sum.inr z) '' s =
        Sum.inl '' (e '' (Subtype.val ⁻¹' s)) ∪ Sum.inr '' (s \ Y) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases h : z ∈ Y
        · exact Or.inl ⟨e ⟨z, h⟩, ⟨⟨z, h⟩, hz, rfl⟩, by simp only [h, dite_true]⟩
        · exact Or.inr ⟨z, ⟨hz, h⟩, by simp only [h, dite_false]⟩
      · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨z, ⟨hz, h⟩, rfl⟩)
        · exact ⟨z, hz, by simp only [z.2, dite_true]⟩
        · exact ⟨z, hz, by simp only [h, dite_false]⟩
    rw [this]
    exact (he.measurableSet_image' (measurable_subtype_coe hs)).inl_image.union
      (measurableSet_inr_image.2 (hs.diff hY))

/-- An isometric `C^∞` map between manifolds of the same dimension is a local diffeomorphism
(DifferentialGeometry's inverse function theorem; the differential is injective by
positive-definiteness, hence invertible). Infrastructure for B8.M (P). -/
private theorem isLocalDiffeomorphOn_of_isometry {m n : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 m) M) (h : SmoothRiemannianMetric (𝓡 n) N) (hnm : n = m)
    {ι : M → N} {W : Set M} (hW : IsOpen W) (hι : ContMDiffOn (𝓡 m) (𝓡 n) ∞ ι W)
    (hmetric : ∀ y ∈ W, ∀ e₁ e₂ : TangentSpace (𝓡 m) y,
      h.inner (ι y) (mfderiv (𝓡 m) (𝓡 n) ι y e₁) (mfderiv (𝓡 m) (𝓡 n) ι y e₂) =
        g.inner y e₁ e₂) :
    IsLocalDiffeomorphOn (𝓡 m) (𝓡 n) ∞ ι W := by
  refine hι.isLocalDiffeomorphOn_of_isInvertible_mfderiv hW (by simp) fun y hy => ?_
  have hinj : Function.Injective (mfderiv (𝓡 m) (𝓡 n) ι y) :=
    (injective_iff_map_eq_zero _).2 fun e he => by
      by_contra hne
      have h0 := hmetric y hy e e
      rw [he, map_zero] at h0
      exact (g.pos y e hne).ne h0
  exact ⟨(LinearMap.linearEquivOfInjective (mfderiv (𝓡 m) (𝓡 n) ι y).toLinearMap hinj
    (by subst hnm; rfl)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩

/-- Volumes of a compact set stay at most twice their value near an interior time of a smooth
family of metrics. Infrastructure for B8.1 (P). -/
private theorem eventually_volume_le_two_mul {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N] [T2Space N]
    [SigmaCompactSpace N] {g : ℝ → SmoothRiemannianMetric (𝓡 m) N} {J : Set ℝ}
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J) {p : ℝ} (hp : J ∈ 𝓝 p)
    {K : Set N} (hK : IsCompact K) :
    ∀ᶠ q in 𝓝 p, riemannianVolumeMeasure (𝓡 m) N (g q) K ≤
      2 * riemannianVolumeMeasure (𝓡 m) N (g p) K := by
  have := borelSpace_borelOf N
  have hρ := riemannianVolumeDensity_family_continuousOn (g p) g fun α i j =>
    (chartGramMatrix_joint_contMDiffOn g J hg.contMDiffOn α i j).continuousOn
  have hev : ∀ᶠ q in 𝓝 p, ∀ z ∈ K, riemannianVolumeDensity (g p) (g q) z < 2 := by
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have hc : ContinuousAt (fun q : ℝ × N => riemannianVolumeDensity (g p) (g q.1) q.2) (p, z) :=
      hρ.continuousAt (prod_mem_nhds hp univ_mem)
    exact hc.eventually (Iio_mem_nhds (show riemannianVolumeDensity (g p) (g p) z < 2 by
      rw [riemannianVolumeDensity_self]; norm_num))
  filter_upwards [hev] with q hq
  rw [riemannianVolumeMeasure_eq_withDensity (g p) (g q),
    withDensity_apply _ hK.isClosed.measurableSet, ← setLIntegral_const]
  exact setLIntegral_mono' hK.isClosed.measurableSet fun z hz =>
    (ENNReal.ofReal_le_ofReal (hq z hz).le).trans_eq (ENNReal.ofReal_ofNat 2)

/-! ## The slice-mass identity (B8.M) -/

/-- **B8.M: the slice-mass identity** (Theorem 9.24(b), the identity `μ̃_t(B(t)) = ∫_{B(t)} ṽ dg`
of V-9's correction to TeX l.6283–6285; scout S-924C's B8.M; the content of the probe's field
`measure_image`). Let `c : N → X` be injective and regular on an open `Y` of a manifold `(N, g)`,
and near each point of `Y`, at the time `t`, of the form `c = φ_t ∘ ι` for a regular chart `φ` of
the same dimension and an isometric `C^∞` map `ι`. For a conjugate flow `μ` before `t* > t` with a
chart density `ṽ`, and measurable `E ⊆ Y`: `μ_t(c(E)) = ∫_E ṽ ∘ c dvol(g)`. Route: `ι` is a local
diffeomorphism (inverse function theorem); `c` is a measurable embedding of `Y` into `X_t`
(continuous, injective, `Y` σ-compact), extended by `N` off `Y`; the local identities
`RicciFlow.Geometry.Measure.exists_comap_restrict_eq_withDensity_of_isLocalDiffeomorphOn` at
relatively open chart times; countable gluing over `Y`. Label P. -/
theorem measure_setOf_eq_lintegral_of_isChartDensityBefore {I' : Set ℝ}
    {F : MetricFlow.{u} I'} {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 m) N) {tstar t : ℝ} (ht : t ∈ I')
    (htT : t < tstar) {μ : (F.restrict (inter_subset_left : I' ∩ Iio tstar ⊆ I')).ConjugateHeatFlow}
    {vt : F.SpaceTime → ℝ} (hvt : IsChartDensityBefore F tstar μ vt) {c : N → F.SpaceTime}
    {Y : Set N} (hY : IsOpen Y) (hinj : InjOn c Y) (hreg : ∀ y ∈ Y, c y ∈ F.regularPart)
    (hchart : ∀ y ∈ Y, ∃ φ : F.RegularChart, φ.dim = m ∧ ∃ W : Set N, IsOpen W ∧ y ∈ W ∧ W ⊆ Y ∧
      ∃ ι : N → φ.Carrier, ContMDiffOn (𝓡 m) (𝓡 φ.dim) ∞ ι W ∧ ∃ hφ : t ∈ φ.times,
        ∀ y' ∈ W, c y' = φ.toSpaceTime (ι y', ⟨t, hφ⟩) ∧ ∀ e₁ e₂ : TangentSpace (𝓡 m) y',
          (φ.metric t).inner (ι y') (mfderiv (𝓡 m) (𝓡 φ.dim) ι y' e₁)
            (mfderiv (𝓡 m) (𝓡 φ.dim) ι y' e₂) = g.inner y' e₁ e₂)
    {E : Set N} (hE : MeasurableSet E) (hEY : E ⊆ Y) :
    (μ.probability ⟨t, ht, htT⟩).toMeasure {p | ∃ y ∈ E, c y = ⟨⟨t, ht⟩, p⟩} =
      ∫⁻ y in E, ENNReal.ofReal (vt (c y)) ∂riemannianVolumeMeasure (𝓡 m) N g := by
  classical
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) N
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 m)
  have : LocallyCompactSpace Y := hY.locallyCompactSpace
  have := borelSpace_borelOf N
  have hinl : MeasurableEmbedding (Sum.inl : F.Slice ⟨t, ht⟩ → F.Slice ⟨t, ht⟩ ⊕ N) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩
  have hpe : ∀ {p q : F.Slice ⟨t, ht⟩}, (⟨⟨t, ht⟩, p⟩ : F.SpaceTime) = ⟨⟨t, ht⟩, q⟩ → p = q :=
    fun h => eq_of_heq (MetricFlow.SpaceTime.mk.inj h).2
  have hpt : ∀ y ∈ Y, ∃ p : F.Slice ⟨t, ht⟩, c y = ⟨⟨t, ht⟩, p⟩ := fun y hy => by
    obtain ⟨φ, -, W, -, hyW, -, ι, -, hφ, hW⟩ := hchart y hy
    exact ⟨φ.slice ⟨t, hφ⟩ (ι y), (hW y hyW).1⟩
  choose e he using hpt
  set e' : Y → F.Slice ⟨t, ht⟩ := fun y => e y.1 y.2
  have hcont : Continuous e' := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨φ, -, W, hW, hyW, -, ι, hι, hφ, hc⟩ := hchart y.1 y.2
    have hca : ContinuousAt (fun z : Y => φ.slice ⟨t, hφ⟩ (ι z.1)) y :=
      (φ.continuous_slice _).continuousAt.comp
        ((hι.continuousOn.continuousAt (hW.mem_nhds hyW)).comp continuous_subtype_val.continuousAt)
    refine hca.congr ?_
    filter_upwards [(hW.preimage continuous_subtype_val).mem_nhds hyW] with z hz
    exact (hpe ((he z.1 z.2).symm.trans (hc z.1 hz).1)).symm
  have hemb : MeasurableEmbedding e' :=
    measurableEmbedding_of_continuous_of_injective_of_sigmaCompact hcont fun y z hyz =>
      Subtype.ext (hinj y.2 z.2 ((he y.1 y.2).trans
        ((congrArg (fun p => (⟨⟨t, ht⟩, p⟩ : F.SpaceTime)) hyz).trans (he z.1 z.2).symm)))
  set ι₁ : N → F.Slice ⟨t, ht⟩ ⊕ N := fun y => if h : y ∈ Y then Sum.inl (e' ⟨y, h⟩) else
    Sum.inr y with hι₁
  have h₁ : MeasurableEmbedding ι₁ := measurableEmbedding_dite hY.measurableSet hemb
  set ν : Measure (F.Slice ⟨t, ht⟩) := (μ.probability ⟨t, ht, htT⟩).toMeasure
  set f : N → ℝ≥0∞ := fun y => ENNReal.ofReal (vt (c y))
  -- the local identities
  have hlocal : ∀ y : Y, ∃ S ⊆ Y, IsOpen S ∧ y.1 ∈ S ∧ (Measure.comap ι₁ (ν.map Sum.inl)).restrict
      S = ((riemannianVolumeMeasure (𝓡 m) N g).withDensity f).restrict S := fun y => by
    obtain ⟨φ, hdim, W, hW, hyW, hWY, ι, hι, hφ, hc⟩ := hchart y.1 y.2
    have := borelSpace_borelOf φ.Carrier
    have hop : t ∈ φ.openTimes :=
      φ.mem_openTimes_of_isRegularPoint (ι y.1, ⟨t, hφ⟩) ((hc y.1 hyW).1 ▸ hreg y.1 y.2)
    obtain ⟨hvc, hvm⟩ := hvt φ t hop htT
    have hsl := φ.measurableEmbedding_slice_of_sigmaCompact hop.1
    have h₂ : MeasurableEmbedding
        (Sum.inl ∘ φ.slice ⟨t, hop.1⟩ : φ.Carrier → F.Slice ⟨t, ht⟩ ⊕ N) := hinl.comp hsl
    have hν₂ : Measure.comap (Sum.inl ∘ φ.slice ⟨t, hop.1⟩ : φ.Carrier → F.Slice ⟨t, ht⟩ ⊕ N)
        (ν.map Sum.inl) = Measure.comap (φ.slice ⟨t, hop.1⟩) ν := by
      ext s hs
      rw [h₂.comap_apply, hsl.comap_apply, image_comp, hinl.map_apply,
        preimage_image_eq _ Sum.inl_injective]
    obtain ⟨S, hSW, hS, hyS, hSeq⟩ :=
      RicciFlow.Geometry.Measure.exists_comap_restrict_eq_withDensity_of_isLocalDiffeomorphOn g
        (φ.metric t) hW (isLocalDiffeomorphOn_of_isometry g (φ.metric t) hdim hW hι
          fun a ha => (hc a ha).2) (fun a ha => (hc a ha).2) (ν.map Sum.inl) h₁ h₂
        (fun x hx => by
          simp only [hι₁, Function.comp_apply, hWY hx, ↓reduceDIte, Sum.inl.injEq]
          exact hpe ((hc x hx).1.symm.trans (he x (hWY hx))))
        (ENNReal.measurable_ofReal.comp hvc.measurable) (hν₂.trans hvm) hyW
    refine ⟨S, hSW.trans hWY, hS, hyS, hSeq.trans ?_⟩
    rw [restrict_withDensity hS.measurableSet]
    refine withDensity_congr_ae ((ae_restrict_iff' hS.measurableSet).2
      (Eventually.of_forall fun x hx => ?_))
    simp only [Function.comp_apply, f, (hc x (hSW hx)).1]
  -- countable gluing over `Y`
  choose S hSY hSo hyS hSeq using hlocal
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable S hSo
  have hUY : ⋃ y, S y = Y :=
    Subset.antisymm (iUnion_subset hSY) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyS _⟩
  have hYeq : (Measure.comap ι₁ (ν.map Sum.inl)).restrict Y =
      ((riemannianVolumeMeasure (𝓡 m) N g).withDensity f).restrict Y := by
    rw [← hUY, ← hTU]
    exact (Measure.restrict_biUnion_congr hTc).2 fun y _ => hSeq y
  have hset : Sum.inl ⁻¹' (ι₁ '' E) = {p | ∃ y ∈ E, c y = ⟨⟨t, ht⟩, p⟩} := by
    ext p
    change (∃ y, y ∈ E ∧ ι₁ y = Sum.inl p) ↔ ∃ y, y ∈ E ∧ c y = ⟨⟨t, ht⟩, p⟩
    refine exists_congr fun y => and_congr_right fun hyE => ?_
    simp only [hι₁, hEY hyE, ↓reduceDIte, Sum.inl.injEq]
    exact ⟨fun h => (he y (hEY hyE)).trans
      (congrArg (fun q : F.Slice ⟨t, ht⟩ => (⟨⟨t, ht⟩, q⟩ : F.SpaceTime)) h),
      fun h => hpe ((he y (hEY hyE)).symm.trans h)⟩
  calc ν {p | ∃ y ∈ E, c y = ⟨⟨t, ht⟩, p⟩} = ν.map Sum.inl (ι₁ '' E) := by
        rw [hinl.map_apply, hset]
    _ = (Measure.comap ι₁ (ν.map Sum.inl)).restrict Y E := by
        rw [Measure.restrict_eq_self _ hEY, h₁.comap_apply]
    _ = ∫⁻ y in E, f y ∂riemannianVolumeMeasure (𝓡 m) N g := by
        rw [hYeq, Measure.restrict_eq_self _ hEY, withDensity_apply _ hE]

/-! ## The hypothesis bundle and the supremum clause (B8.1) -/

section Stage

/- Riemannian volumes on the stage domain carry `borelOf`; the subspace structure of an open
subtype would be found first, so it is erased here (as in `LocalFlowLimitDensityIdentitySlice`). -/
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

variable (C J) in
/-- **B8's hypothesis bundle at one stage** (Theorem 9.24(b), proof TeX l.6275–6287, consuming
Claim 9.24.1 (a), (b), TeX l.6247–6248, and B6; scout S-924B §2, B8; S-924C's probe l.326 with
the lead's three changes). On `(a', T*) × Y`, `Y` open with compact closure in the stage domain:
`χ` lands in `R^∞` and in `R*` of the stage's sequence, is injective on time slices and chartwise
a time-preserving isometric parametrization into `X^∞` (B4ab's clause with `φ.dim = St.dim`
added), Claim 9.24.1(b) holds along `St.sub`, and the flowed ball `B(x_∞, D')(t(x_∞) + σ)`,
`0 < σ < T*`, is `χ_σ(Y₀)` for a fixed open `Y₀ ⊆ Y`. Label D: hypotheses given to B8.1 and
the assembly `b8_core`, supplied by B4ab and B6; not a packaged conclusion. -/
structure StageIdentification (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    (xInf : (P none).flow.SpaceTime) (h : xInf ∈ (P none).flow.regularPart) (D' a' Tstar : ℝ) where
  /-- The stage region (B4ab's ball `B_{g′_{σ₀}}(y₀, ρ)`). -/
  Y : Set St.domain
  /-- The stage region is open (used by B8.M). -/
  isOpen_Y : IsOpen Y
  /-- The stage region is relatively compact (volume bounds in B8.1). -/
  isCompact_closure_Y : IsCompact (closure Y)
  /-- The identification `X` of Claim 9.24.1, space-time valued on the stage. -/
  χ : ℝ × St.domain → (P none).flow.SpaceTime
  /-- `χ` lands in `R^∞` (B8.M; the flowed slices in B8.1). -/
  mem_regularPart : ∀ σ ∈ Ioo a' Tstar, ∀ y ∈ Y, χ (σ, y) ∈ (P none).flow.regularPart
  /-- `χ` lands in `R*` of the stage's own sequence (lead's change 2; `b8_core`). -/
  mem_smoothSet : ∀ σ ∈ Ioo a' Tstar, ∀ y ∈ Y,
    χ (σ, y) ∈ smoothSet (P := fun o => P (o.map St.sub)) (C.reindex (Option.map St.sub)) J
      (fun o => hI (o.map St.sub)) (fun o => hIn (o.map St.sub)) (fun o => hcompat (o.map St.sub))
  /-- The time slices of `χ` are injective on `Y` (B8.M). -/
  injOn : ∀ σ ∈ Ioo a' Tstar, InjOn (fun y => χ (σ, y)) Y
  /-- The stage set of the flowed ball. -/
  Y₀ : Set St.domain
  /-- The stage set of the flowed ball is open (B8.1, steps 2 and 4). -/
  isOpen_Y₀ : IsOpen Y₀
  /-- The stage set of the flowed ball lies in the stage region. -/
  Y₀_subset : Y₀ ⊆ Y
  /-- `B(x_∞, D')(t(x_∞) + σ) = χ_σ(Y₀)` for `0 < σ < T*` (B4ab's slice-wise image with B6's
  unscathedness; B8.1, steps 2 and 4 and the final step). -/
  slice_eq : ∀ σ ∈ Ioo 0 Tstar, ∀ z : (P none).flow.regularPart,
    (∃ y₀ ∈ (regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D',
      (regularSpacetime hI hIn hcompat none).SurvivesTo y₀ ((xInf.time : ℝ) + σ) z) ↔
    ∃ y ∈ Y₀, χ (σ, y) = z.1
  /-- Claim 9.24.1(b) along `St.sub` (`b8_core`). -/
  tendsto_within : ∀ σ ∈ Ioo a' Tstar, ∀ y ∈ Y,
    ∀ ys : ∀ k, (P (some (St.sub k))).flow.SpaceTime,
    (∀ k (h : ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).times),
      ys k = (St.chart k).toSpaceTime (St.toCarrier k y, ⟨_, h⟩)) →
    (C.reindex (Option.map St.sub)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map St.sub)) (χ (σ, y)) ys o).time)
      (fun o => (extend (P := fun o => P (o.map St.sub)) (χ (σ, y)) ys o).point) J
  /-- B4ab's chartwise isometry with equal dimensions (lead's change 1; B8.M): near each point of
  `(a', T*) × Y`, `χ(σ, y) = φ(ι y, t(x_∞) + σ)` for a regular chart `φ` of `X^∞` with
  `dim φ = dim St` and a `C^∞` map `ι` with `ι^* g^∞_{t(x_∞)+σ} = g′_σ`. -/
  isometry : ∀ p ∈ Ioo a' Tstar ×ˢ Y, ∃ φ : (P none).flow.RegularChart, φ.dim = St.dim ∧
    ∃ W : Set St.domain, IsOpen W ∧ p.2 ∈ W ∧ W ⊆ Y ∧ ∃ δ : ℝ, 0 < δ ∧
    Ioo (p.1 - δ) (p.1 + δ) ⊆ Ioo a' Tstar ∧
    ∃ ι : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ ι W ∧
      ∀ σ ∈ Ioo (p.1 - δ) (p.1 + δ), ∃ hσ : (xInf.time : ℝ) + σ ∈ φ.times, ∀ y ∈ W,
        χ (σ, y) = φ.toSpaceTime (ι y, ⟨_, hσ⟩) ∧
        ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y,
          (φ.metric ((xInf.time : ℝ) + σ)).inner (ι y) (mfderiv (𝓡 St.dim) (𝓡 φ.dim) ι y e₁)
            (mfderiv (𝓡 St.dim) (𝓡 φ.dim) ι y e₂) = (St.limit σ).inner y e₁ e₂

/-- **B8.1: the supremum clause at one stage** (Theorem 9.24(b), V-9's steps 1–4 of the proof,
TeX l.6275–6287, with V-9's corrections `t* > t(x_∞) + T*`, `t ↗ t(x_∞) + T*` and
`μ̃_t(B(t)) = ∫_{B(t)} ṽ dg`; scout S-924B §2, B8; S-924C's statement, probe l.402, without
`hvt0`, `hw0`). Given B8's bundle on `(a', T*) × Y`, B6's output for the canonical density, and a
conjugate flow `μ̃` before `t* > t(x_∞) + T*` with a chart density `ṽ` that agrees on
`(a', T*) × Y` with a continuous `w` on `(a, b') × domain`, `b' > T*`:
`sup_{B(x_∞, D')(t)} ṽ → 0` as `t ↗ t(x_∞) + T*`. Route: along `σ_i ↗ T*`, the `μ^∞`-mass of
the flowed slices is `∫_{Y₀} v^∞ ∘ χ dvol(g′_{σ_i}) → 0` (B8.M, B6, bounded volumes); hence the
`μ̃`-mass `∫_{Y₀} w(σ_i, ·) dvol(g′_{σ_i}) → 0` (B8.mass, B8.M); so `w(T*, ·) ≤ 0` on `Y₀`
(positive volume of compact neighbourhoods), hence on its compact closure, and `w < ε` near
`{T*} × closure Y₀` (tube lemma). Label P (the bundle's fields are hypotheses). -/
theorem supTendstoZero_of_stage_extension {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    (xInf : (P none).flow.SpaceTime) (h : xInf ∈ (P none).flow.regularPart)
    {D' a' Tstar b' : ℝ} (ha' : a ≤ a') (ha'0 : a' < 0) (hT0 : 0 < Tstar) (hTb' : Tstar < b')
    (hb' : b' ≤ b) (X : StageIdentification C J St xInf h D' a' Tstar)
    (hB6 : (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D') ((xInf.time : ℝ) + Tstar)
      (fun z => nonterminalDensity (hI none) (P none).conjugate z.1))
    (tstar : ℝ) (htstar : (xInf.time : ℝ) + Tstar < tstar)
    (ht₁ : ∃ t₁ ∈ (P none).times, (xInf.time : ℝ) + Tstar < t₁ ∧ t₁ < tstar)
    (μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio tstar ⊆ (P none).times)).ConjugateHeatFlow)
    (vt : (P none).flow.SpaceTime → ℝ)
    (hvt : IsChartDensityBefore (P none).flow tstar μ vt)
    (w : ℝ × St.domain → ℝ) (hw : ContinuousOn w (Ioo a b' ×ˢ univ))
    (hwχ : ∀ σ ∈ Ioo a' Tstar, ∀ y ∈ X.Y, w (σ, y) = vt (X.χ (σ, y))) :
    (regularSpacetime hI hIn hcompat none).SupTendstoZero
      ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D') ((xInf.time : ℝ) + Tstar)
      (fun z => vt z.1) := by
  have : SigmaCompactSpace St.domain := by
    have : SecondCountableTopology St.Q :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin St.dim)) St.Q
    have : LocallyCompactSpace St.domain := Manifold.locallyCompact_of_finiteDimensional (𝓡 St.dim)
    infer_instance
  have : LocallyCompactSpace St.domain := Manifold.locallyCompact_of_finiteDimensional (𝓡 St.dim)
  have := borelSpace_borelOf St.domain
  obtain ⟨t₁, ht₁m, hTt₁, ht₁t⟩ := ht₁
  have haT : a < Tstar := by linarith
  have hTb : Tstar < b := by linarith
  have hls : RicciFlow.Geometry.Metric.Family.LocallySmoothOn St.limit (Icc a b) :=
    St.isRicciFlowOn_limit.locallySmooth a (left_mem_Icc.2 (by linarith)) b
      (right_mem_Icc.2 (by linarith)) (by linarith)
  have hJ : Icc a b ∈ 𝓝 Tstar := Icc_mem_nhds haT hTb
  have hwc : ∀ y, ContinuousAt w (Tstar, y) := fun y =>
    hw.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨haT, hTb'⟩, mem_univ _⟩)
  obtain ⟨σ, -, hσ, hσlim⟩ := exists_seq_strictMono_tendsto' hT0
  have hsm : ∀ i, (xInf.time : ℝ) + σ i ∈ (P none).times := fun i =>
    (hI none).out xInf.time.2 ht₁m ⟨by linarith [(hσ i).1], by linarith [(hσ i).2]⟩
  set s : ℕ → (P none).times := fun i => ⟨_, hsm i⟩ with hs_def
  have hσa : ∀ i, σ i ∈ Ioo a' Tstar := fun i => ⟨ha'0.trans (hσ i).1, (hσ i).2⟩
  -- the flowed slices are `χ_{σ_i}(Y₀)`, and their masses are integrals over `Y₀` (B8.M)
  have hmass : ∀ {t' : ℝ} {μ' : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio t' ⊆ (P none).times)).ConjugateHeatFlow}
      {v' : (P none).flow.SpaceTime → ℝ}, IsChartDensityBefore (P none).flow t' μ' v' →
      ∀ i (hi : (xInf.time : ℝ) + σ i < t'), (μ'.probability ⟨_, hsm i, hi⟩).toMeasure
        (survivalSliceSet hI hIn hcompat ⟨xInf, h⟩ D' (s i)) = ∫⁻ y in X.Y₀,
          ENNReal.ofReal (v' (X.χ (σ i, y))) ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain
            (St.limit (σ i)) := by
    intro t' μ' v' hv' i hi
    have hset : survivalSliceSet hI hIn hcompat ⟨xInf, h⟩ D' (s i) =
        {p | ∃ y ∈ X.Y₀, X.χ (σ i, y) = ⟨⟨_, hsm i⟩, p⟩} := by
      ext p
      constructor
      · rintro ⟨hz, y₀, hy₀, hsv⟩
        exact (X.slice_eq (σ i) (hσ i) ⟨_, hz⟩).1 ⟨y₀, hy₀, hsv⟩
      · rintro ⟨y, hy, hyp⟩
        have hz : (⟨s i, p⟩ : (P none).flow.SpaceTime) ∈ (P none).flow.regularPart :=
          hyp ▸ X.mem_regularPart _ (hσa i) y (X.Y₀_subset hy)
        exact ⟨hz, (X.slice_eq (σ i) (hσ i) ⟨_, hz⟩).2 ⟨y, hy, hyp⟩⟩
    rw [hset]
    refine measure_setOf_eq_lintegral_of_isChartDensityBefore (St.limit (σ i)) (hsm i) hi hv'
      X.isOpen_Y (X.injOn _ (hσa i)) (fun y hy => X.mem_regularPart _ (hσa i) y hy)
      (fun y hy => ?_) X.isOpen_Y₀.measurableSet X.Y₀_subset
    obtain ⟨φ, hdim, W, hW, hyW, hWY, δ, hδ, -, ι, hι, hiso⟩ := X.isometry (σ i, y) ⟨hσa i, hy⟩
    obtain ⟨hφ, hW'⟩ := hiso (σ i) ⟨by linarith, by linarith⟩
    exact ⟨φ, hdim, W, hW, hyW, hWY, ι, hι, hφ, hW'⟩
  -- step 2: the distinguished flow gives the flowed slices vanishing mass
  have hlt₁ : ∀ i, (xInf.time : ℝ) + σ i < t₁ := fun i => by linarith [(hσ i).2]
  have hdist : Tendsto (fun i => ((P none).conjugate.probability (s i)).toMeasure
      (survivalSliceSet hI hIn hcompat ⟨xInf, h⟩ D' (s i))) atTop (𝓝 0) := by
    have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (St.limit Tstar)
    have hV : 2 * riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit Tstar)
        (closure X.Y) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      X.isCompact_closure_Y.measure_lt_top.ne
    refine ENNReal.tendsto_nhds_zero.2 fun ε' hε' => ?_
    obtain ⟨n, hn, hnε⟩ := ENNReal.exists_nnreal_pos_mul_lt hV hε'.ne'
    obtain ⟨δ, hδ, hB⟩ := hB6 n (by exact_mod_cast hn)
    filter_upwards [hσlim.eventually (Ioi_mem_nhds (by linarith : Tstar - δ < Tstar)),
      hσlim.eventually (eventually_volume_le_two_mul hls hJ X.isCompact_closure_Y)] with i hi hvi
    refine (hmass (isChartDensityBefore_nonterminalDensity (hI none) (P none).conjugate
      fun tm htm => htm.2 ht₁m) i (hlt₁ i)).trans_le (le_trans ?_ hnε.le)
    calc _ ≤ ∫⁻ _ in X.Y₀, (n : ℝ≥0∞) ∂riemannianVolumeMeasure (𝓡 St.dim) St.domain
          (St.limit (σ i)) := setLIntegral_mono' X.isOpen_Y₀.measurableSet fun y hy => by
          have hz := X.mem_regularPart _ (hσa i) y (X.Y₀_subset hy)
          obtain ⟨y₀, hy₀, hsv⟩ := (X.slice_eq (σ i) (hσ i) ⟨_, hz⟩).2 ⟨y, hy, rfl⟩
          exact (ENNReal.ofReal_le_ofReal (hB _ ⟨by linarith, by
            linarith [(hσ i).2]⟩ y₀ hy₀ _ hsv).le).trans_eq ENNReal.ofReal_coe_nnreal
      _ ≤ _ := by
          rw [setLIntegral_const]
          exact mul_le_mul_right ((measure_mono (X.Y₀_subset.trans subset_closure)).trans hvi) _
  -- step 3: hence so does `μ̃` (B8.mass)
  have hmu := tendsto_survivalSliceSet_zero_of_distinguished hS ⟨xInf, h⟩ D'
    ((xInf.time : ℝ) + Tstar) tstar htstar ⟨t₁, ht₁m, hTt₁, ht₁t⟩ μ s
    (fun i => by linarith [(hσ i).2]) (tendsto_const_nhds.add hσlim) hdist
  -- step 4: `w(T*, ·) ≤ 0` on `Y₀`, hence on its closure
  have hwY₀ : ∀ y ∈ X.Y₀, w (Tstar, y) ≤ 0 := by
    intro y₁ hy₁
    refine not_lt.1 fun hpos => ?_
    have hev : ∀ᶠ q in 𝓝 Tstar ×ˢ 𝓝 y₁, w (Tstar, y₁) / 2 < w q := by
      rw [← nhds_prod_eq]
      exact (hwc y₁).eventually (lt_mem_nhds (half_lt_self hpos))
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
    obtain ⟨K₀, hK₀n, hK₀s, hK₀c⟩ := local_compact_nhds (inter_mem hpb (X.isOpen_Y₀.mem_nhds hy₁))
    have := riemannianVolumeMeasure_isOpenPosMeasure (St.limit Tstar)
    have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (St.limit Tstar)
    set V := riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit Tstar) K₀
    have hV0 : V ≠ 0 := (Measure.measure_pos_of_mem_nhds _ hK₀n).ne'
    have hpos' : 0 < ENNReal.ofReal (w (Tstar, y₁) / 2) * (V / 2) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.2 (half_pos hpos)).ne'
        (ENNReal.half_pos hV0).ne'
    obtain ⟨i, ⟨hi₁, hi₂⟩, hi₃⟩ := (((hσlim.eventually hpa).and (hσlim.eventually
      (eventually_lt_riemannianVolumeMeasure_on_compact St.limit (fun α k l =>
        (chartGramMatrix_joint_contMDiffOn St.limit (Icc a b) hls.contMDiffOn α k l).continuousOn)
        hJ hK₀c (ENNReal.half_lt_self hV0 hK₀c.measure_lt_top.ne)))).and
      (hmu.eventually (gt_mem_nhds hpos'))).exists
    refine absurd hi₃ (not_lt.2 ?_)
    calc ENNReal.ofReal (w (Tstar, y₁) / 2) * (V / 2)
        ≤ ENNReal.ofReal (w (Tstar, y₁) / 2) * riemannianVolumeMeasure (𝓡 St.dim) St.domain
          (St.limit (σ i)) K₀ := mul_le_mul_right hi₂.le _
      _ = ∫⁻ _ in K₀, ENNReal.ofReal (w (Tstar, y₁) / 2) ∂riemannianVolumeMeasure (𝓡 St.dim)
          St.domain (St.limit (σ i)) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in K₀, ENNReal.ofReal (w (σ i, y)) ∂riemannianVolumeMeasure (𝓡 St.dim)
          St.domain (St.limit (σ i)) := setLIntegral_mono' hK₀c.isClosed.measurableSet
          fun y hy => ENNReal.ofReal_le_ofReal (hab hi₁ (hK₀s hy).1).le
      _ ≤ ∫⁻ y in X.Y₀, ENNReal.ofReal (w (σ i, y)) ∂riemannianVolumeMeasure (𝓡 St.dim)
          St.domain (St.limit (σ i)) := lintegral_mono_set fun y hy => (hK₀s hy).2
      _ = ∫⁻ y in X.Y₀, ENNReal.ofReal (vt (X.χ (σ i, y))) ∂riemannianVolumeMeasure (𝓡 St.dim)
          St.domain (St.limit (σ i)) := setLIntegral_congr_fun X.isOpen_Y₀.measurableSet
          fun y hy => by rw [hwχ _ (hσa i) y (X.Y₀_subset hy)]
      _ = _ := (hmass hvt i (by linarith [(hσ i).2])).symm
  have hK : IsCompact (closure X.Y₀) :=
    X.isCompact_closure_Y.of_isClosed_subset isClosed_closure (closure_mono X.Y₀_subset)
  have hwK : closure X.Y₀ ⊆ {y | w (Tstar, y) ≤ 0} := closure_minimal hwY₀ (isClosed_le
    (hw.comp_continuous (continuous_const.prodMk continuous_id) fun y =>
      ⟨⟨haT, hTb'⟩, mem_univ y⟩) continuous_const)
  -- the tube lemma and the final step
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (P := fun σ' y => w (σ', y) < ε) fun y hy =>
      (hwc y).eventually (Iio_mem_nhds ((hwK hy).trans_lt hε)))
  refine ⟨min δ₀ Tstar, lt_min hδ₀ hT0, fun t ht y hy z hz => ?_⟩
  have hσ' : t - xInf.time ∈ Ioo 0 Tstar :=
    ⟨by linarith [ht.1, min_le_right δ₀ Tstar], by linarith [ht.2]⟩
  obtain ⟨y', hy', hχ⟩ := (X.slice_eq _ hσ' z).1
    ⟨y, hy, by rw [show (xInf.time : ℝ) + (t - xInf.time) = t by ring]; exact hz⟩
  change vt z.1 < ε
  rw [← hχ, ← hwχ _ ⟨ha'0.trans hσ'.1, hσ'.2⟩ y' (X.Y₀_subset hy')]
  refine hball ?_ y' (subset_closure hy')
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2, min_le_left δ₀ Tstar]

end Stage

end Bamler.MetricFlow.SmoothConvergence

end
