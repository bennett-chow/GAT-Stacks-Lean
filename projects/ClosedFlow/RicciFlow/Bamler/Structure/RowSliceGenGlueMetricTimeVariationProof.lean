/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricChartTimeVariation
import RicciFlow.Analysis.Calculus.SliceTimeVariation

/-! # The time-variation child over the Ricci decay of the rows along the glued slice

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 (the rows are almost static),
with Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

`rowSliceGlueMetricTimeVariationGen_of_ricciDecay` proves the child
`RowSliceGlueMetricTimeVariationStatementGen E n k Δ`
(`RowSliceGenGlueMetricChartTimeVariation.lean`) over one new child,
`RowSliceGlueRicciDecayStatementGen E n k Δ`: in the same situation, the coordinate expression
`R_i(σ, z, v, w) = Ric_{g_i(-a + σ)}(dF_i v, dF_i w)(F_i z)` of the row Ricci tensors along the
slice `F_i = ψ_i(φ(c'⁻¹ ·, -a))` tends to `0` in every `C^p` on `[-η, η] × K × B × B`.

*Proved here.*

* `rowRicciCoord`: the coordinate expression `R_i`.
* `ClosedUnitRicciSource.hasDerivAt_rowMetricCoord`: at regular times the Ricci flow equation
  gives `∂_σ H_i = -2 R_i` for `H_i = rowMetricCoord`, at every `(z, v, w)` (the base point
  and the vectors do not depend on `σ`).
* `LimitRowSpacetimeMapsAlong'.contDiffAt_rowMetricCoord_of_mem`: `H_i` is smooth at every
  point of the open set where the slice point lies in the domain `U_i` of `ψ_i` and the time
  lies in the regular slab (the pointwise form of `eventually_contDiffAt_rowMetricCoord`).
* The parent, by the calculus lemma `MapCPConvergenceOn.sub_slice_of_hasDerivAt`
  (`RicciFlow/Analysis/Calculus/SliceTimeVariation.lean`): `C^p` decay of `∂_σ H_i` on
  `[-η, η] × S` gives `C^p` decay of `H_i(σ, ·) - H_i(0, ·)`.

## The child

`RowSliceGlueRicciDecayStatementGen` has exactly the binders of the parent; only the
conclusion changes (Ricci tensor of the rows instead of the metric variation). Paper proof
(Bamler III l.4552–4561 with Bamler II §9): the rows are almost static at scale one, so
`∫_{-δ_i⁻¹}^{-δ_i} ∫ |Ric|² dν dt ≤ δ_i → 0`, and `[-a - η, -a + η] ⊆ [-δ_i⁻¹, -δ_i]`. On
`F_i(K)` at the times `-a + σ` the conjugate kernel has a floor on a fixed neighbourhood
(`density_lower` on a compact neighbourhood of `φ(c'⁻¹ K, -a)` in `ℛ*`, whose `ψ_i`-image has
`g_i`-volume bounded below by `slice_metric` and `injOn`), and `|∇^m Rm|` is bounded near
them (`radius_lower`, two-sided, and Shi's estimates for `η` below the squared radius). Hence
`|Ric| → 0` uniformly there, and by interpolation `|∇^l Ric|, |∂_t^j ∇^l Ric| → 0`. Since
`F_i^* g_i(-a)` converges in `C^∞` (`slice_metric`) and `F_i^* g_i(-a + σ)` differs from it
by `∫ -2 F_i^* Ric`, the coordinate `C^p` norms of `F_i^* Ric_{g_i(-a+σ)}` tend to `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The Ricci coordinate expression and the Ricci flow equation -/

/-- The coordinate expression of the Ricci tensor of a source at time `t + σ`, pulled back
by `φ` and read through a chart `c`: `(σ, z, v, w) ↦ Ric_{g(t+σ)}(dφ v, dφ w)(φ z)`. -/
def rowRicciCoord {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] (X : ClosedUnitRicciSource.{u} E) (t : ℝ)
    (φ : N → X.data.M) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) :
    ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) → ℝ :=
  fun q => ricciTensor (X.data.S.base.metric (t + q.1)) (φ (c.symm q.2.1))
    (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) q.2.1 q.2.2.1)
    (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) q.2.1 q.2.2.2)

/-- The Ricci flow equation of a source at a regular time, as a two-sided derivative. -/
theorem ClosedUnitRicciSource.hasDerivAt_inner_ricci (X : ClosedUnitRicciSource.{u} E)
    {s : ℝ} (hs : s ∈ X.domain.regular) (x : X.data.M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    HasDerivAt (fun σ => (X.data.S.base.metric σ).inner x v w)
      (-2 * ricciTensor (X.data.S.base.metric s) x v w) s := by
  have h := X.data.isSolution.equation ⟨s, hs⟩ x v w
  have h' := h.hasDerivAt (X.domain.regular_mem_nhds hs)
  have e : ricciTensor (X.data.S.base.metric s) x v w =
      RicciAtFamily.toTensorField X.data.S.ricciAt s x v w :=
    (metricRicciAt_apply_eq_ricciTensor _ x v w).symm
  rw [e]
  exact h'

/-- **`∂_σ H = -2 R`.** At a regular time `t + σ`, the `σ`-derivative of the pulled back
metric coordinates is `-2` times the pulled back Ricci coordinates, at every `(z, v, w)`. -/
theorem ClosedUnitRicciSource.hasDerivAt_rowMetricCoord {m : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    (X : ClosedUnitRicciSource.{u} E) (t : ℝ) (φ : N → X.data.M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m)))
    (q : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
    (hq : t + q.1 ∈ X.domain.regular) :
    HasDerivAt (fun s => rowMetricCoord X.data.S.base.metric t φ c (s, q.2))
      ((-2 : ℝ) • rowRicciCoord X t φ c q) q.1 := by
  have h := X.hasDerivAt_inner_ricci hq (φ (c.symm q.2.1))
    (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) q.2.1 q.2.2.1)
    (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) q.2.1 q.2.2.2)
  have hl : HasDerivAt (fun s : ℝ => t + s) 1 q.1 := (hasDerivAt_id q.1).const_add t
  refine (h.comp q.1 hl).congr_deriv ?_
  simp only [rowRicciCoord, smul_eq_mul, mul_one]

/-! ## Smoothness of the metric coordinates on an open set -/

section Smooth

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {b : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M b o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M b o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M b)} {κ : ℕ → ℕ}

/-- **Pointwise smoothness of the coordinate expressions.** If the slice point of `z` lies in
the domain `U_i` of `ψ_i` and the time `s + σ` lies in the regular slab of the row, then
`H_i = rowMetricCoord` is smooth at `(σ, z, v, w)`. -/
theorem LimitRowSpacetimeMapsAlong'.contDiffAt_rowMetricCoord_of_mem
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M b hI hIn hcompat κ) (φc : R.flow.RegularChart)
    {s : ℝ} (hs : s ∈ φc.times) {c' : OpenPartialHomeomorph φc.Carrier
      (EuclideanSpace ℝ (Fin φc.dim))} (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim))
      φc.Carrier) (i : ℕ)
    {q : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim)} (hq2 : q.2.1 ∈ c'.target)
    (hdom : φc.toSpaceTime (c'.symm q.2.1, ⟨s, hs⟩) ∈ D.domain i)
    (htime : s + q.1 ∈
      Ioo (splittingStart (Z (φ (κ i))).T (Z (φ (κ i))).tolerance 1) (Z (φ (κ i))).T) :
    ContDiffAt ℝ ∞ (rowMetricCoord (Z (φ (κ i))).S.base.metric s
        (fun y => D.map i (φc.toSpaceTime (y, ⟨s, hs⟩))) c') q := by
  have hcont : Continuous fun y : φc.Carrier => φc.toSpaceTime (y, ⟨s, hs⟩) :=
    φc.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set Fi : φc.Carrier → (Z (φ (κ i))).M := fun y => D.map i (φc.toSpaceTime (y, ⟨s, hs⟩))
  have hO : IsOpen {y : φc.Carrier | φc.toSpaceTime (y, ⟨s, hs⟩) ∈ D.domain i} :=
    (D.domain_open i).preimage hcont
  have hcz : c'.symm q.2.1 ∈ {y : φc.Carrier | φc.toSpaceTime (y, ⟨s, hs⟩) ∈ D.domain i} :=
    hdom
  have hFat : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞ Fi (c'.symm q.2.1) :=
    (D.slice_smooth φc i s hs).contMDiffAt (hO.mem_nhds hcz)
  have hsymm : ContMDiffAt (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm q.2.1 :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
      (c'.open_target.mem_nhds hq2)
  have hcomp : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞ (Fi ∘ c'.symm) q.2.1 := hFat.comp _ hsymm
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim))
      (𝓡 φc.dim) ∞ Prod.snd ((q.1, q.2.1) : ℝ × EuclideanSpace ℝ (Fin φc.dim)) :=
    contDiff_snd.contMDiff.contMDiffAt
  have hF := hcomp.comp ((q.1, q.2.1) : ℝ × EuclideanSpace ℝ (Fin φc.dim)) hsnd
  have hB := contDiffAt_pullbackMetricCoefficients_partial
    (Z (φ (κ i))).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ (κ i))).regularSlab s hF htime
  have hcomp2 := ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    ).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  refine hcomp2.congr_of_eventuallyEq ?_
  filter_upwards [] with x
  simp only [rowMetricCoord, Function.comp_apply,
    DifferentialGeometry.Geometry.pullbackMetricCoefficients_apply]
  rfl

end Smooth

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The Ricci decay child -/

variable (E) in
/-- **Child (Ricci decay of the rows along the glued slice).** In the situation of
`RowSliceGlueMetricTimeVariationStatementGen` (same binders), the coordinate expression
`R_i(σ, z, v, w) = Ric_{g_i(-a + σ)}(dF_i v, dF_i w)(F_i z)` of the row Ricci tensors along
the slice `F_i = ψ_i(φ(·, -a))` of the glued maps tends to `0` in every `C^p` on
`[-η, η] × K × B × B`, for some `η > 0`.

Why it is true: see the module docstring (almost staticity at scale one, the kernel floor
`density_lower`, the two-sided curvature radius floor `radius_lower` with Shi's estimates,
interpolation, and the `C^∞` convergence `slice_metric` of `F_i^* g_i(-a)`). -/
def RowSliceGlueRicciDecayStatementGen (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  ∀ htime : (∀ i, (X i).time = 0),
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 →
  ∀ (b : ℝ) (M : ℕ), b < -a → (∀ j, (hrows.limitRow (φ (j + M))).shiftStart < b) →
    Setting (limitRowWindow hrows.limitRow φ R M b)
      (limitRowWindowCorrespondence hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow hrows.limitRow φ R M b)),
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ D : LimitRowSpacetimeMapsAlong' hrows.limitRow φ R (hrows.pkbCorrespondence htime C)
    M b hI hIn hcompat κ,
  (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceInclusionGen R.flow (-a) n z ∈
    limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn hcompat) →
  ∀ (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes), φc.dim = n →
  ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier,
    ∀ K ⊆ c'.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowRicciCoord (X (φ (κ i))) (-a)
          (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c')
        (fun _ => 0)

/-! ## The parent -/

/-- **The time-variation child over the Ricci decay child.** -/
theorem rowSliceGlueMetricTimeVariationGen_of_ricciDecay {n k Δ : ℕ}
    (h : RowSliceGlueRicciDecayStatementGen.{u} E n k Δ) :
    RowSliceGlueMetricTimeVariationStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv a
    ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨η, hη, hdec⟩ := h hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
    hCc hCs hconv a ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  set η' := min η (1 / 2) with hη'
  have hη'pos : 0 < η' := lt_min hη (by norm_num)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'1 : η' ≤ 1 / 2 := min_le_right _ _
  refine ⟨η', hη'pos, fun p => ?_⟩
  set S : Set (EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
    EuclideanSpace ℝ (Fin φc.dim)) :=
    K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) with hSdef
  have hsub : Icc (-η') η' ×ˢ S ⊆ Icc (-η) η ×ˢ S :=
    prod_mono (Icc_subset_Icc (neg_le_neg hη'η) hη'η) subset_rfl
  have hR' := (hdec p).mono_set hsub
  -- the slice points of `K` eventually lie in the domains of the glued maps
  have hcont : Continuous fun y : φc.Carrier => φc.toSpaceTime (y, ⟨-a, ht.1⟩) :=
    φc.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set Kst := (fun z => φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩)) '' K
  have hKst' : IsCompact Kst :=
    hK.image_of_continuousOn (hcont.comp_continuousOn (c'.continuousOn_symm.mono hKc))
  have hdom := D.exhausts Kst hKst' (by
    rintro _ ⟨z, _, rfl⟩
    exact hmem (φc.toSliceManifold ht hn (c'.symm z)))
  refine MapCPConvergenceOn.sub_slice_of_hasDerivAt
    (H := fun i => rowMetricCoord (X (φ (κ i))).data.S.base.metric (-a)
      (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c')
    (R := fun i => rowRicciCoord (X (φ (κ i))) (-a)
      (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c')
    (c := -2) (by norm_num) ?_ hR'
  filter_upwards [hdom] with i hi
  set O : Set φc.Carrier := {y | φc.toSpaceTime (y, ⟨-a, ht.1⟩) ∈ D.domain i} with hOdef
  have hO : IsOpen O := (D.domain_open i).preimage hcont
  have hVo : IsOpen (c'.target ∩ c'.symm ⁻¹' O) :=
    c'.continuousOn_symm.isOpen_inter_preimage c'.open_target hO
  set U : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim)) :=
    (Prod.fst ⁻¹' Ioo (a - 4) a) ∩
      ((fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
        EuclideanSpace ℝ (Fin φc.dim) => q.2.1) ⁻¹' (c'.target ∩ c'.symm ⁻¹' O)) with hUdef
  have hUo : IsOpen U :=
    (isOpen_Ioo.preimage continuous_fst).inter (hVo.preimage (continuous_fst.comp continuous_snd))
  -- times of `U` are regular times of the row
  have hslab : ∀ q ∈ U, -a + q.1 ∈ Icc (X (φ (κ i))).kernelStart (X (φ (κ i))).time := by
    intro q hq
    have h4 := hrows.four_le_slab_length (φ (κ i))
    rw [htime] at h4 ⊢
    exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  refine ⟨U, hUo, ?_, ?_, ?_⟩
  · rintro ⟨σ, z, v, w⟩ ⟨hσ, hz, -⟩
    refine ⟨⟨by linarith [hσ.1, ha.2, hη'1], by linarith [hσ.2, ha.1, hη'1]⟩, hKc hz, ?_⟩
    exact hi ⟨z, hz, rfl⟩
  · intro q hq
    refine (D.contDiffAt_rowMetricCoord_of_mem φc ht.1 hc' i hq.2.1 hq.2.2 ?_).contDiffWithinAt
    change -a + q.1 ∈ Ioo (splittingStart (X (φ (κ i))).time
      (hrows.slabTolerance (φ (κ i))) 1) (X (φ (κ i))).time
    rw [hrows.splittingStart_slabTolerance (φ (κ i))]
    have h4 := hrows.four_le_slab_length (φ (κ i))
    rw [htime] at h4 ⊢
    exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  · intro q hq
    exact (X (φ (κ i))).hasDerivAt_rowMetricCoord (-a) _ c' q
      (hrows.regular (φ (κ i)) (hslab q hq))

end RicciFlow.Bamler.Structure
