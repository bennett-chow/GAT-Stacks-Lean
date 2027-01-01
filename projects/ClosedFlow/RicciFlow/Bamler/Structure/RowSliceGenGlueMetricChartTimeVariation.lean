/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricChartProof
import RicciFlow.Bamler.Structure.Thm1560RowGramSmoothProof

/-! # The fixed-base-time slice metric child over its time-variation child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGlueMetricFixedTimeGen_of_timeVariation` proves the child
`RowSliceGlueMetricFixedTimeStatementGen E n k Δ` (`RowSliceGenGlueMetricChartProof.lean`) over
the named child `RowSliceGlueMetricTimeVariationStatementGen E n k Δ`: on a window `|σ| ≤ η`,
the coordinate expression `H_i(σ, z, v, w) = g_i(-a + σ)(dF_i v, dF_i w)(F_i z)` of the row
metrics along the slice `F_i = ψ_i(φ(c'⁻¹ ·, -a))` varies by `H_i(σ, ·) - H_i(0, ·) → 0` in
every `C^p` (the Ricci decay of the almost static rows).

*Proved here.*

* `norm_iteratedFDeriv_comp_snd_le`: precomposition with `Prod.snd` does not increase the
  norms of iterated derivatives (at points of local smoothness).
* `MapCPConvergenceOn.of_timeVariation`: `C^p` convergence on `[-η, η] × S` from the
  time-variation convergence, the convergence at `σ = 0` and smoothness.
* `LimitRowSpacetimeMapsAlong'.eventually_contDiffAt_rowMetricCoord`: the expressions `H_i`
  are eventually smooth at the points of `L × K × _` (`slice_smooth`, `exhausts` and the joint
  smoothness of the row metrics on their regular slab).
* The parent: `H_i(0, ·) → g'_{φ,-a}` is `D.slice_metric` at the time `-a`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Two analytic tools -/

section Tools

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Precomposition with `Prod.snd` does not increase the norm of an iterated derivative at a
point where the function is `C^r`. -/
theorem norm_iteratedFDeriv_comp_snd_le (f : V → G) (x : ℝ × V) (r : ℕ)
    (hf : ContDiffAt ℝ r f x.2) :
    ‖iteratedFDeriv ℝ r (fun y : ℝ × V => f y.2) x‖ ≤ ‖iteratedFDeriv ℝ r f x.2‖ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := r) le_rfl (by simp)
  have hs : IsOpen (interior u) := isOpen_interior
  have hxs : x.2 ∈ interior u := mem_interior_iff_mem_nhds.2 hu
  have hfs : ContDiffOn ℝ r f (interior u) := hfu.mono interior_subset
  set g : ℝ × V →L[ℝ] V := ContinuousLinearMap.snd ℝ ℝ V with hg
  have hgs : IsOpen (g ⁻¹' interior u) := hs.preimage g.continuous
  have hxg : x ∈ g ⁻¹' interior u := hxs
  have h := g.iteratedFDerivWithin_comp_right hfs hs.uniqueDiffOn hgs.uniqueDiffOn hxg
    (i := r) le_rfl
  have hxs' : g x ∈ interior u := hxs
  rw [iteratedFDerivWithin_of_isOpen r hgs hxg,
    iteratedFDerivWithin_of_isOpen r hs hxs'] at h
  change ‖iteratedFDeriv ℝ r (f ∘ g) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hg1 : ‖g‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  calc ‖iteratedFDeriv ℝ r f (g x)‖ * ∏ _ : Fin r, ‖g‖
      ≤ ‖iteratedFDeriv ℝ r f (g x)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hg1
    _ = ‖iteratedFDeriv ℝ r f x.2‖ := mul_one _

/-- **`C^p` convergence on a time window from the time variation.** If
`H_i(σ, y) - H_i(0, y) → 0` in `C^p` on `[-η, η] × S`, `H_i(0, ·) → G` in `C^p` on `S`, the
`H_i` are eventually `C^p` on `[-η, η] × S` and `G` is `C^p` on `S`, then `H_i → G ∘ snd` in
`C^p` on `[-η, η] × S`. -/
theorem MapCPConvergenceOn.of_timeVariation {S : Set V} {η : ℝ} {p : ℕ} {H : ℕ → ℝ × V → G}
    {Ginf : V → G}
    (hV : MapCPConvergenceOn (Icc (-η) η ×ˢ S) p (fun i q => H i q - H i (0, q.2))
      (fun _ => 0))
    (hS : MapCPConvergenceOn S p (fun i y => H i (0, y)) Ginf)
    (hsm : ∀ᶠ i in atTop, ∀ q ∈ Icc (-η) η ×ˢ S, ContDiffAt ℝ p (H i) q)
    (hG : ∀ y ∈ S, ContDiffAt ℝ p Ginf y) (hη : 0 ≤ η) :
    MapCPConvergenceOn (Icc (-η) η ×ˢ S) p H (fun q => Ginf q.2) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := hV (ε / 2) (by positivity)
  obtain ⟨k1, hk1⟩ := hS (ε / 2) (by positivity)
  obtain ⟨k2, hk2⟩ := eventually_atTop.1 hsm
  refine ⟨max k0 (max k1 k2), fun k hk r hr x hx => ?_⟩
  have hk0' : k0 ≤ k := le_of_max_le_left hk
  have hk1' : k1 ≤ k := le_of_max_le_left (le_of_max_le_right hk)
  have hk2' : k2 ≤ k := le_of_max_le_right (le_of_max_le_right hk)
  have hrp : (r : WithTop ℕ∞) ≤ p := by exact_mod_cast hr
  have hx0 : ((0 : ℝ), x.2) ∈ Icc (-η) η ×ˢ S := ⟨⟨by linarith, hη⟩, hx.2⟩
  have hHx : ContDiffAt ℝ r (H k) x := (hk2 k hk2' x hx).of_le hrp
  have hH0 : ContDiffAt ℝ r (H k) ((0 : ℝ), x.2) := (hk2 k hk2' _ hx0).of_le hrp
  have hGk : ContDiffAt ℝ r (fun y => H k ((0 : ℝ), y)) x.2 :=
    hH0.comp x.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  have hGinf : ContDiffAt ℝ r Ginf x.2 := (hG _ hx.2).of_le hrp
  have hVx : ContDiffAt ℝ r (fun q : ℝ × V => H k q - H k ((0 : ℝ), q.2)) x :=
    hHx.sub (hGk.comp x contDiffAt_snd)
  have hQx : ContDiffAt ℝ r (fun q : ℝ × V => H k ((0 : ℝ), q.2) - Ginf q.2) x :=
    (hGk.sub hGinf).comp x contDiffAt_snd
  have hsplit : (fun q : ℝ × V => H k q - Ginf q.2) =
      (fun q : ℝ × V => H k q - H k ((0 : ℝ), q.2)) +
        (fun q : ℝ × V => H k ((0 : ℝ), q.2) - Ginf q.2) := by
    funext q
    simp only [Pi.add_apply]
    abel
  have h1 := hk0 k hk0' r hr x hx
  have h2 := hk1 k hk1' r hr x.2 hx.2
  simp only [mapDerivNorm, sub_zero] at h1 h2
  have h3 := norm_iteratedFDeriv_comp_snd_le (fun y => H k ((0 : ℝ), y) - Ginf y) x r
    (hGk.sub hGinf)
  simp only [mapDerivNorm]
  rw [hsplit, iteratedFDeriv_add_apply hVx hQx]
  calc ‖iteratedFDeriv ℝ r (fun q : ℝ × V => H k q - H k ((0 : ℝ), q.2)) x +
        iteratedFDeriv ℝ r (fun q : ℝ × V => H k ((0 : ℝ), q.2) - Ginf q.2) x‖
      ≤ ‖iteratedFDeriv ℝ r (fun q : ℝ × V => H k q - H k ((0 : ℝ), q.2)) x‖ +
        ‖iteratedFDeriv ℝ r (fun q : ℝ × V => H k ((0 : ℝ), q.2) - Ginf q.2) x‖ :=
        norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 (h3.trans h2)
    _ = ε := add_halves ε

end Tools

/-! ## Eventual smoothness of the coordinate expressions -/

section Smooth

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {b : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M b o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M b o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M b)} {κ : ℕ → ℕ}

/-- **The coordinate expressions along a slice of the glued maps are eventually smooth.** For a
compact `K` of a chart `c'` whose slice points at the chart time `s` lie in `ℛ*`, and a set `L`
of time offsets with `s + L` eventually in the regular slab of the rows, the expressions
`(σ, z, v, w) ↦ g_i(s + σ)(dF_i v, dF_i w)(F_i z)`, `F_i = ψ_i(φ(c'⁻¹ ·, s))`, are eventually
smooth at every point of `L × K × _`. -/
theorem LimitRowSpacetimeMapsAlong'.eventually_contDiffAt_rowMetricCoord
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M b hI hIn hcompat κ) (φc : R.flow.RegularChart)
    {s : ℝ} (hs : s ∈ φc.times) {c' : OpenPartialHomeomorph φc.Carrier
      (EuclideanSpace ℝ (Fin φc.dim))} (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim))
      φc.Carrier) {K : Set (EuclideanSpace ℝ (Fin φc.dim))} (hKc : K ⊆ c'.target)
    (hK : IsCompact K)
    (hKst : ∀ z ∈ K, φc.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M b hI hIn hcompat)
    {L : Set ℝ} (hL : ∀ᶠ i in atTop, ∀ σ ∈ L, s + σ ∈
      Ioo (splittingStart (Z (φ (κ i))).T (Z (φ (κ i))).tolerance 1) (Z (φ (κ i))).T) :
    ∀ᶠ i in atTop, ∀ q ∈ L ×ˢ (K ×ˢ (univ : Set (EuclideanSpace ℝ (Fin φc.dim) ×
        EuclideanSpace ℝ (Fin φc.dim)))),
      ContDiffAt ℝ ∞ (rowMetricCoord (Z (φ (κ i))).S.base.metric s
        (fun y => D.map i (φc.toSpaceTime (y, ⟨s, hs⟩))) c') q := by
  have hcont : Continuous fun y : φc.Carrier => φc.toSpaceTime (y, ⟨s, hs⟩) :=
    φc.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set Kst := (fun z => φc.toSpaceTime (c'.symm z, ⟨s, hs⟩)) '' K
  have hKst' : IsCompact Kst :=
    hK.image_of_continuousOn (hcont.comp_continuousOn (c'.continuousOn_symm.mono hKc))
  have hdom := D.exhausts Kst hKst' (by
    rintro _ ⟨z, hz, rfl⟩
    exact hKst z hz)
  filter_upwards [hdom, hL] with i hi hLi
  rintro q ⟨hq1, hq2, -⟩
  set Fi : φc.Carrier → (Z (φ (κ i))).M := fun y => D.map i (φc.toSpaceTime (y, ⟨s, hs⟩))
  have hO : IsOpen {y : φc.Carrier | φc.toSpaceTime (y, ⟨s, hs⟩) ∈ D.domain i} :=
    (D.domain_open i).preimage hcont
  have hcz : c'.symm q.2.1 ∈ {y : φc.Carrier | φc.toSpaceTime (y, ⟨s, hs⟩) ∈ D.domain i} :=
    hi ⟨q.2.1, hq2, rfl⟩
  have hFat : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞ Fi (c'.symm q.2.1) :=
    (D.slice_smooth φc i s hs).contMDiffAt (hO.mem_nhds hcz)
  have hsymm : ContMDiffAt (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm q.2.1 :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
      (c'.open_target.mem_nhds (hKc hq2))
  have hcomp : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞ (Fi ∘ c'.symm) q.2.1 := hFat.comp _ hsymm
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim))
      (𝓡 φc.dim) ∞ Prod.snd ((q.1, q.2.1) : ℝ × EuclideanSpace ℝ (Fin φc.dim)) :=
    contDiff_snd.contMDiff.contMDiffAt
  have hF := hcomp.comp ((q.1, q.2.1) : ℝ × EuclideanSpace ℝ (Fin φc.dim)) hsnd
  have htime : s + ((q.1, q.2.1) : ℝ × EuclideanSpace ℝ (Fin φc.dim)).1 ∈
      Ioo (splittingStart (Z (φ (κ i))).T (Z (φ (κ i))).tolerance 1) (Z (φ (κ i))).T :=
    hLi q.1 hq1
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The time-variation child -/

variable (E) in
/-- **Child (time variation of the pulled back row metrics along a slice).** In the situation
of `RowSliceGlueMetricFixedTimeStatementGen`, along the slice `F_i = ψ_i(φ(·, -a))` of the glued
maps, the coordinate expression `H_i(σ, z, v, w) = g_i(-a + σ)(dF_i v, dF_i w)(F_i z)` varies in
`σ ∈ [-η, η]` by `H_i(σ, ·) - H_i(0, ·) → 0` in every `C^p`, on compacta of `c'`.

Why it is true (Bamler III l.4552–4561, the rows are almost static): by the Ricci flow,
`∂_σ H_i = -2 Ric_{g_i(-a + σ)}(dF_i v, dF_i w)(F_i z)`, and every higher `σ`-derivative of
`H_i` is a contraction of `∇^l Ric` with curvature terms. The rows are almost static with
`δ_i → 0`: `∫∫ |Ric|² dν dt ≤ δ_i` on `[-δ_i⁻¹, -δ_i] ⊇ [-a - η, -a + η]`. On the compact
`φ(c'⁻¹ K, -a) ⊆ ℛ*` the conjugate kernel at the points `ψ_i(x)` and the times `-a + σ` has a
positive floor (`density_lower`), and `|∇^m Rm|` is bounded near them (`radius_lower` and
Shi's estimates), so `|∇^l Ric|_{g_i} → 0` uniformly near `F_i(K)` for `|σ| ≤ η`, `η` small.
Since `F_i^* g_i(-a)` converges in `C^∞` (`slice_metric`), the chart derivatives of `F_i` are
bounded, so the coordinate `C^p` norms of `H_i(σ, ·) - H_i(0, ·) = ∫_0^σ ∂_σ H_i` tend to `0`.
Nothing uses `n = 4`. -/
def RowSliceGlueMetricTimeVariationStatementGen (n k Δ : ℕ) : Prop :=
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
        (fun i q => rowMetricCoord (X (φ (κ i))).data.S.base.metric
            (-a) (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c' q -
          rowMetricCoord (X (φ (κ i))).data.S.base.metric
            (-a) (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c' (0, q.2))
        (fun _ => 0)

/-! ## The parent -/

/-- **The fixed-base-time slice metric child over its time-variation child.** -/
theorem rowSliceGlueMetricFixedTimeGen_of_timeVariation {n k Δ : ℕ}
    (h : RowSliceGlueMetricTimeVariationStatementGen.{u} E n k Δ) :
    RowSliceGlueMetricFixedTimeStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv a
    ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨η, hη, hvar⟩ := h hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
    hCc hCs hconv a ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  set η' := min η (min (1 / 2) ((-a - b) / 2)) with hη'
  have hη'pos : 0 < η' := lt_min hη (lt_min (by norm_num) (by linarith))
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'1 : η' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'b : η' ≤ (-a - b) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η', hη'pos, fun p => ?_⟩
  have hsub : Icc (-η') η' ×ˢ (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1)) ⊆
      Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
    prod_mono (Icc_subset_Icc (neg_le_neg hη'η) hη'η) subset_rfl
  have hV := (hvar p).mono_set hsub
  have hmemK : ∀ z ∈ K, φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩) ∈
      limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn hcompat :=
    fun z _ => hmem (φc.toSliceManifold ht hn (c'.symm z))
  have heq : ∀ i, (hrows.limitRow (φ (κ i))).T + -a = -a + 0 := fun i => by
    change (X (φ (κ i))).time + -a = -a + 0
    rw [htime]
    ring
  have hsl : MapCPConvergenceOn (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1
      ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1)) p
      (fun i y => rowMetricCoord (X (φ (κ i))).data.S.base.metric (-a)
        (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c' ((0 : ℝ), y))
      (sliceMetricCoord (φc.metric (-a)) c') := by
    have h0 := D.slice_metric φc (-a) ht.1 c' hc' K hKc hK hmemK p
    have hfun : (fun i y => rowMetricCoord (X (φ (κ i))).data.S.base.metric (-a)
        (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c' ((0 : ℝ), y)) =
        fun i => rowSliceMetricCoord ((hrows.limitRow (φ (κ i))).S.base.metric
          ((hrows.limitRow (φ (κ i))).T + -a))
          (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c' := by
      funext i y
      rw [heq i]
      rfl
    rw [hfun]
    exact h0
  have hL : ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η') η', -a + σ ∈
      Ioo (splittingStart (hrows.limitRow (φ (κ i))).T (hrows.limitRow (φ (κ i))).tolerance 1)
        (hrows.limitRow (φ (κ i))).T := by
    filter_upwards [eventually_ge_atTop M] with i hi σ hσ
    have hMi : M ≤ κ i := hi.trans (hκ.id_le i)
    have h1 := hlt (κ i - M)
    rw [Nat.sub_add_cancel hMi] at h1
    change splittingStart 0 (hrows.slabTolerance (φ (κ i))) 1 < b at h1
    change -a + σ ∈ Ioo (splittingStart (X (φ (κ i))).time (hrows.slabTolerance (φ (κ i))) 1)
      (X (φ (κ i))).time
    rw [htime]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2, ha.1]⟩
  have hsm := D.eventually_contDiffAt_rowMetricCoord φc ht.1 hc' hKc hK hmemK hL
  have hsm' : ∀ᶠ i in atTop, ∀ q ∈ Icc (-η') η' ×ˢ (K ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1)),
      ContDiffAt ℝ p (rowMetricCoord (X (φ (κ i))).data.S.base.metric (-a)
        (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c') q := by
    filter_upwards [hsm] with i hi q hq
    exact (hi q ⟨hq.1, hq.2.1, mem_univ _⟩).of_le (mod_cast le_top)
  have hG : ∀ y ∈ K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1),
      ContDiffAt ℝ p (sliceMetricCoord (φc.metric (-a)) c') y := by
    intro y hy
    have h1 := sliceMetricCoord_contDiffOn (φc.metric (-a)) hc'
    exact ((h1.contDiffAt ((c'.open_target.prod isOpen_univ).mem_nhds
      ⟨hKc hy.1, mem_univ _⟩))).of_le (mod_cast le_top)
  have hfin := MapCPConvergenceOn.of_timeVariation hV hsl hsm' hG hη'pos.le
  have hlim : limitMetricCoord (φc.metric (-a)) c' =
      fun q => sliceMetricCoord (φc.metric (-a)) c' q.2 := rfl
  rw [hlim]
  exact hfin

end RicciFlow.Bamler.Structure
