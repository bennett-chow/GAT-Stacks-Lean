/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenRegularCoreKids
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.Structure.RowSlicePointKernelBridgeProof
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.MetricFlow.FlowBoxMap

/-! # Convergence on the regular slice manifold `ℛ_{-a}`, dimension `n`, over the glued maps

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 and `Cor_RRstar_RR`
(l.5264).

`rowSliceRegularConvergenceGen'_of_children` proves the frozen
`RowSliceRegularConvergenceStatementGen' E n k Δ` (`RowSliceGenRegularCoreKids.lean`) over
three named children, all stated for Lane B's glued maps `LimitRowSpacetimeMapsAlong'`
(`LimitRowSpacetimeGlue.lean`):

* `LimitRowSpacetimeGlueAlongTendstoStatement E` (Theorem 9.31 with its part (c)): Lane B's
  gluing child `LimitRowSpacetimeGlueAlongStatement E`, strengthened by the exhaustion of the
  regular part of the window (Theorem 9.31 in the paper's sense) and the point convergence of
  Theorem 9.31(c). It implies B's child (`limitRowSpacetimeGlueAlong_of_tendsto`). The point
  convergence is not a consequence of the fields of the glued maps: composing them with a
  rotation of a Gaussian limit about the pole keeps every field (including the two-point
  kernel) and moves the limit points.
* `RowSliceGlueMetricStatementGen E n k Δ`: for every glued maps whose `ℛ*` contains the slice
  `ℛ_{-a}`, the slices of the maps at `-a`, read at the row times `tᵢ + σ`, pull back the row
  metrics to the slice metric.
* `RowSliceGluePotentialStatementGen E n k Δ`: for the same maps, the limit potential with the
  potential and test convergence.

**Proved here.** This is the dimension-`n` port of the `n = 4` assembly
`rowSliceRegularConvergence_of_children` (`RowSliceRegularConvergenceProof.lean`, not imported).
The split static rows are transported to limit rows by Lane A's import-clean copies
(`SplitStaticRows.pkb_isLimitRowSlabLimit`, `pkb_limitRow_tolerance_tendsto`,
`pkb_rowPointsConvergeWithin_iff`), with the window `Ioo (-a - 1) 0` on which `Setting` holds.
The slice lies in `ℛ*` by the exhaustion clause of the first child. The domains are the slices
`(U_i)_{-a}`, the charts the slices of `ψ_i` at `-a` (smooth by `slice_smooth` read through the
slice-manifold charts, injective by `injOn`, hence measurable embeddings), and the chart images
converge within `C` by the point clause of the first child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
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
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The slices of the glued maps -/

namespace LimitRowSpacetimeMapsAlong'

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {b : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M b o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M b o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M b)} {κ : ℕ → ℕ}

/-- The slice `(U_i)_{-a}` of the `i`-th domain of glued maps, in `SliceManifold R.flow (-a) n`.
-/
def sliceDomainGen (D : LimitRowSpacetimeMapsAlong' Z φ R C M b hI hIn hcompat κ) (a : ℝ)
    (n : ℕ) (i : ℕ) : Set (MetricFlow.SliceManifold R.flow (-a) n) :=
  sliceInclusionGen R.flow (-a) n ⁻¹' D.domain i

/-- The slice at `-a` of the `i`-th glued map, on `SliceManifold R.flow (-a) n`. -/
def sliceChartGen (D : LimitRowSpacetimeMapsAlong' Z φ R C M b hI hIn hcompat κ) (a : ℝ)
    (n : ℕ) (i : ℕ) : MetricFlow.SliceManifold R.flow (-a) n → (Z (φ (κ i))).M :=
  fun z => D.map i (sliceInclusionGen R.flow (-a) n z)

end LimitRowSpacetimeMapsAlong'

/-! ## The children -/

variable (E) in
/-- **Child (Theorem 9.31 with exhaustion of `ℛ` and part (c)).** In the situation of Lane B's
`LimitRowSpacetimeGlueAlongStatement E`, along a further subsequence `σ ∘ ns` of every
subsequence `σ` there are glued maps `D` such that

* every compact set of regular points of `R` at window times `(a, 0)` lies in `D.domain k` for
  large `k` (the `U_k` exhaust `ℛ ∩ {a < t < 0}`);
* for a regular point `x` at a window time and slab times `sₖ → t(x)` before the pole time, the
  row points `(ψₖ x, sₖ)` converge to `x` within `C` (reindexed along `σ ∘ ns`).

Why it is true: Theorem 9.31 (Bamler II, `synthflow31-arxiv-2.tex` l.5430, in the paper's
sense: `ℛ* = ℛ`, and the exhaustion `U_k` of `ℛ` with time-preserving diffeomorphisms `ψ_k`)
gives the glued maps of B's child, with `U_k` exhausting `ℛ = ℛ*`; and (c): `x_k → x_∞ ∈ ℛ`
within `C` iff `x_k ∈ V_k` for large `k` and `ψ_k⁻¹(x_k) → x_∞`. For `sₖ → t(x)`, since
`ψ_k^* ∂_t → ∂_t` uniformly near `x` and `U_k` contains a fixed parabolic neighbourhood of `x`
for large `k`, the point `(ψ_k x, sₖ)` is `ψ_k(x'_k)` with `x'_k → x`, and (c) applies. The
point clause is not implied by the other fields (composition with an isometry of the limit
preserving `v^∞` and the two-point kernel keeps them). -/
def LimitRowSpacetimeGlueAlongTendstoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∃ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat (σ ∘ ns),
          (∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ R.flow.regularPart →
            (∀ x ∈ K, (x.time : ℝ) ∈ Ioo a 0) → ∀ᶠ k in atTop, K ⊆ D.domain k) ∧
          ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a 0 → ∀ s : ℕ → ℝ,
            Tendsto s atTop (𝓝 (x.time : ℝ)) →
            (∀ k, s k ∈ Ico (Z (φ ((σ ∘ ns) k))).shiftStart 0) →
            LimitRowAlongPointsConverge C (σ ∘ ns) s (fun k => D.map k x) x

/-- The first child implies Lane B's gluing child `LimitRowSpacetimeGlueAlongStatement E`. -/
theorem limitRowSpacetimeGlueAlong_of_tendsto
    (h : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E) :
    LimitRowSpacetimeGlueAlongStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, D, -⟩ := h Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  exact ⟨ns, hns, ⟨D⟩⟩

variable (E) in
/-- **Child (metric convergence on the slice, dimension `n`).** In the situation of
`RowSliceRegularConvergenceStatementGen'`, for a window `Ioo b 0 ∋ -a` on which `Setting` holds
and every glued maps `D` (`LimitRowSpacetimeMapsAlong'`) of the transported limit rows along a
subsequence `κ` whose `ℛ*` contains the slice manifold `ℛ_{-a}`, the slices of the maps at
`-a`, read at the row times `tᵢ + σ` (`|σ| ≤ η`), pull back the row metrics to the slice metric
`g^∞_{-a}` in every `C^p`, on compacta of every chart of `ℛ_{-a}`.

Why it is true (Bamler II Theorem 9.31(a), l.5430; Bamler III l.4552–4561), as for the `n = 4`
sibling `RowSliceGlueMetricStatement`: a compact `K` of a chart lies in a compact of `ℛ*` with
a parabolic neighbourhood `K × [-a - 2η, -a + 2η]` in `ℛ*` (open), eventually inside `U_i`. By
`time_vector` the spatial map `ψ_i(·, -a)` at the row time `-a + τ` is `ψ_i(·, -a + τ) ∘ θ_{i,τ}`
with `θ_{i,τ} → id` in `C^∞`, uniformly for `|τ| ≤ 2η`; by `joint_metric` the pullbacks converge
to `g^∞_{-a+τ}` pulled back by the flow of `∂_t`. The rows are almost static (`δ_i → 0`), so
`g^∞` is static on `ℛ`: the limit is `g^∞_{-a}` for every `τ`, with all `τ`-derivatives tending
to zero. Since `tᵢ → -a`, the window `tᵢ + [-η, η]` lies in `-a + [-2η, 2η]` eventually. Nothing
uses `n = 4`. -/
def RowSliceGlueMetricStatementGen (n k Δ : ℕ) : Prop :=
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
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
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
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) (MetricFlow.SliceManifold R.flow (-a) n),
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (φ (κ i))).data.S.base.metric
          (t (φ (κ i))) (D.sliceChartGen a n i) c)
        (limitMetricCoord (MetricFlow.SliceManifold.metric R.flow (-a) n) c)

variable (E) in
/-- **Child (limit potential, potential and test convergence on the slice, dimension `n`).**
In the situation of `RowSliceGlueMetricStatementGen`, for every glued maps `D` along `κ` whose
`ℛ*` contains `ℛ_{-a}`, there is a smooth potential `f∞` on `ℛ_{-a}` such that the row
potentials at `tᵢ` composed with the slices of the maps at `-a` converge to `f∞` in `C^∞` on
compacta of every chart, and the row conjugate measures at `tᵢ`, pulled back by the slices on
their domains, converge on compactly supported tests to `(4π a)^{-n/2} e^{-f∞} dg^∞_{-a}`.

Why it is true (Bamler II Theorem 9.31(a), (f), l.5430; Bamler III l.4552–4561), as for the
`n = 4` sibling `RowSliceGluePotentialStatement`: put `f∞ := -log((4π a)^{n/2} v^∞)` on
`ℛ_{-a}`, with `v^∞ > 0` the smooth density of `ν^∞_{-a}` (`density_eq`; positive by the strong
maximum principle for `□* v^∞ = 0`). By `density_joint`, `v_i ∘ ψ_i → v^∞` in `C^∞` on
space-time compacta of `ℛ*`; with `time_vector`, the static limit and `tᵢ → -a`, the kernels
`K_i(p_i, 0; ψ_i(·, -a), tᵢ)` converge to `v^∞(·, -a)` in `C^∞_loc`, and
`kernelPotential = -log K - (n/2) log(4π(0 - tᵢ))` converges to `f∞`. For a test `h` with
compact support in `ℛ_{-a}`, eventually inside the slice domains, the pulled back measure is
`(v_i ∘ ψ_i) · ψ_i^* dg_i(tᵢ)`, and with the slice metric convergence its integral against `h`
tends to `∫ h v^∞ dg^∞_{-a}`. -/
def RowSliceGluePotentialStatementGen (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  ∀ htime : (∀ i, (X i).time = 0),
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), ∀ hR : R.times = Iic 0,
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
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
  letI : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) n) :=
    sliceManifold_sigmaCompactSpace_gen hR (-a) n
  ∃ potential : MetricFlow.SliceManifold R.flow (-a) n → ℝ,
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ potential ∧
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) (MetricFlow.SliceManifold R.flow (-a) n),
      MapCInfConvergenceOnCompacts c.target
        (fun i z => kernelPotential (X (φ (κ i))).data.S.base.metric
          (X (φ (κ i))).kernel (t (φ (κ i))) (X (φ (κ i))).time
          (X (φ (κ i))).data.basepoint (D.sliceChartGen a n i (c.symm z)))
        (fun z => potential (c.symm z))) ∧
    ∀ h : CompactlySupportedContinuousMap (MetricFlow.SliceManifold R.flow (-a) n) ℝ,
      0 ≤ h → (∀ x, h x ≤ 1) →
      letI : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) n) := borel _
      Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
        ((conjugateKernelMeasure (X (φ (κ i))).data.S.base.metric
          (X (φ (κ i))).kernel (X (φ (κ i))).time
          (X (φ (κ i))).data.basepoint (t (φ (κ i)))).comap
            ((D.sliceDomainGen a n i).domRestrict (D.sliceChartGen a n i))))) atTop
        (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 n)
          (MetricFlow.SliceManifold R.flow (-a) n)
          (MetricFlow.SliceManifold.metric R.flow (-a) n)).withDensity
          fun x => ENNReal.ofReal (heatNormalizationGen n a * Real.exp (-potential x)))))

/-! ## The parent -/

/-- **Convergence on the regular slice manifold `ℛ_{-a}`, dimension `n`, over its three
children.** -/
theorem rowSliceRegularConvergenceGen'_of_children {n k Δ : ℕ}
    (hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E)
    (hmetric : RowSliceGlueMetricStatementGen.{u} E n k Δ)
    (hpot : RowSliceGluePotentialStatementGen.{u} E n k Δ) :
    RowSliceRegularConvergenceStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith [ha.1]) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨ns, hns, D, hexh, hpt⟩ := hglue A hrows.limitRow hlim φ R _ hZ (-a - 1) N hlt hS hI
    hIn hcompat id strictMono_id
  have hκ : StrictMono (id ∘ ns) := strictMono_id.comp hns
  have hs : -a ∈ Ioo (-a - 1) 0 := ⟨by linarith, by linarith [ha.1]⟩
  have hreg : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      sliceInclusionGen R.flow (-a) n z ∈ R.flow.regularPart :=
    fun z => (z : R.flow.regularPart).2
  have htw : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      ((sliceInclusionGen R.flow (-a) n z).time : ℝ) = -a :=
    fun z => MetricFlow.SliceManifold.time_val z
  have hmem : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      sliceInclusionGen R.flow (-a) n z ∈
        limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) N (-a - 1) hI hIn
          hcompat := by
    intro z
    have hK := hexh {sliceInclusionGen R.flow (-a) n z} isCompact_singleton
      (singleton_subset_iff.2 (hreg z)) (by
        rintro _ rfl
        rw [htw z]
        exact hs)
    obtain ⟨i, hi⟩ := hK.exists
    exact D.domain_subset i (hi rfl)
  obtain ⟨f, hf, hfconv, htests⟩ := hpot hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc
    hRb hR0 C hCc hCs hconv t hage a ha hA (-a - 1) N (by linarith) hlt hS hI hIn hcompat
    (id ∘ ns) hκ D hmem
  have hcont := (isEmbedding_sliceInclusionGen R.flow (-a) n).continuous
  have hopen : ∀ i, IsOpen (D.sliceDomainGen a n i) := fun i => (D.domain_open i).preimage hcont
  have hsmooth : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (D.sliceChartGen a n i)
      (D.sliceDomainGen a n i) := by
    intro i z hz
    have hta := z.mem_openTimes_regularChartAt
    have hdz := z.dim_regularChartAt
    have hU : IsOpen (z.regularChartAt.toSliceManifold hta hdz ⁻¹' D.sliceDomainGen a n i) :=
      (hopen i).preimage (z.regularChartAt.continuous_toSliceManifold hta hdz)
    have hpz : z.pointAt ∈
        z.regularChartAt.toSliceManifold hta hdz ⁻¹' D.sliceDomainGen a n i := by
      rw [mem_preimage, MetricFlow.SliceManifold.toSliceManifold_pointAt]
      exact hz
    have h2 : ContMDiffAt (𝓡 z.regularChartAt.dim) 𝓘(ℝ, E) ∞
        (D.sliceChartGen a n i ∘ z.regularChartAt.toSliceManifold hta hdz) z.pointAt :=
      ((D.slice_smooth z.regularChartAt i (-a) hta.1).mono fun _ hy => hy).contMDiffAt
        (hU.mem_nhds hpz)
    have h3 := MetricFlow.SliceManifold.contMDiffAt_of_comp_toSliceManifold _ hta hdz h2
    rw [MetricFlow.SliceManifold.toSliceManifold_pointAt] at h3
    exact h3.contMDiffWithinAt
  have hinj : ∀ i,
      Function.Injective ((D.sliceDomainGen a n i).domRestrict (D.sliceChartGen a n i)) := by
    rintro i ⟨z, hz⟩ ⟨w, hw⟩ h
    have he := D.injOn i _ hz _ hw ((htw z).trans (htw w).symm) h
    exact Subtype.ext ((isEmbedding_sliceInclusionGen R.flow (-a) n).injective he)
  have htend : Tendsto t atTop (𝓝 (-a)) := by
    have h := hA.neg
    simp only [htime, zero_sub, neg_neg] at h
    exact h
  have hslab : ∀ i, t (φ ((id ∘ ns) i)) ∈
      Ico (hrows.limitRow (φ ((id ∘ ns) i))).shiftStart 0 := by
    intro i
    rw [hrows.limitRow_shiftStart (htime _)]
    have hk := hrows.kernel_start (φ ((id ∘ ns) i))
    have hpos := hrows.tolerance_pos (φ ((id ∘ ns) i))
    have hle := hrows.tolerance_le (φ ((id ∘ ns) i))
    have hg := hage (φ ((id ∘ ns) i))
    simp only [htime, splittingStart, one_pow, mul_one, zero_sub] at hg hk
    have h4 : (4 : ℝ) ≤ (δ (φ ((id ∘ ns) i)))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hpos]
      linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
    obtain ⟨hg1, hg2⟩ := hg
    constructor <;> linarith
  have _ : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) n) :=
    sliceManifold_sigmaCompactSpace_gen hR (-a) n
  exact ⟨{
    κ := id ∘ ns
    strictMono := hκ
    potential := f
    potential_smooth := hf
    domain := D.sliceDomainGen a n
    domain_open := hopen
    exhausts := fun K hK => by
      have hK' := hK.image hcont
      filter_upwards [D.exhausts _ hK' (by rintro _ ⟨z, -, rfl⟩; exact hmem z)] with i hi
      exact fun z hz => hi ⟨z, hz, rfl⟩
    chart := D.sliceChartGen a n
    chart_smooth := hsmooth
    chart_embedding := fun i => by
      let _ : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) n) := borel _
      have _ : BorelSpace (MetricFlow.SliceManifold R.flow (-a) n) := ⟨rfl⟩
      have _ : SigmaCompactSpace (D.sliceDomainGen a n i) :=
        MetricFlow.SliceManifold.sigmaCompactSpace_opens (by rw [hR]; exact ordConnected_Iic)
          (by rw [hR]; exact ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩)
          ⟨_, hopen i⟩
      exact measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
        (hsmooth i).continuousOn.domRestrict (hinj i)
    metric_converges := hmetric hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
      hCc hCs hconv t hage a ha hA (-a - 1) N (by linarith) hlt hS hI hIn hcompat (id ∘ ns) hκ D
      hmem
    potential_converges := hfconv
    tests := htests
    chart_tendsto := fun z => (hrows.pkb_rowPointsConvergeWithin_iff htime C (id ∘ ns) _ _
      _).2 (hpt _ (hreg z) (by rw [htw z]; exact hs) _ (by
        rw [htw z]
        exact htend.comp (hφ.comp hκ).tendsto_atTop) hslab) }⟩

end RicciFlow.Bamler.Structure
