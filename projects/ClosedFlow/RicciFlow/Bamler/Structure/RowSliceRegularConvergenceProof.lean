/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRegularCoreProof
import RicciFlow.Bamler.Structure.LimitRowGlueMaps
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.MetricFlow.FlowBoxMap

/-! # Convergence of the rows on the regular slice manifold, over the glue engine

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 and `Cor_RRstar_RR`
(l.5264).

`rowSliceRegularConvergence_of_children` proves the frozen
`RowSliceRegularConvergenceStatement E k Δ` over three named children:

* `LimitRowGlueMapsCoreTendstoStatement E`: the gluing core `LimitRowGlueMapsCore` of the
  limit rows, together with the point convergence of Theorem 9.31(c) for its maps;
* `RowSliceGlueMetricStatement E k Δ`: the slice metric convergence for the slices of the maps
  of every core at `-a`, read at the row times `tᵢ`;
* `RowSliceGluePotentialStatement E k Δ`: the limit potential with the potential and test
  convergence for the same slices.

**Proved here.** The split static rows are transported to limit rows
(`SplitStaticRows.isLimitRowSlabLimit`, `SplitStaticRows.limitRow_tolerance_tendsto`), with the
window `Ioo (-a - 1) 0` on which `Setting` holds (`IsLimitRowSlabLimit.exists_setting_restrict`).
Every point of the slice manifold `ℛ_{-a}` lies in `ℛ*` (`limitRowRegularStar`,
`sliceManifoldInclusion_mem_limitRowStar`). The domains are the slices `(U_i)_{-a}` (open; they
exhaust `ℛ_{-a}` since images of compact sets are compact subsets of `ℛ*`), the charts are the
slices of `ψ_i` at `-a` (smooth on the domains by `slice_smooth` read in the slice maps of the
slice manifold), injective on the domains by `injOn` and hence measurable embeddings
(σ-compact domains, `measurableEmbedding_of_continuous_of_injective_of_sigmaCompact`), and the
chart images converge within `C` by the first child and `rowPointsConvergeWithin_iff_limitRow`.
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

namespace LimitRowGlueMapsCore

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {b : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M b o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M b o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M b)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- The slice `(U_i)_{-a}` of the `i`-th domain of a core, in the slice manifold `ℛ_{-a}`. -/
def sliceDomain (G : LimitRowGlueMapsCore Z φ R C M b hI hIn hcompat hR κ) (a : ℝ) (i : ℕ) :
    Set (MetricFlow.SliceManifold R.flow (-a) 4) :=
  sliceManifoldInclusion R.flow (-a) 4 ⁻¹' G.domain i

/-- The slice at `-a` of the `i`-th map of a core, on the slice manifold `ℛ_{-a}`. -/
def sliceChart (G : LimitRowGlueMapsCore Z φ R C M b hI hIn hcompat hR κ) (a : ℝ) (i : ℕ) :
    MetricFlow.SliceManifold R.flow (-a) 4 → (Z (φ (κ i))).M :=
  fun z => G.map i (sliceManifoldInclusion R.flow (-a) 4 z)

end LimitRowGlueMapsCore

/-! ## The children -/

variable (E) in
/-- **Child (gluing core with point convergence, Bamler II Theorem 9.31(c)).** In the situation
of `LimitRowGlueMapsCoreStatement`, along a further subsequence `σ ∘ ns` of every subsequence `σ`
there is a gluing core `G` whose maps satisfy: for every `x ∈ ℛ*` and all slab times
`sₖ → t(x)` before the pole time (`sₖ ∈ [shiftStart, 0)`; at `0` the slice of the slab pair
is the pole alone), the row points `(ψₖ x, sₖ)` converge to `x` within `C`.

This strengthens `LimitRowGlueMapsCoreStatement` (which it implies,
`limitRowGlueMapsCore_of_tendsto`); the point convergence is *not* a consequence of the other
core fields (composing the maps with an isometry of the limit preserving `v^∞` keeps them), so it
is stated with the core, for the maps of Theorem 9.31.

Why it is true: Theorem 9.31 (Bamler II, `synthflow31-arxiv-2.tex` l.5430) gives the exhaustion
`U_k` of `ℛ*` and time-preserving diffeomorphisms `ψ_k : U_k → V_k` with `ψ_k^* g_k → g^∞`,
`ψ_k^* ∂_t → ∂_t` in `C^∞_loc`, and (c): `x_k → x_∞ ∈ ℛ*` within `C` iff `x_k ∈ V_k` for large
`k` and `ψ_k⁻¹(x_k) → x_∞`. For `x ∈ ℛ*` and `sₖ → t(x)`, since `ψ_k^* ∂_t → ∂_t` uniformly
near `x` and `U_k ⊇` a fixed parabolic neighbourhood of `x` for large `k`, the point
`(ψ_k x, sₖ)` is `ψ_k(x'_k)` with `x'_k` on the near-worldline of `x` at time `sₖ`, and
`x'_k → x`; so (c) gives the convergence. The gluing core itself is the construction recorded at
`LimitRowGlueMapsCoreStatement` (Bamler III, `RF-30-arxiv-2.tex` l.4552–4561). -/
def LimitRowGlueMapsCoreTendstoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∃ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 (σ ∘ ns),
          ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ s : ℕ → ℝ,
            Tendsto s atTop (𝓝 (x.time : ℝ)) →
            (∀ k, s k ∈ Ico (Z (φ ((σ ∘ ns) k))).shiftStart 0) →
            LimitRowPointsConvergeWithin C (σ ∘ ns) s (fun k => G.map k x) x

/-- The first child implies the gluing core. -/
theorem limitRowGlueMapsCore_of_tendsto
    (h : LimitRowGlueMapsCoreTendstoStatement.{u} E) : LimitRowGlueMapsCoreStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, G, -⟩ := h Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  exact ⟨ns, hns, ⟨G⟩⟩

variable (E) in
/-- **Child (metric convergence on the slice).** In the situation of
`RowSliceRegularConvergenceStatement`, for a window `Ioo b 0 ∋ -a` on which `Setting` holds and
every gluing core `G` of the transported limit rows along every subsequence `κ`, the slices of
the maps at `-a`, read at the row times `tᵢ + σ` (`|σ| ≤ η`), pull back the row metrics to the
slice metric `g^∞_{-a}` in every `C^p`, on compacta of every chart of `ℛ_{-a}`.

Why it is true (Bamler II Theorem 9.31(a), l.5430; Bamler III l.4552–4561): every point of
`ℛ_{-a}` lies in `ℛ*` (`ℛ ⊆ ℛ*`, `Cor_RRstar_RR` l.5264, `limitRowRegularStar`), so a compact
`K` of a chart lies in a compact of `ℛ*` with a parabolic neighbourhood `K × [-a - 2η, -a + 2η]`
in `ℛ*`, eventually inside `U_i`. By `time_vector` (`ψ_i^* ∂_t → ∂_t` in `C^∞`) the spatial map
`ψ_i(·, -a)` at the row time `-a + τ` equals `ψ_i(·, -a + τ) ∘ θ_{i,τ}` with `θ_{i,τ} → id` in
`C^∞`, uniformly for `|τ| ≤ 2η`; by `joint_metric` the pullbacks converge to `g^∞_{-a+τ}` pulled
back by the flow of `∂_t`. The rows are almost static (`δ_i → 0`, `SplitStaticRows.static`), so
`Ric(g^∞) = 0` on `ℛ` and `g^∞` is static there: the limit is `g^∞_{-a}` for every `τ`, with all
`τ`-derivatives tending to zero. Since `tᵢ + a → 0`, the window `tᵢ + [-η, η]` lies in
`-a + [-2η, 2η]` eventually. The slice metric of `SliceManifold R.flow (-a) 4` is `g^∞_{-a}`. -/
def RowSliceGlueMetricStatement (k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E Δ →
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
      (limitRowWindowCorrespondence hrows.limitRow φ R
        (hrows.rowSlabCorrespondenceToLimitRow htime C) M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow hrows.limitRow φ R M b)),
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ G : LimitRowGlueMapsCore hrows.limitRow φ R (hrows.rowSlabCorrespondenceToLimitRow htime C)
    M b hI hIn hcompat hR κ,
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) (MetricFlow.SliceManifold R.flow (-a) 4),
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (φ (κ i))).data.S.base.metric
          (t (φ (κ i))) (G.sliceChart a i) c)
        (limitMetricCoord (MetricFlow.SliceManifold.metric R.flow (-a) 4) c)

variable (E) in
/-- **Child (limit potential, potential and test convergence on the slice).** In the situation
of `RowSliceGlueMetricStatement`, for every gluing core `G` along every subsequence `κ`, there is
a smooth potential `f∞` on `ℛ_{-a}` such that the row potentials at `tᵢ` composed with the
slices of the maps at `-a` converge to `f∞` in `C^∞` on compacta of every chart, and the row
conjugate measures at `tᵢ`, pulled back by the slices on their domains, converge on compactly
supported tests to `(4π a)^{-2} e^{-f∞} dg^∞_{-a}`.

Why it is true (Bamler II Theorem 9.31(a), (f), l.5430; Bamler III l.4552–4561): `ℛ_{-a} ⊆ ℛ*`
(`Cor_RRstar_RR`, l.5264). Put `f∞ := -log((4π a)^2 v^∞)` on `ℛ_{-a}`, with `v^∞ > 0` the
smooth density of `ν^∞_{-a}` (`limitRowStarDensity`; positive by the strong maximum principle
for `□* v^∞ = 0`). By `density_joint`, `v_i ∘ ψ_i → v^∞` in `C^∞` on space-time compacta of
`ℛ*`; with `time_vector`, static `g^∞` (the rows are almost static) and `tᵢ → -a`, the kernels
`K_i(p_i, 0; ψ_i(·, -a), tᵢ)` converge to `v^∞(·, -a)` in `C^∞_loc`, and
`kernelPotential = -log K - 2 log(4π(0 - tᵢ))` converges to `f∞` since `-tᵢ → a`. For a test
`h` with compact support in `ℛ_{-a}`, eventually inside the slice domains, the pulled back
measure is `(v_i ∘ ψ_i) · ψ_i^* dg_i(tᵢ)`, and with the slice metric convergence its integral
against `h` tends to `∫ h v^∞ dg^∞_{-a} = ∫ h (4πa)^{-2} e^{-f∞} dg^∞_{-a}`. -/
def RowSliceGluePotentialStatement (k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E Δ →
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
      (limitRowWindowCorrespondence hrows.limitRow φ R
        (hrows.rowSlabCorrespondenceToLimitRow htime C) M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow hrows.limitRow φ R M b)),
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ G : LimitRowGlueMapsCore hrows.limitRow φ R (hrows.rowSlabCorrespondenceToLimitRow htime C)
    M b hI hIn hcompat hR κ,
  letI : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) 4) :=
    sliceManifold_sigmaCompactSpace hR (-a) 4
  ∃ potential : MetricFlow.SliceManifold R.flow (-a) 4 → ℝ,
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ potential ∧
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) (MetricFlow.SliceManifold R.flow (-a) 4),
      MapCInfConvergenceOnCompacts c.target
        (fun i z => kernelPotential (X (φ (κ i))).data.S.base.metric
          (X (φ (κ i))).kernel (t (φ (κ i))) (X (φ (κ i))).time
          (X (φ (κ i))).data.basepoint (G.sliceChart a i (c.symm z)))
        (fun z => potential (c.symm z))) ∧
    ∀ h : CompactlySupportedContinuousMap (MetricFlow.SliceManifold R.flow (-a) 4) ℝ,
      0 ≤ h → (∀ x, h x ≤ 1) →
      letI : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) 4) := borel _
      Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
        ((conjugateKernelMeasure (X (φ (κ i))).data.S.base.metric
          (X (φ (κ i))).kernel (X (φ (κ i))).time
          (X (φ (κ i))).data.basepoint (t (φ (κ i)))).comap
            ((G.sliceDomain a i).domRestrict (G.sliceChart a i))))) atTop
        (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 4)
          (MetricFlow.SliceManifold R.flow (-a) 4)
          (MetricFlow.SliceManifold.metric R.flow (-a) 4)).withDensity
          fun x => ENNReal.ofReal ((4 * Real.pi * a)⁻¹ ^ 2 * Real.exp (-potential x)))))

/-! ## Slice points lie in `ℛ*` -/

/-- **Every point of a slice manifold at a window time lies in `ℛ*`** (`ℛ ⊆ ℛ*`,
`limitRowRegularStar`). -/
theorem sliceManifoldInclusion_mem_limitRowStar [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {b : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M b) (limitRowWindowCorrespondence Z φ R C M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M b)) {s : ℝ} (hs : s ∈ Ioo b 0)
    {n : ℕ} (z : MetricFlow.SliceManifold R.flow s n) :
    sliceManifoldInclusion R.flow s n z ∈ limitRowStar Z φ R C M b hI hIn hcompat := by
  have hpt : ((sliceManifoldInclusion R.flow s n z).time : ℝ) = s :=
    MetricFlow.SliceManifold.time_val z
  have hsw : ((sliceManifoldInclusion R.flow s n z).time : ℝ) ∈ Ioo b 0 := by
    rw [hpt]
    exact hs
  exact ⟨hsw, limitRowRegularStar E Y Z hlim φ R C hZ b M hS hI hIn hcompat
    (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M b _ hsw _ (z : R.flow.regularPart).2)⟩

/-! ## The parent -/

/-- **Convergence on the regular slice manifold over its three children.** -/
theorem rowSliceRegularConvergence_of_children {k Δ : ℕ}
    (hcore : LimitRowGlueMapsCoreTendstoStatement.{u} E)
    (hmetric : RowSliceGlueMetricStatement.{u} E k Δ)
    (hpot : RowSliceGluePotentialStatement.{u} E k Δ) :
    RowSliceRegularConvergenceStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha hA
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have hZ := hrows.isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.limitRow_tolerance_tendsto htime
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨ns, hns, G, hpt⟩ := hcore A hrows.limitRow hlim φ R _ hZ (-a - 1) N hlt hS hI hIn
    hcompat id strictMono_id
  have hκ : StrictMono (id ∘ ns) := strictMono_id.comp hns
  obtain ⟨f, hf, hfconv, htests⟩ := hpot hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb
    hR0 C hCc hCs hconv t hage a ha hA (-a - 1) N (by linarith) hlt hS hI hIn hcompat
    (id ∘ ns) hκ G
  have hs : -a ∈ Ioo (-a - 1) 0 := ⟨by linarith, by linarith⟩
  have hmem : ∀ z : MetricFlow.SliceManifold R.flow (-a) 4,
      sliceManifoldInclusion R.flow (-a) 4 z ∈
        limitRowStar hrows.limitRow φ R (hrows.rowSlabCorrespondenceToLimitRow htime C) N
          (-a - 1) hI hIn hcompat :=
    sliceManifoldInclusion_mem_limitRowStar hlim hZ hS hI hIn hcompat hs
  have hcont := (isEmbedding_sliceManifoldInclusion R.flow (-a) 4).continuous
  have hopen : ∀ i, IsOpen (G.sliceDomain a i) := fun i => (G.domain_open i).preimage hcont
  have hsmooth : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (G.sliceChart a i) (G.sliceDomain a i) := by
    intro i z hz
    have hta := z.mem_openTimes_regularChartAt
    have hn := z.dim_regularChartAt
    have hU : IsOpen (z.regularChartAt.toSliceManifold hta hn ⁻¹' G.sliceDomain a i) :=
      (hopen i).preimage (z.regularChartAt.continuous_toSliceManifold hta hn)
    have hpz : z.pointAt ∈ z.regularChartAt.toSliceManifold hta hn ⁻¹' G.sliceDomain a i := by
      rw [mem_preimage, MetricFlow.SliceManifold.toSliceManifold_pointAt]
      exact hz
    have h2 : ContMDiffAt (𝓡 z.regularChartAt.dim) 𝓘(ℝ, E) ∞
        (G.sliceChart a i ∘ z.regularChartAt.toSliceManifold hta hn) z.pointAt :=
      ((G.slice_smooth z.regularChartAt i (-a) hta.1).mono fun _ hy => hy).contMDiffAt
        (hU.mem_nhds hpz)
    have h3 := MetricFlow.SliceManifold.contMDiffAt_of_comp_toSliceManifold _ hta hn h2
    rw [MetricFlow.SliceManifold.toSliceManifold_pointAt] at h3
    exact h3.contMDiffWithinAt
  have hinj : ∀ i, Function.Injective ((G.sliceDomain a i).domRestrict (G.sliceChart a i)) := by
    rintro i ⟨z, hz⟩ ⟨w, hw⟩ h
    have he := G.injOn i _ hz _ hw
      ((MetricFlow.SliceManifold.time_val z).trans (MetricFlow.SliceManifold.time_val w).symm) h
    exact Subtype.ext ((isEmbedding_sliceManifoldInclusion R.flow (-a) 4).injective he)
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
  have _ : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) 4) :=
    sliceManifold_sigmaCompactSpace hR (-a) 4
  exact ⟨{
    κ := id ∘ ns
    strictMono := hκ
    potential := f
    potential_smooth := hf
    domain := G.sliceDomain a
    domain_open := hopen
    exhausts := fun K hK => by
      have hK' := hK.image hcont
      filter_upwards [G.exhausts _ hK' (by rintro _ ⟨z, -, rfl⟩; exact hmem z)] with i hi
      exact fun z hz => hi ⟨z, hz, rfl⟩
    chart := G.sliceChart a
    chart_smooth := hsmooth
    chart_embedding := fun i => by
      let _ : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) 4) := borel _
      have _ : BorelSpace (MetricFlow.SliceManifold R.flow (-a) 4) := ⟨rfl⟩
      have _ : SigmaCompactSpace (G.sliceDomain a i) :=
        MetricFlow.SliceManifold.sigmaCompactSpace_opens (by rw [hR]; exact ordConnected_Iic)
          (by rw [hR]; exact ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩)
          ⟨_, hopen i⟩
      exact measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
        (hsmooth i).continuousOn.domRestrict (hinj i)
    metric_converges := hmetric hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc
      hCs hconv t hage a ha hA (-a - 1) N (by linarith) hlt hS hI hIn hcompat (id ∘ ns) hκ G
    potential_converges := hfconv
    tests := htests
    chart_tendsto := fun z => (hrows.rowPointsConvergeWithin_iff_limitRow htime C (id ∘ ns) _ _
      _).2 (hpt _ (hmem z) _ (by
        rw [show ((sliceManifoldInclusion R.flow (-a) 4 z).time : ℝ) = -a from
          MetricFlow.SliceManifold.time_val z]
        exact htend.comp (hφ.comp hκ).tendsto_atTop) hslab) }⟩

/-- **The regular core over the three glue children**: `rowSliceRegularCore_of_children` with
its child `RowSliceRegularConvergenceStatement` proved by
`rowSliceRegularConvergence_of_children`. -/
theorem rowSliceRegularCore_of_glueChildren {k Δ : ℕ}
    (hcore : LimitRowGlueMapsCoreTendstoStatement.{u} E)
    (hmetric : RowSliceGlueMetricStatement.{u} E k Δ)
    (hpot : RowSliceGluePotentialStatement.{u} E k Δ) :
    RowSliceRegularCoreStatement.{u} E k Δ :=
  rowSliceRegularCore_of_children (rowSliceRegularConvergence_of_children hcore hmetric hpot)

end RicciFlow.Bamler.Structure
