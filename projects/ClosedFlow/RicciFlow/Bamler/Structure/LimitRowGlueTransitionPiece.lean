/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenter
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionTime
import RicciFlow.Bamler.Structure.Thm1560RowGramSmoothProof

/-! # Transitions of a local atlas: the Gram metrics and the transition maps

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps of Theorem 9.21 (journal labels: (a) metric
convergence, (b) time vector, Claim 9.21.1 closeness on overlaps).

Over a local atlas `A` (`LimitRowGlueLocalAtlas`, `LimitRowGlueCoreLocal.lean`):

* **Gram metrics, proved.** In a regular chart `c` and a chart `c'` of its carrier, the
  pulled-back row metrics `G_k(σ, z) = ((ψ^α_k)^* g_k(T_k + σ))_{ij}(z)` (`lrstGram`, the Gram
  matrix of `lrstRowMetricCoord` in the model basis) are, for large `k`, smooth at every point of
  a compact set of chart coordinates over `W_α` (`lrgt_gram_eventually_contDiffAt`); the chart
  Gram matrix `G_∞(σ, z) = (g^∞_σ)_{ij}(z)` (`lrstChartGram`) is smooth on the chart region
  (`lrgt_chartGram_contDiffOn`); and `G_k → G_∞` in `C^∞` on compacta of the chart region over
  `W_α` (`lrgt_gram_tendsto`, from the atlas field `joint_metric`, Theorem 9.21(a)).
* **Transition maps, a child.** `LimitRowGlueTransitionMaps A α β` records maps
  `τ^{αβ}_k = (ψ^α_k)⁻¹ ∘ ψ^β_k` of `X^∞`, time-preserving, with `ψ^α_k ∘ τ^{αβ}_k = ψ^β_k` on
  compacta of `W_α ∩ W_β` for large `k` (values in a fixed compact subset of `W_α`),
  `τ^{αβ}_k → id` locally uniformly, and, read through every regular chart (`lrgcRead`),
  eventually smooth and `C^∞`-convergent to the identity, jointly at interior chart times and on
  every slice. `LimitRowGlueTransitionMapsStatement E` asserts such maps exist; see its
  docstring for why it is true.

The format is the Euclidean-chart input of the parametrised centre of mass: coordinate metric
families `G_k : ℝ × U → (Fin n → Fin n → ℝ)` and point maps `ℝ × U → U` in coordinates, with
`C^∞` convergence on compacta (`MapCInfConvergenceOnCompacts`). The slice metrics in the same
coordinates are the atlas field `slice_metric` (bilinear reads on slices).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Gram matrices in chart coordinates -/

/-- The Gram matrix `(σ, z) ↦ g(T + σ)(dΨ_σ eᵢ, dΨ_σ eⱼ)(Ψ_σ z)` of the row metrics along a
space-time map `ψ`, in the model basis `eᵢ` (`chartModelBasis`) of a chart `c'` of a regular
chart `c`. -/
def lrstGram {I : Set ℝ} {F : MetricFlow.{u} I} {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (T : ℝ) (ψ : F.SpaceTime → M)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) →
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
  fun q i j => lrstRowMetricCoord g T ψ c c'
    (q.1, q.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i,
      chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) j)

/-- The Gram matrix `(σ, z) ↦ g'_σ(dc'⁻¹ eᵢ, dc'⁻¹ eⱼ)(c'⁻¹ z)` of the metrics of a regular
chart, in the model basis. -/
def lrstChartGram {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) →
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
  fun q i j => lrstChartMetricCoord c c'
    (q.1, q.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i,
      chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) j)

/-- The chart metric read is smooth at every point with interior chart time and chart
coordinate in the chart target (the chart flow is smooth on a slab around the time). -/
theorem lrgt_contDiffAt_chartMetricCoord {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)}
    (h1 : x.1 ∈ interior c.times) (h2 : x.2.1 ∈ c'.target) :
    ContDiffAt ℝ ∞ (lrstChartMetricCoord c c') x := by
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x.1 h1
  have hsub : Icc (x.1 - δ / 2) (x.1 + δ / 2) ⊆ c.times := fun t ht =>
    interior_subset (hball (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have hSol := c.isRicciFlowOn.isSolutionOn_closed (by linarith) hsub
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2)
      (Ioo (x.1 - δ / 2) (x.1 + δ / 2) ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  have hPat := hP.contDiffAt ((isOpen_Ioo.prod c'.open_target).mem_nhds
    (⟨⟨show x.1 - δ / 2 < x.1 by linarith, show x.1 < x.1 + δ / 2 by linarith⟩, h2⟩ :
      (x.1, x.2.1) ∈ Ioo (x.1 - δ / 2) (x.1 + δ / 2) ×ˢ c'.target))
  exact ((hPat.comp x (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    ).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt

/-- The chart Gram matrix is smooth on the chart region over any set. -/
theorem lrgt_chartGram_contDiffOn {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (S : Set F.SpaceTime) :
    ContDiffOn ℝ ∞ (lrstChartGram c c') (lrstChartRegion₀ c c' S) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  exact (lrgt_contDiffAt_chartMetricCoord c hc'
    (x := (q.1, q.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i,
      chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) j)) hq.1 hq.2.1).comp q
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt

/-! ## The row Gram matrices over an atlas member -/

section Atlas

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **Setup for the Gram matrices.** A compact set `Q` of chart coordinates over `W_α` has a
compact neighbourhood `L` in the chart region over `W_α`, and for large `k` the bilinear row
read of `ψ^α_k` is smooth on the open set of `(σ, z, v, w)` with `(σ, z) ∈ interior L`. -/
theorem lrgt_gram_setup (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) (hκ : StrictMono κ)
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQU : Q ⊆ lrstChartRegion₀ c c' (A.dom α)) :
    ∃ L : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact L ∧ Q ⊆ interior L ∧
      L ⊆ lrstChartRegion₀ c c' (A.dom α) ∧ ∀ᶠ k in atTop,
        ContDiffOn ℝ ∞ (lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T
          (A.map α k) c c')
          ((fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
            EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' interior L) := by
  obtain ⟨L, hLc, hQL, hLU⟩ :=
    exists_compact_between hQ (isOpen_lrstChartRegion₀ c c' (A.dom_open α)) hQU
  refine ⟨L, hLc, hQL, hLU, ?_⟩
  rcases isEmpty_or_nonempty R.flow.SpaceTime with hE | ⟨⟨d⟩⟩
  · refine Eventually.of_forall fun k x hx => ?_
    have hx' : (x.1, x.2.1) ∈ interior L := hx
    obtain ⟨h1, -, -⟩ := hLU (interior_subset hx')
    exact hE.elim (c.toSpaceTime (c'.symm x.2.1, ⟨x.1, interior_subset h1⟩))
  set K := lrstRead (fun x : R.flow.SpaceTime => x) d c c' '' L with hK
  have hKc : IsCompact K := hLc.image_of_continuousOn
    ((continuousOn_lrstRead_id c c' d).mono fun q hq =>
      ⟨interior_subset (hLU hq).1, (hLU hq).2.1⟩)
  have hKsub : K ⊆ A.dom α := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d _ q).1 (hLU hq)).2.2
  have hLK : L ⊆ lrstChartRegion₀ c c' K := fun q hq =>
    (mem_lrstChartRegion₀_iff c c' d _ q).2 ⟨(hLU hq).1, (hLU hq).2.1, ⟨q, hq, rfl⟩⟩
  filter_upwards [A.eventually_joint_smooth α K hKc hKsub,
    lrgt_eventually_shiftStart_lt hlt hκ] with k hJ hk
  set Zk := Z (φ (κ k)) with hZk
  intro x hx
  have hx' : (x.1, x.2.1) ∈ interior L := hx
  have hxL : (x.1, x.2.1) ∈ L := interior_subset hx'
  obtain ⟨hq1, -, hq3⟩ := hLU hxL
  have hσ : x.1 ∈ Ioo a 0 := by
    obtain ⟨hsw, -⟩ := A.dom_subset α (hq3 (interior_subset hq1))
    simpa only [RegularChart.toSpaceTime_time] using hsw
  have hF := (hJ c c' hc' _ (hLK hxL)).contMDiffAt
    (mem_of_superset (isOpen_interior.mem_nhds hx') (interior_subset.trans hLK))
  rw [LimitRow.shiftStart_eq] at hk
  have htime : Zk.T + (x.1, x.2.1).1 ∈ Ioo (splittingStart Zk.T Zk.tolerance 1) Zk.T :=
    ⟨by simp only; linarith [hσ.1], by simp only; linarith [hσ.2]⟩
  have hB := contDiffAt_pullbackMetricCoefficients_partial Zk.isSolutionOn.smoothMetric
    isOpen_Ioo Zk.regularSlab Zk.T hF htime
  have hcomp := ((hB.comp x (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    ).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hev : ∀ᶠ y : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) in 𝓝 x, y.1 ∈ interior c.times :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq1)
  filter_upwards [hev] with y hy
  have hy' : y.1 ∈ c.times := interior_subset hy
  simp only [lrstRowMetricCoord, hy', ↓reduceDIte, Function.comp_apply,
    pullbackMetricCoefficients_apply, lrstRead_slice_eq _ _ c c' hy']
  rfl

/-- **The row Gram matrices are eventually smooth on compacta** of the chart region over
`W_α`. -/
theorem lrgt_gram_eventually_contDiffAt (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hκ : StrictMono κ) (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α : A.ι) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQU : Q ⊆ lrstChartRegion₀ c c' (A.dom α)) :
    ∀ᶠ k in atTop, ∀ q ∈ Q, ContDiffAt ℝ ∞
      (lrstGram (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c') q := by
  obtain ⟨L, -, hQL, -, hev⟩ := lrgt_gram_setup hlt hκ A α c hc' hQ hQU
  have hOo : IsOpen ((fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' interior L) :=
    isOpen_interior.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  filter_upwards [hev] with k hk q hq
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  have hm : ((q.1, q.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i,
      chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) j) :
      ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈
      (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' interior L := hQL hq
  exact (hk.contDiffAt (hOo.mem_nhds hm)).comp q
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt

/-- **`(ψ^α_k)^* g_k(T_k + σ) → g^∞_σ` as Gram matrices**, in `C^∞` on compacta of the chart
region over `W_α` (Theorem 9.21(a) through the atlas field `joint_metric`). -/
theorem lrgt_gram_tendsto (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) (hκ : StrictMono κ)
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) :
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α))
      (fun k => lrstGram (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c')
      (lrstChartGram c c') := by
  intro Q hQ hQU p
  obtain ⟨L, -, hQL, hLU, hev⟩ := lrgt_gram_setup hlt hκ A α c hc' hQ hQU
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hpre : ∀ x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim), x ∈ (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹'
          interior L → (x.1, x.2.1) ∈ lrstChartRegion₀ c c' (A.dom α) := fun x hx => by
    have hx' : (x.1, x.2.1) ∈ interior L := hx
    exact hLU (interior_subset hx')
  have hF₀O : ContDiffOn ℝ ∞ (lrstChartMetricCoord c c')
      ((fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' interior L) := fun x hx =>
    (lrgt_contDiffAt_chartMetricCoord c hc' (hpre x hx).1 (hpre x hx).2.1).contDiffWithinAt
  have hG := mapCInfConvergence_gram_of_reads (V := EuclideanSpace ℝ (Fin c.dim))
    (F := fun n => lrstRowMetricCoord (Z (φ (κ (n + N)))).S.base.metric
      (Z (φ (κ (n + N)))).T (A.map α (n + N)) c c')
    (F₀ := lrstChartMetricCoord c c') isOpen_interior
    (fun n => hN (n + N) (Nat.le_add_left N n)) hF₀O
    (fun S hSc hSO p => (A.joint_metric α c c' hc' S hSc
      (fun x hx => hpre x (hSO hx)) p).comp_subseq
        (φ := fun n => n + N) (fun x y h => Nat.add_lt_add_right h N)) Q hQ hQL p
  intro ε hε
  obtain ⟨k0, hk0⟩ := hG ε hε
  refine ⟨k0 + N, fun k hk r hr x hx => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + N := ⟨k - N, by omega⟩
  exact hk0 n (by omega) r hr x hx

end Atlas

/-! ## The transition maps (child) -/

/-- **Transition maps of a local atlas** `τ^{αβ}_k = (ψ^α_k)⁻¹ ∘ ψ^β_k`, as self-maps of `X^∞`
(Bamler II, Theorem 9.31 / journal 9.21, gluing step). Fields:

* `map_time`: `τ^{αβ}_k` preserves time (the maps of Theorem 9.21 are time-preserving);
* `map_eq`: on a compact `K ⊆ W_α ∩ W_β`, for large `k`, `τ^{αβ}_k` takes values in a fixed
  compact `K' ⊆ W_α` and `ψ^α_k ∘ τ^{αβ}_k = ψ^β_k` (Claim 9.21.1 closeness, `close`, and the
  local diffeomorphism property from Theorem 9.21(a));
* `tendsto`: `τ^{αβ}_k → id` locally uniformly on `W_α ∩ W_β` (Claim 9.21.1);
* `joint_smooth`, `joint`: the chart reads `lrgcRead τ^{αβ}_k` are eventually smooth near
  compacta of the chart region over `W_α ∩ W_β` and tend to `Prod.snd` in `C^∞` there
  (Theorem 9.21(a), (b): isometries between `C^∞`-convergent metrics, `C⁰`-close to the identity,
  with `ψ^* ∂_t → ∂_t`);
* `slice_smooth`, `slice`: the same on every time slice of the chart, at every chart time
  (Theorem 9.21(a) slicewise).

A statement shape, not a hypothesis. -/
structure LimitRowGlueTransitionMaps [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α β : A.ι) where
  /-- The transition maps `τ^{αβ}_k` of `X^∞`. -/
  map : ℕ → R.flow.SpaceTime → R.flow.SpaceTime
  /-- `τ^{αβ}_k` preserves time. -/
  map_time : ∀ k x, ((map k x).time : ℝ) = x.time
  /-- On a compact `K ⊆ W_α ∩ W_β`, for large `k`, `τ^{αβ}_k` maps `K` into a fixed compact
  `K' ⊆ W_α` and `ψ^α_k ∘ τ^{αβ}_k = ψ^β_k`. -/
  map_eq : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α ∩ A.dom β →
    ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧ K' ⊆ A.dom α ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      map k x ∈ K' ∧ A.map α k (map k x) = A.map β k x
  /-- `τ^{αβ}_k → id` locally uniformly on `W_α ∩ W_β`. -/
  tendsto : ∀ x ∈ A.dom α ∩ A.dom β, ∀ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ N',
    map k y ∈ N
  /-- For large `k`, the chart reads of `τ^{αβ}_k` are smooth at each point of a compact set of
  chart coordinates over `W_α ∩ W_β`. -/
  joint_smooth : ∀ (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact Q →
      Q ⊆ lrstChartRegion₀ c c' (A.dom α ∩ A.dom β) →
      ∀ᶠ k in atTop, ∀ q ∈ Q, ContDiffAt ℝ ∞ (lrgcRead (map k) c c') q
  /-- The chart reads of `τ^{αβ}_k` tend to the spatial coordinate in `C^∞` on compacta of
  chart coordinates over `W_α ∩ W_β`. -/
  joint : ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α ∩ A.dom β))
      (fun k => lrgcRead (map k) c c') Prod.snd
  /-- For large `k`, the slice reads of `τ^{αβ}_k` are smooth at each point of a compact set of
  slice coordinates over `W_α ∩ W_β`, at every chart time. -/
  slice_smooth : ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ Q : Set (EuclideanSpace ℝ (Fin c.dim)), IsCompact Q → Q ⊆ c'.target →
      (∀ z ∈ Q, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α ∩ A.dom β) →
      ∀ᶠ k in atTop, ∀ z ∈ Q, ContDiffAt ℝ ∞ (fun w => lrgcRead (map k) c c' (s, w)) z
  /-- The slice reads of `τ^{αβ}_k` tend to the identity in `C^∞` on compacta of slice
  coordinates over `W_α ∩ W_β`, at every chart time. -/
  slice : ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts
      {z | z ∈ c'.target ∧ c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α ∩ A.dom β}
      (fun k w => lrgcRead (map k) c c' (s, w)) (fun w => w)

variable (E) in
/-- **Child (transition maps).** In the situation of the core, over every local atlas along a
subsequence `κ`, every pair `α, β` of members has transition maps.

*Why true* (Bamler II, Theorem 9.31 / journal 9.21 and Claim 9.21.1; Hamilton 1995, §4). For a
compact `K ⊆ W_α ∩ W_β` and large `k`: the charts through `ℛ*` have dimension `dim E`
(`limitRowStarDim`), and `(ψ^α_k)^* g_k(T_k + t) → g^∞_t` in `C^∞` (`slice_metric`,
`joint_metric`), so the slices of `ψ^α_k` are local diffeomorphisms which are almost isometric on
a fixed compact neighbourhood `K'` of `K` in `W_α` (locally compact, being open in the regular
part) and injective there (`eventually_injOn`); by the quantitative inverse function theorem
their images contain `g_k`-balls of a fixed radius about `ψ^α_k(K)`. By `close`,
`ψ^β_k(x)` lies in such a ball about `ψ^α_k(x)`, so `τ^{αβ}_k(x)`, the unique preimage in `K'`
at time `t(x)`, is defined, and `d(τ^{αβ}_k x, x) → 0` uniformly on `K`. Jointly, the map
`(σ, y) ↦ (σ, Ψ^α_k(σ, y))` is a local diffeomorphism (`eventually_joint_smooth`), so the chart
reads of `τ^{αβ}_k` are smooth. They are isometries between `(ψ^β_k)^* g_k` and `(ψ^α_k)^* g_k`,
both `C^∞`-convergent to `g^∞`, so Arzelà–Ascoli and the `C⁰` limit `id` give `C^∞` convergence to
the identity on slices; in time, the mixed coefficients of both maps tend to `0`
(`time_vector`), which forces `∂_σ τ^{αβ}_k → 0` with all derivatives. Off `K'` the maps are
chosen as the identity. -/
def LimitRowGlueTransitionMapsStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ α β, Nonempty (LimitRowGlueTransitionMaps A α β)

end RicciFlow.Bamler.Structure
