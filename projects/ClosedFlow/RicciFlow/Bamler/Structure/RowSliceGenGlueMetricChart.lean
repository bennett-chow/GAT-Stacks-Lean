/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenRegularConvergenceGlue

/-! # The slice metric child, dimension `n`, over its regular-chart form

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

Import-clean dimension-`n` port of `RowSliceGlueMetricChart.lean` (not imported), for the glued
maps `LimitRowSpacetimeMapsAlong'` and the correspondence `pkbCorrespondence`.

`rowSliceGlueMetricGen_of_regularChart` proves the frozen `RowSliceGlueMetricStatementGen E n k Δ`
(`RowSliceGenRegularConvergenceGlue.lean`) over one named child,
`RowSliceGlueMetricRegularChartStatementGen E n k Δ`: the same convergence, read in a chart `c'`
of the carrier of a regular chart `φ` of dimension `n` with `-a` relatively interior to its
times, through the slice `y ↦ ψᵢ(φ(y, -a))` of the maps, to the chart metric `g'_{φ,-a}`.

*Proved here (chart transport).* Every atlas chart of `ℛ_{-a}` is `c = L ∘ c₀ ∘ ι_φ⁻¹` for a
regular chart `φ`, a chart `c₀` of its carrier and the dimension cast `L`
(`SliceManifold.euclideanCast`, a linear isometry). On the open target of `c`,
`c⁻¹ = ι_φ ∘ c₀⁻¹ ∘ L⁻¹`; the slice chart of the maps composed with `ι_φ` is
`y ↦ ψᵢ(φ(y, -a))`, and `ι_φ^* g^∞_{-a} = g'_{φ,-a}` (`inner_sliceMetric_toSliceManifold`). Both
coordinate expressions are those of the child precomposed with the linear isometry
`(σ, z, v, w) ↦ (σ, L⁻¹ z, L⁻¹ v, L⁻¹ w)`, which preserves the unit balls and the norms of all
iterated derivatives (`LinearIsometryEquiv.norm_iteratedFDeriv_comp_right`).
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

/-! ## Two tools -/

section Tools

variable {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **`C^p` convergence under precomposition with a linear isometry.** -/
theorem MapCPConvergenceOn.comp_linearIsometryEquivGen (L : V ≃ₗᵢ[ℝ] W) {K : Set V} {p : ℕ}
    {Φ : ℕ → W → G} {Φinf : W → G} (h : MapCPConvergenceOn (L '' K) p Φ Φinf) :
    MapCPConvergenceOn K p (fun k x => Φ k (L x)) (fun x => Φinf (L x)) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have h1 := hk0 k hk r hr (L x) ⟨x, hx, rfl⟩
  simp only [mapDerivNorm] at h1 ⊢
  have he : (fun y => Φ k (L y) - Φinf (L y)) = (fun y => Φ k y - Φinf y) ∘ L := rfl
  rw [he, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact h1

/-- The linear isometry `(σ, z, v, w) ↦ (σ, L z, L v, L w)`. -/
def coordIsoGen (L : V ≃ₗᵢ[ℝ] W) : ℝ × V × V × V ≃ₗᵢ[ℝ] ℝ × W × W × W where
  toLinearEquiv := (LinearEquiv.refl ℝ ℝ).prodCongr
    (L.toLinearEquiv.prodCongr (L.toLinearEquiv.prodCongr L.toLinearEquiv))
  norm_map' q := by
    simp [Prod.norm_def, LinearEquiv.prodCongr_apply]

@[simp] theorem coordIsoGen_apply (L : V ≃ₗᵢ[ℝ] W) (q : ℝ × V × V × V) :
    coordIsoGen L q = (q.1, L q.2.1, L q.2.2.1, L q.2.2.2) :=
  rfl

/-- The `mfderiv` of a linear isometry between normed spaces is itself. -/
theorem mfderiv_linearIsometryEquivGen_apply (L : V ≃ₗᵢ[ℝ] W) (x v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) L x v = L v := by
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

theorem mdifferentiableAt_linearIsometryEquivGen (L : V ≃ₗᵢ[ℝ] W) (x : V) :
    MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, W) L x :=
  (L.contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero

/-- `mfderiv` of a precomposition with a linear isometry. -/
theorem mfderiv_comp_linearIsometryEquivGen_apply {E'' H' N : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H'] {J : ModelWithCorners ℝ E'' H'}
    [TopologicalSpace N] [ChartedSpace H' N] (L : V ≃ₗᵢ[ℝ] W) (f : W → N) (x v : V) :
    mfderiv 𝓘(ℝ, V) J (f ∘ L) x v = mfderiv 𝓘(ℝ, W) J f (L x) (L v) := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, W) J f (L x)
  · rw [mfderiv_comp (x := x) hf (mdifferentiableAt_linearIsometryEquivGen L x)]
    exact congrArg (mfderiv 𝓘(ℝ, W) J f (L x)) (mfderiv_linearIsometryEquivGen_apply L x v)
  · have hfL : ¬ MDifferentiableAt 𝓘(ℝ, V) J (f ∘ L) x := by
      intro h
      apply hf
      have h' : MDifferentiableAt 𝓘(ℝ, V) J (f ∘ L) (L.symm (L x)) := by
        rwa [L.symm_apply_apply]
      have h2 := h'.comp (L x) (mdifferentiableAt_linearIsometryEquivGen L.symm (L x))
      have he : (f ∘ L) ∘ L.symm = f := by
        funext y
        simp
      rwa [he] at h2
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hfL]
    rfl

/-- Moving the base point of a Riemannian inner product along an equality. -/
theorem inner_congr_pointGen {H M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ V H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {x y : M} (h : x = y) (u v : V) :
    g.inner x u v = g.inner y u v := by
  subst h
  rfl

end Tools

/-! ## Slice charts as regular-chart charts -/

section SliceCharts

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- **The inverse of a slice chart** on its target: `c⁻¹ = ι_φ ∘ c₀⁻¹ ∘ L⁻¹`. -/
theorem sliceManifoldChart_symm_eqGen (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a : φ.Carrier) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (φ.sliceManifoldChart ht hn a).target) :
    (SliceManifold.euclideanCast hn).symm z ∈
        (chartAt (EuclideanSpace ℝ (Fin φ.dim)) a).target ∧
      (φ.sliceManifoldChart ht hn a).symm z = φ.toSliceManifold ht hn
        ((chartAt (EuclideanSpace ℝ (Fin φ.dim)) a).symm
          ((SliceManifold.euclideanCast hn).symm z)) := by
  have : Nonempty φ.Carrier := ⟨a⟩
  simp only [RegularChart.sliceManifoldChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, mem_inter_iff, mem_preimage] at hz
  refine ⟨hz.1.2, ?_⟩
  simp only [RegularChart.sliceManifoldChart, OpenPartialHomeomorph.coe_trans_symm,
    OpenPartialHomeomorph.symm_symm, Function.comp_apply]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {N : Type*}
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]

/-- **The row coordinate expression in a slice chart** is that of the regular chart,
precomposed with the dimension cast. -/
theorem rowMetricCoord_sliceManifoldChartGen (φ : F.RegularChart)
    (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E') N) (s : ℝ) (f : SliceManifold F t n → N)
    {q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : q.2.1 ∈ (φ.sliceManifoldChart ht hn a).target) :
    rowMetricCoord g s f (φ.sliceManifoldChart ht hn a) q =
      rowMetricCoord g s (f ∘ φ.toSliceManifold ht hn) (chartAt (EuclideanSpace ℝ (Fin φ.dim)) a)
        (coordIsoGen (SliceManifold.euclideanCast hn).symm q) := by
  set c := φ.sliceManifoldChart ht hn a
  set c₀ := chartAt (EuclideanSpace ℝ (Fin φ.dim)) a
  set L := (SliceManifold.euclideanCast hn).symm
  have hev : f ∘ c.symm =ᶠ[𝓝 q.2.1] ((f ∘ φ.toSliceManifold ht hn) ∘ c₀.symm) ∘ L := by
    filter_upwards [c.open_target.mem_nhds hq] with w hw
    simp only [Function.comp_apply]
    rw [(sliceManifoldChart_symm_eqGen φ ht hn a hw).2]
  have hd : ∀ v : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) 𝓘(ℝ, E') (f ∘ c.symm) q.2.1 v =
      mfderiv (𝓡 φ.dim) 𝓘(ℝ, E') ((f ∘ φ.toSliceManifold ht hn) ∘ c₀.symm) (L q.2.1) (L v) := by
    intro v
    rw [hev.mfderiv_eq]
    exact mfderiv_comp_linearIsometryEquivGen_apply L
      (f := (f ∘ φ.toSliceManifold ht hn) ∘ c₀.symm) q.2.1 v
  have hpt : f (c.symm q.2.1) = (f ∘ φ.toSliceManifold ht hn) (c₀.symm (L q.2.1)) := by
    simp only [Function.comp_apply]
    rw [(sliceManifoldChart_symm_eqGen φ ht hn a hq).2]
  simp only [rowMetricCoord, coordIsoGen_apply]
  exact (inner_congr_pointGen (g (s + q.1)) hpt _ _).trans (congrArg₂
    (fun u v : E' => (g (s + q.1)).inner ((f ∘ φ.toSliceManifold ht hn) (c₀.symm (L q.2.1))) u v)
    (hd q.2.2.1) (hd q.2.2.2))

/-- **The slice metric in a slice chart** is the chart metric of the regular chart, precomposed
with the dimension cast. -/
theorem limitMetricCoord_sliceManifoldChartGen (φ : F.RegularChart)
    (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier)
    {q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : q.2.1 ∈ (φ.sliceManifoldChart ht hn a).target) :
    limitMetricCoord (SliceManifold.metric F t n) (φ.sliceManifoldChart ht hn a) q =
      limitMetricCoord (φ.metric t) (chartAt (EuclideanSpace ℝ (Fin φ.dim)) a)
        (coordIsoGen (SliceManifold.euclideanCast hn).symm q) := by
  set c := φ.sliceManifoldChart ht hn a
  set c₀ := chartAt (EuclideanSpace ℝ (Fin φ.dim)) a
  set L := (SliceManifold.euclideanCast hn).symm
  obtain ⟨hLz, hsymm⟩ := sliceManifoldChart_symm_eqGen φ ht hn a hq
  have hev : c.symm =ᶠ[𝓝 q.2.1] φ.toSliceManifold ht hn ∘ (c₀.symm ∘ L) := by
    filter_upwards [c.open_target.mem_nhds hq] with w hw
    exact (sliceManifoldChart_symm_eqGen φ ht hn a hw).2
  have hc₀ : MDifferentiableAt (𝓡 φ.dim) (𝓡 φ.dim) c₀.symm (L q.2.1) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ a) hLz
  have hL : MDifferentiableAt (𝓡 n) (𝓡 φ.dim) L q.2.1 :=
    mdifferentiableAt_linearIsometryEquivGen L q.2.1
  have hι : MDifferentiableAt (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (c₀.symm (L q.2.1)) :=
    (φ.contMDiff_toSliceManifold ht hn).mdifferentiableAt (by decide)
  have hd : ∀ v : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) (𝓡 n) c.symm q.2.1 v =
      mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (c₀.symm (L q.2.1))
        (mfderiv (𝓡 φ.dim) (𝓡 φ.dim) c₀.symm (L q.2.1) (L v)) := by
    intro v
    have h2 : mfderiv (𝓡 n) (𝓡 n) (φ.toSliceManifold ht hn ∘ (c₀.symm ∘ L)) q.2.1 v =
        mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (c₀.symm (L q.2.1))
          (mfderiv (𝓡 φ.dim) (𝓡 φ.dim) c₀.symm (L q.2.1) (L v)) := by
      rw [mfderiv_comp (x := q.2.1) hι (hc₀.comp q.2.1 hL)]
      exact congrArg (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (c₀.symm (L q.2.1)))
        (mfderiv_comp_linearIsometryEquivGen_apply L c₀.symm q.2.1 v)
    rw [hev.mfderiv_eq]
    exact h2
  simp only [limitMetricCoord, coordIsoGen_apply]
  exact (inner_congr_pointGen _ hsymm _ _).trans ((congrArg₂
    (fun u v : EuclideanSpace ℝ (Fin n) => (SliceManifold.metric F t n).inner
      (φ.toSliceManifold ht hn (c₀.symm (L q.2.1))) u v) (hd q.2.2.1) (hd q.2.2.2)).trans
    (RegularChart.inner_sliceMetric_toSliceManifold φ ht hn _ _ _))

end SliceCharts

/-! ## The child in regular-chart coordinates -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

variable (E) in
/-- **Child (slice metric convergence in a regular chart, dimension `n`).** In the situation of
`RowSliceGlueMetricStatementGen`, for every regular chart `φ` of `R` of dimension `n` with `-a`
relatively interior to its times and every chart `c'` of its carrier, the slices
`y ↦ ψᵢ(φ(y, -a))` of the glued maps, read at the row times `tᵢ + σ` (`|σ| ≤ η`), pull back the
row metrics to the chart metric `g'_{φ,-a}` in every `C^p`, on compacta of `c'`.

Why it is true (Bamler II Theorem 9.31(a); Bamler III l.4552–4561): the points `φ(y, -a)` lie
in `ℛ_{-a} ⊆ ℛ*` (hypothesis), so a compact `K` of `c'` gives a compact box
`φ(c'⁻¹ K × [-a - 2η, -a + 2η]) ⊆ ℛ*` (open in space-time), eventually in the domains
(`exhausts`). By `time_vector` the worldlines of `ψᵢ` are almost static, so
`ψᵢ(·, -a)` at the row time `-a + τ` is `ψᵢ(·, -a + τ) ∘ θ_{i,τ}` with `θ_{i,τ} → id` in `C^∞`
uniformly in `|τ| ≤ 2η`; `joint_metric` gives `ψᵢ(·, -a + τ)^* gᵢ(-a + τ) → g'_{φ,-a+τ}`
jointly. The limit is static on `ℛ` (the rows are almost static, `δᵢ → 0`), so
`g'_{φ,-a+τ} = g'_{φ,-a}` and the `τ`-derivatives of the pulled back row metrics tend to `0`;
finally `tᵢ → -a`, so `tᵢ + [-η, η] ⊆ -a + [-2η, 2η]` eventually. Nothing uses `n = 4`. -/
def RowSliceGlueMetricRegularChartStatementGen (n k Δ : ℕ) : Prop :=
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
  ∀ (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes), φc.dim = n →
  ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier,
    ∀ K ⊆ c'.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (φ (κ i))).data.S.base.metric
          (t (φ (κ i))) (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c')
        (limitMetricCoord (φc.metric (-a)) c')

/-! ## The parent -/

/-- **The slice metric child, dimension `n`, over its regular-chart form** (chart transport). -/
theorem rowSliceGlueMetricGen_of_regularChart {n k Δ : ℕ}
    (h : RowSliceGlueMetricRegularChartStatementGen.{u} E n k Δ) :
    RowSliceGlueMetricStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem c hc K hKc hK
  obtain ⟨φc, ht, hn, a0, rfl⟩ := hc
  set c₀ := chartAt (EuclideanSpace ℝ (Fin φc.dim)) a0
  set L := (SliceManifold.euclideanCast hn).symm
  have hK' : L '' K ⊆ c₀.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (sliceManifoldChart_symm_eqGen φc ht hn a0 (hKc hz)).1
  obtain ⟨η, hη, hconv'⟩ := h hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
    hCc hCs hconv t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c₀
    (chart_mem_atlas _ a0) (L '' K) hK' (hK.image L.continuous)
  refine ⟨η, hη, fun p => ?_⟩
  have hsub : coordIsoGen L '' (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ
      Metric.closedBall 0 1))) ⊆
      Icc (-η) η ×ˢ ((L '' K) ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) := by
    rintro _ ⟨q, ⟨hσ, hz, hv, hw⟩, rfl⟩
    refine ⟨hσ, mem_image_of_mem L hz, ?_, ?_⟩
    · change L q.2.2.1 ∈ Metric.closedBall 0 1
      rw [mem_closedBall_zero_iff, L.norm_map]
      exact mem_closedBall_zero_iff.1 hv
    · change L q.2.2.2 ∈ Metric.closedBall 0 1
      rw [mem_closedBall_zero_iff, L.norm_map]
      exact mem_closedBall_zero_iff.1 hw
  have h1 := MapCPConvergenceOn.comp_linearIsometryEquivGen (coordIsoGen L)
    (K := Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)))
    ((hconv' p).mono_set hsub)
  refine h1.congr (U := univ ×ˢ ((φc.sliceManifoldChart ht hn a0).target ×ˢ univ))
    (isOpen_univ.prod ((φc.sliceManifoldChart ht hn a0).open_target.prod isOpen_univ)) ?_ ?_ ?_
  · rintro q ⟨-, hq, -⟩
    exact ⟨mem_univ _, hKc hq, mem_univ _⟩
  · intro i q hq
    exact rowMetricCoord_sliceManifoldChartGen φc ht hn a0 _ _ _ hq.2.1
  · intro q hq
    exact limitMetricCoord_sliceManifoldChartGen φc ht hn a0 hq.2.1

end RicciFlow.Bamler.Structure
