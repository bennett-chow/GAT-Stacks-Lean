/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricChart
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsDensity

/-! # The slice potential child, dimension `n`, over two named children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

Import-clean dimension-`n` port of `RowSliceGluePotentialChart.lean` (not imported), for the
glued maps `LimitRowSpacetimeMapsAlong'` and the correspondence `pkbCorrespondence`.

`rowSliceGluePotentialGen_of_children` proves the frozen
`RowSliceGluePotentialStatementGen E n k Δ` with the explicit potential
`f∞ = -log((4πa)^{n/2} v^∞)` on `ℛ_{-a}` (`rowSliceGlueLimitPotentialGen`,
`v^∞ = limitRowStarDensity`), over two named children:

* `RowSliceGluePotentialRegularChartStatementGen E n k Δ`: the row potentials at `tᵢ` along the
  slices `y ↦ ψᵢ(φ(y, -a))` of the maps converge to `f∞ ∘ ι_φ` in `C^∞` on compacta of every
  chart of the carrier of every regular chart `φ` of dimension `n` with `-a` relatively interior
  to its times;
* `RowSliceGluePotentialTestsStatementGen E n k Δ`: the pulled back conjugate measures converge
  on compactly supported tests to `v^∞ dg^∞_{-a}`.

*Proved here.* The smoothness of `f∞` (`contMDiff_rowSliceGlueLimitPotentialGen`: `v^∞` solves
the conjugate heat equation in every regular chart, `isConjugateHeatOn_regularPartConjugateDensity`,
and is positive on `ℛ_{-a} ⊆ ℛ*`, `limitRowStarDensityPos`), the chart transport of the potential
convergence (atlas charts of `ℛ_{-a}` are `L ∘ c₀ ∘ ι_φ⁻¹`), and
`heatNormalizationGen n a · e^{-f∞} = (4πa)^{-n/2} (4πa)^{n/2} v^∞ = v^∞`.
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

/-- **The limit potential** `f∞ = -log((4πa)^{n/2} v^∞)` on the slice manifold `ℛ_{-a}`. -/
def rowSliceGlueLimitPotentialGen (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0)
    (a : ℝ) (n : ℕ) : MetricFlow.SliceManifold R.flow (-a) n → ℝ :=
  fun z => -Real.log ((4 * Real.pi * a) ^ ((n : ℝ) / 2) *
    limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z))

/-! ## Smoothness of the limit potential -/

/-- **`v^∞` is smooth on the slice manifold `ℛ_{-a}`** (journal Theorem 9.12(d)): in the chosen
regular chart at a point, the slice of the chart representation of `v^∞` at `-a` is smooth
(`isConjugateHeatOn_regularPartConjugateDensity`, `sliceSmooth`). -/
theorem contMDiff_sliceLimitDensityGen (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hR : R.times = Iic 0) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z : MetricFlow.SliceManifold R.flow (-a) n =>
      limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z)) := by
  intro z
  set c := z.regularChartAt
  have hta := z.mem_openTimes_regularChartAt
  have hn := z.dim_regularChartAt
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hint : -a ∈ interior c.times ∩ Iio 0 :=
    ⟨RegularChart.mem_interior_times_of_mem_openTimes c (by rw [hR]; exact ordConnected_Iic)
      (hmem (-a - 1) (by linarith)) (hmem 0 le_rfl) (by linarith) (by linarith) hta,
      by simp only [mem_Iio]; linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Iio) _ hint
  have hin : ∀ r : ℝ, |r - -a| < ε → r ∈ interior c.times ∩ Iio 0 := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
  have hopen : ∀ r : ℝ, |r - -a| < ε → r ∈ c.openTimes := fun r hr =>
    ⟨interior_subset (hin r hr).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hin r hr).1)⟩
  have hJ : ∀ r : ℝ, |r - -a| < ε → r ∈ R.times ∩ Iio 0 := fun r hr =>
    ⟨hmem r (hin r hr).2.le, (hin r hr).2⟩
  have h0 : |(-a) - -a| < ε := by rw [sub_self, abs_zero]; exact hε
  have h3 : |(-a + ε / 2) - -a| < ε := by
    rw [show (-a + ε / 2) - -a = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
    (J := R.times ∩ Iio 0) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) c
    (-a) (-a) (hJ _ h0) hta (hJ _ h0) hta ⟨-a + ε / 2, hJ _ h3, hopen _ h3, by linarith⟩ le_rfl
  have hs := hheat.sliceSmooth (-a) ⟨le_rfl, le_rfl⟩
  have h2 : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      ((fun z : MetricFlow.SliceManifold R.flow (-a) n =>
        limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z)) ∘
          c.toSliceManifold hta hn) z.pointAt :=
    (hs z.pointAt).congr_of_eventuallyEq (Eventually.of_forall fun p => by
      beta_reduce
      rw [dite_eq_left hta.1]
      rfl)
  have h4 := MetricFlow.SliceManifold.contMDiffAt_of_comp_toSliceManifold _ hta hn h2
  rwa [MetricFlow.SliceManifold.toSliceManifold_pointAt] at h4

/-- **The limit potential is smooth** where `v^∞ > 0`. -/
theorem contMDiff_rowSliceGlueLimitPotentialGen (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hR : R.times = Iic 0) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hpos : ∀ z, 0 < limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (rowSliceGlueLimitPotentialGen R hR a n) := by
  intro z
  have h4 : 0 < 4 * Real.pi * a := by positivity
  have hz : (4 * Real.pi * a) ^ ((n : ℝ) / 2) *
      limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos h4 _) (hpos z)).ne'
  have hlog : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.log ((4 * Real.pi * a) ^ ((n : ℝ) / 2) *
      limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z)) :=
    (Real.contDiffAt_log.2 hz).contMDiffAt
  have hv := (contMDiff_const (c := (4 * Real.pi * a) ^ ((n : ℝ) / 2))).mul
    (contMDiff_sliceLimitDensityGen R hR ha n) z
  exact (hlog.comp z hv).neg

/-- **The normalization identity** `(4πa)^{-n/2} e^{-f∞} = v^∞` where `v^∞ > 0`. -/
theorem heatNormalizationGen_mul_exp_neg_rowSliceGlueLimitPotentialGen
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (z : MetricFlow.SliceManifold R.flow (-a) n)
    (hpos : 0 < limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z)) :
    heatNormalizationGen n a * Real.exp (-rowSliceGlueLimitPotentialGen R hR a n z) =
      limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z) := by
  have h4 : 0 < 4 * Real.pi * a := by positivity
  have hp : 0 < (4 * Real.pi * a) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos h4 _
  simp only [rowSliceGlueLimitPotentialGen, neg_neg, heatNormalizationGen]
  rw [Real.exp_log (mul_pos hp hpos), Real.inv_rpow h4.le, ← mul_assoc, inv_mul_cancel₀ hp.ne',
    one_mul]

/-! ## The two children -/

variable (E) in
/-- **Child (potential convergence in regular charts, dimension `n`).** In the situation of
`RowSliceGluePotentialStatementGen`, for every regular chart `φ` of dimension `n` with `-a`
relatively interior to its times and every chart `c'` of its carrier, the row potentials at `tᵢ`
along the slices `y ↦ ψᵢ(φ(y, -a))` converge to `f∞ ∘ ι_φ` in `C^∞` on compacta of `c'`, where
`f∞ = -log((4πa)^{n/2} v^∞)`.

Why it is true (Bamler II Theorem 9.31(a), (f); Bamler III l.4552–4561): the points `φ(y, -a)`
lie in `ℛ_{-a} ⊆ ℛ*` (hypothesis). By `density_joint`, `Kᵢ(pᵢ, 0; ψᵢ(φ(·, s)), s) → v(φ(·, s))`
in `C^∞` jointly in `(s, y)` on compacta, where `v = D.densityLimit` agrees with `v^∞` on chart
slices by `density_eq` and `limitRowStarDensity_density_eq` (both continuous densities of the
same measure). With `time_vector` (the worldlines of `ψᵢ` are almost static), the static limit
and `tᵢ → -a`, the kernels `Kᵢ(pᵢ, 0; ψᵢ(φ(·, -a)), tᵢ)` converge to `v^∞(φ(·, -a)) > 0` in
`C^∞_loc`, and `kernelPotential = -log K - (n/2) log(4π(0 - tᵢ))` (`dim E = n`) converges to
`-log v^∞ - (n/2) log(4πa) = f∞ ∘ ι_φ`. -/
def RowSliceGluePotentialRegularChartStatementGen (n k Δ : ℕ) : Prop :=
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
  ∀ (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes) (hn : φc.dim = n),
  ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier,
    MapCInfConvergenceOnCompacts c'.target
      (fun i y => kernelPotential (X (φ (κ i))).data.S.base.metric
        (X (φ (κ i))).kernel (t (φ (κ i))) (X (φ (κ i))).time
        (X (φ (κ i))).data.basepoint (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))))
      (fun y => rowSliceGlueLimitPotentialGen R hR a n (φc.toSliceManifold ht hn (c'.symm y)))

variable (E) in
/-- **Child (test convergence on the slice, dimension `n`).** In the situation of
`RowSliceGluePotentialStatementGen`, the row conjugate measures at `tᵢ`, pulled back by the
slices of the maps on their domains, converge on compactly supported tests `0 ≤ h ≤ 1` on
`ℛ_{-a}` to `v^∞ dg^∞_{-a}`.

Why it is true (Bamler II Theorem 9.31(a), (f)): a test `h` has compact support in `ℛ_{-a}`,
eventually inside the slice domains (`exhausts`, `ℛ_{-a} ⊆ ℛ*`); there the pulled back measure
is `(Kᵢ ∘ ψᵢ) · ψᵢ^* dgᵢ(tᵢ)` (change of variables for the injective smooth slices), the
densities converge locally uniformly to `v^∞` (as in the potential child) and the volume forms
to `dg^∞_{-a}` (`RowSliceGlueMetricStatementGen` at `σ = 0`), so the integrals converge to
`∫ h v^∞ dg^∞_{-a}`. -/
def RowSliceGluePotentialTestsStatementGen (n k Δ : ℕ) : Prop :=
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
        fun x => ENNReal.ofReal
          (limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n x)))))

/-! ## The parent -/

/-- **The slice potential child, dimension `n`, over its two children.** -/
theorem rowSliceGluePotentialGen_of_children {n k Δ : ℕ}
    (hchart : RowSliceGluePotentialRegularChartStatementGen.{u} E n k Δ)
    (htests : RowSliceGluePotentialTestsStatementGen.{u} E n k Δ) :
    RowSliceGluePotentialStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem
  have hfc' := hchart hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
    hconv t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  have hpos : ∀ x, 0 < limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n x) :=
    fun x => limitRowStarDensityPos A hrows.limitRow hlim φ R _ hZ b M hlt hS hI hIn hcompat _
      (hmem x)
  refine ⟨rowSliceGlueLimitPotentialGen R hR a n,
    contMDiff_rowSliceGlueLimitPotentialGen R hR ha0 n hpos, ?_, ?_⟩
  · rintro c ⟨φc, ht, hn, a0, rfl⟩ K hK hKc p
    set c₀ := chartAt (EuclideanSpace ℝ (Fin φc.dim)) a0
    set L := (SliceManifold.euclideanCast hn).symm
    have hK' : L '' K ⊆ c₀.target := by
      rintro _ ⟨z, hz, rfl⟩
      exact (sliceManifoldChart_symm_eqGen φc ht hn a0 (hKc hz)).1
    have h1 := MapCPConvergenceOn.comp_linearIsometryEquivGen L (K := K)
      (hfc' φc ht hn c₀ (chart_mem_atlas _ a0) (L '' K) (hK.image L.continuous) hK' p)
    refine h1.congr (φc.sliceManifoldChart ht hn a0).open_target hKc ?_ ?_
    · intro i z hz
      simp only
      rw [(sliceManifoldChart_symm_eqGen φc ht hn a0 hz).2]
      rfl
    · intro z hz
      simp only
      rw [(sliceManifoldChart_symm_eqGen φc ht hn a0 hz).2]
  · intro h h0 h1
    have key := htests hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
      hconv t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem h h0 h1
    have hfun : (fun x => ENNReal.ofReal (heatNormalizationGen n a *
        Real.exp (-rowSliceGlueLimitPotentialGen R hR a n x))) =
        fun x => ENNReal.ofReal
          (limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n x)) := by
      funext x
      rw [heatNormalizationGen_mul_exp_neg_rowSliceGlueLimitPotentialGen R hR ha0 n x (hpos x)]
    rw [hfun]
    exact key

end RicciFlow.Bamler.Structure
