/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialChart
import RicciFlow.Analysis.Calculus.Compactness.NegLogSubConst
import RicciFlow.Analysis.Calculus.Compactness.LocalScalarAlgebra

/-! # The regular-chart slice potential child over two named children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGluePotentialRegularChartGen_of_children` proves the frozen
`RowSliceGluePotentialRegularChartStatementGen E n k Δ` (`RowSliceGenGluePotentialChart.lean`)
over two named children, both about the row kernels `Kᵢ(x, s) = Kᵢ(pᵢ, 0; x, s)` read along
the slice `Fᵢ = ψᵢ(φ(c'⁻¹ ·, -a))` of the glued maps:

* `RowSliceGluePotentialTimeVariationStatementGen E n k Δ` (time variation):
  `Kᵢ(Fᵢ ·, tᵢ) - Kᵢ(Fᵢ ·, -a) → 0` in `C^∞` on compacta of `c'`;
* `RowSliceGluePotentialSliceDensityStatementGen E n k Δ` (slice density at `-a`):
  `Kᵢ(Fᵢ ·, -a) → v^∞(φ(c'⁻¹ ·, -a))` in `C^∞` on compacta of `c'`.

*Proved here.* On a compact `K ⊆ c'.target` take a compact `L` with `K ⊆ int L ⊆ L ⊆ c'.target`.
Eventually `φ(c'⁻¹ L, -a)` lies in the domain `Uᵢ` (`exhausts`, `ℛ_{-a} ⊆ ℛ*`), so the
reads are smooth on `int L` (`slice_smooth`, smoothness of the kernel before the pole time
`IsEvolvingHeatKernel.smooth`, `tᵢ → -a > b > kernelStart`); the two children add up to
`Kᵢ(Fᵢ ·, tᵢ) → v^∞` on compacta of `int L`. The limit `v^∞` is smooth on the chart slice
(`isConjugateHeatOn_regularPartConjugateDensity`) and positive (`limitRowStarDensityPos`), so
`kernelPotential = -log Kᵢ(Fᵢ ·, tᵢ) - (n/2) log(4π(0 - tᵢ))` converges to
`-log v^∞ - (n/2) log(4πa) = f∞ ∘ ι_φ` (`mapCInfConvergenceOnCompacts_neg_log_sub_const`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Compactness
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

/-! ## The two children -/

variable (E) in
/-- **Child (time variation of the row kernels along a slice).** In the situation of
`RowSliceGluePotentialRegularChartStatementGen`, along the slice `Fᵢ = ψᵢ(φ(c'⁻¹ ·, -a))` of the
glued maps, the row conjugate kernels `Kᵢ(pᵢ, 0; ·, s)` at the times `s = tᵢ` and `s = -a`
differ by `Kᵢ(Fᵢ ·, tᵢ) - Kᵢ(Fᵢ ·, -a) → 0` in `C^∞` on compacta of `c'`.

Why it is true (Bamler II Theorem 9.31; Bamler III l.4552–4561): `tᵢ → -a` (the rows have
pole time `0` and `0 - tᵢ → a`). Fix a compact `K ⊆ c'.target`; `φ(c'⁻¹ K, -a)` is a compact
subset of `ℛ* ` (hypothesis), eventually inside `Uᵢ`. On it the curvature radius has a uniform
floor (`radius_lower`) and the kernels have a uniform floor on a time window
(`density_lower`); with the Gaussian upper bound of the conjugate kernel at time distance
`≥ 1` and local parabolic estimates (Shi's estimates and interior estimates for
`□* Kᵢ = 0`), all space-time derivatives of `Kᵢ` near `Fᵢ(K)` on `[-a - η, -a + η]` are
bounded uniformly in `i`. The chart derivatives of `Fᵢ` are bounded since `Fᵢ^* gᵢ(-a)`
converges in `C^∞` (`slice_metric`). Hence the coordinate `C^p` norms of
`Kᵢ(Fᵢ ·, tᵢ) - Kᵢ(Fᵢ ·, -a) = ∫_{-a}^{tᵢ} ∂_s Kᵢ(Fᵢ ·, s) ds` are `O(|tᵢ + a|) → 0`. -/
def RowSliceGluePotentialTimeVariationStatementGen (n k Δ : ℕ) : Prop :=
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
      (fun i y => (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) (t (φ (κ i))) -
        (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) (-a))
      (fun _ => 0)

variable (E) in
/-- **Child (the row kernels on the slice at `-a`).** In the situation of
`RowSliceGluePotentialRegularChartStatementGen`, along the slice `Fᵢ = ψᵢ(φ(c'⁻¹ ·, -a))` of the
glued maps, `Kᵢ(pᵢ, 0; Fᵢ ·, -a) → v^∞(φ(c'⁻¹ ·, -a))` in `C^∞` on compacta of `c'`, with
`v^∞ = limitRowStarDensity R hR`.

Why it is true: this is `density_joint` restricted to the chart time `-a` (`Tᵢ = 0`, so the
row time `Tᵢ + (-a)` is `-a`; the restriction of joint `C^∞` convergence of smooth maps to the
affine slice `σ = -a` is `C^∞` convergence, `mapCPConvergenceOn_affine_slice`), with the limit
`D.densityLimit`, which agrees with `limitRowStarDensity` on the chart slice: both are
continuous densities of `ν^∞_{-a}` with respect to `dg^∞_{-a}` on the chart slice
(`density_eq`, `limitRowStarDensity_density_eq`, `-a ∈ (b, 0)`), and the Riemannian volume
charges every nonempty open set. -/
def RowSliceGluePotentialSliceDensityStatementGen (n k Δ : ℕ) : Prop :=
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
      (fun i y => (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) (-a))
      (fun y => limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩)))

/-! ## The parent -/

/-- **The regular-chart slice potential child over its two children.** -/
theorem rowSliceGluePotentialRegularChartGen_of_children {n k Δ : ℕ}
    (htv : RowSliceGluePotentialTimeVariationStatementGen.{u} E n k Δ)
    (hsd : RowSliceGluePotentialSliceDensityStatementGen.{u} E n k Δ) :
    RowSliceGluePotentialRegularChartStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ yr hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc'
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hTV := htv hdim hn0 hWA A X δ yr hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
    hconv t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc'
  have hSD := hsd hdim hn0 hWA A X δ yr hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
    hconv t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc'
  have ha0 : 0 < a := by linarith [ha.1]
  have h4 : 0 < 4 * Real.pi * a := by positivity
  -- positivity of `v^∞` on the slice
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  have hpos : ∀ y : EuclideanSpace ℝ (Fin φc.dim),
      0 < limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩)) :=
    fun y => limitRowStarDensityPos A hrows.limitRow hlim φ R _ hZ b M hlt hS hI hIn hcompat _
      (hmem (φc.toSliceManifold ht hn (c'.symm y)))
  -- smoothness of `v^∞` on the chart slice
  have hsymm : ∀ y ∈ c'.target, ContMDiffAt (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm y := fun y hy =>
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
      (c'.open_target.mem_nhds hy)
  have hvs : ContDiffOn ℝ ∞
      (fun y => limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩)))
      c'.target := by
    have hmem0 : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
    have hint : -a ∈ interior φc.times ∩ Iio 0 :=
      ⟨RegularChart.mem_interior_times_of_mem_openTimes φc
        (by rw [hR]; exact ordConnected_Iic)
        (hmem0 (-a - 1) (by linarith)) (hmem0 0 le_rfl) (by linarith) (by linarith) ht,
        by simp only [mem_Iio]; linarith⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Iio) _ hint
    have hin : ∀ r : ℝ, |r - -a| < ε → r ∈ interior φc.times ∩ Iio 0 := fun r hr =>
      hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
    have hopen : ∀ r : ℝ, |r - -a| < ε → r ∈ φc.openTimes := fun r hr =>
      ⟨interior_subset (hin r hr).1,
        mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hin r hr).1)⟩
    have hJ : ∀ r : ℝ, |r - -a| < ε → r ∈ R.times ∩ Iio 0 := fun r hr =>
      ⟨hmem0 r (hin r hr).2.le, (hin r hr).2⟩
    have h0 : |(-a) - -a| < ε := by rw [sub_self, abs_zero]; exact hε
    have h3 : |(-a + ε / 2) - -a| < ε := by
      rw [show (-a + ε / 2) - -a = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith
    have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
      (J := R.times ∩ Iio 0) inter_subset_left
      (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
      (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) φc
      (-a) (-a) (hJ _ h0) ht (hJ _ h0) ht ⟨-a + ε / 2, hJ _ h3, hopen _ h3, by linarith⟩
      le_rfl
    have hs := hheat.sliceSmooth (-a) ⟨le_rfl, le_rfl⟩
    intro y hy
    have h2 : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, ℝ) ∞
        (fun z : φc.Carrier => limitRowStarDensity R hR (φc.toSpaceTime (z, ⟨-a, ht.1⟩)))
        (c'.symm y) :=
      (hs (c'.symm y)).congr_of_eventuallyEq (Eventually.of_forall fun p => by
        beta_reduce
        rw [dite_eq_left ht.1]
        rfl)
    exact (contMDiffAt_iff_contDiffAt.1 (h2.comp y (hsymm y hy))).contDiffWithinAt
  -- smoothness of the row kernel reads
  have hstart : ∀ i, M ≤ κ i → (X (φ (κ i))).kernelStart < b := by
    intro i hMi
    have h1 := hlt (κ i - M)
    rw [Nat.sub_add_cancel hMi, hrows.limitRow_shiftStart (htime _)] at h1
    exact h1
  have hcont : Continuous fun z : φc.Carrier => φc.toSpaceTime (z, ⟨-a, ht.1⟩) :=
    φc.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  have hker : ∀ i, M ≤ κ i → ∀ s : ℝ, b ≤ s → s < 0 → ∀ y ∈ c'.target,
      φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩) ∈ D.domain i →
      ContDiffAt ℝ ∞ (fun y => (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint
        (X (φ (κ i))).time (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) s) y := by
    intro i hi s hbs hs0 y hy hdom
    have hO : IsOpen {z : φc.Carrier | φc.toSpaceTime (z, ⟨-a, ht.1⟩) ∈ D.domain i} :=
      (D.domain_open i).preimage hcont
    have hFat : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞
        (fun z => D.map i (φc.toSpaceTime (z, ⟨-a, ht.1⟩))) (c'.symm y) :=
      (D.slice_smooth φc i (-a) ht.1).contMDiffAt (hO.mem_nhds hdom)
    have hks : (X (φ (κ i))).kernelStart ≤ s := (hstart i hi).le.trans hbs
    have hK : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : (X (φ (κ i))).data.M =>
        (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time x s) :=
      ((X (φ (κ i))).isKernel.smooth.contMDiff_spatial hks (by rw [htime]; exact hs0)
        le_rfl).comp (contMDiff_const.prodMk contMDiff_id)
    exact contMDiffAt_iff_contDiffAt.1 ((hK.contMDiffAt.comp _ hFat).comp y (hsymm y hy))
  -- the times
  have hφκ : Tendsto (fun i => φ (κ i)) atTop atTop := (hφ.comp hκ).tendsto_atTop
  have htT : Tendsto (fun i => t (φ (κ i))) atTop (𝓝 (-a)) := by
    refine ((hA.comp hφκ).neg).congr fun i => ?_
    simp [htime]
  have hc : Tendsto (fun i => (Module.finrank ℝ E : ℝ) / 2 *
      Real.log (4 * Real.pi * ((X (φ (κ i))).time - t (φ (κ i))))) atTop
      (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * a))) :=
    (((hA.comp hφκ).const_mul (4 * Real.pi)).log h4.ne').const_mul _
  -- the convergence on a compact
  intro K hK hKc p
  obtain ⟨L, hL, hKL, hLt⟩ := exists_compact_between hK c'.open_target hKc
  have hVt : interior L ⊆ c'.target := interior_subset.trans hLt
  have hdomL : ∀ᶠ i in atTop, ∀ y ∈ L,
      φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩) ∈ D.domain i := by
    have hc2 : ContinuousOn (fun y => φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩)) L :=
      hcont.comp_continuousOn (c'.continuousOn_symm.mono hLt)
    filter_upwards [D.exhausts _ (hL.image_of_continuousOn hc2) (by
      rintro _ ⟨z, -, rfl⟩
      exact hmem (φc.toSliceManifold ht hn (c'.symm z)))] with i hi y hy
    exact hi ⟨y, hy, rfl⟩
  have hκM : ∀ᶠ i in atTop, M ≤ κ i := hκ.tendsto_atTop.eventually (eventually_ge_atTop M)
  have htb : ∀ᶠ i in atTop, b < t (φ (κ i)) := htT.eventually (lt_mem_nhds hb)
  have hsm : ∀ᶠ i in atTop,
      ContDiffOn ℝ ∞ (fun y => (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint
        (X (φ (κ i))).time (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) (t (φ (κ i))))
        (interior L) ∧
      ContDiffOn ℝ ∞ (fun y => (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint
        (X (φ (κ i))).time (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) (-a))
        (interior L) := by
    filter_upwards [hdomL, hκM, htb] with i hi hiM hib
    have ht0 : t (φ (κ i)) < 0 := by
      have := (hage (φ (κ i))).1
      rw [htime] at this
      linarith
    exact ⟨fun y hy => (hker i hiM _ hib.le ht0 y (hVt hy)
        (hi y (interior_subset hy))).contDiffWithinAt,
      fun y hy => (hker i hiM (-a) hb.le (by linarith) y (hVt hy)
        (hi y (interior_subset hy))).contDiffWithinAt⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsm
  have hconvV : MapCInfConvergenceOnCompacts (interior L)
      (fun i y => (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
        (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) (t (φ (κ i))))
      (fun y => limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) := by
    have h1 := (mapCInfConvergenceOnCompacts_shift_iff _ _ _ N).2
      (fun K' hK' hK'V => hTV K' hK' (hK'V.trans hVt))
    have h2 := (mapCInfConvergenceOnCompacts_shift_iff _ _ _ N).2
      (fun K' hK' hK'V => hSD K' hK' (hK'V.trans hVt))
    have hsum := mapCInfConvergence_add_on isOpen_interior h1 h2
      (fun m => ((hN (m + N) (Nat.le_add_left N m)).1.sub (hN (m + N) (Nat.le_add_left N m)).2))
      contDiffOn_const (fun m => (hN (m + N) (Nat.le_add_left N m)).2) (hvs.mono hVt)
    refine (mapCInfConvergenceOnCompacts_shift_iff _ _ _ N).1 ?_
    simpa only [sub_add_cancel, zero_add] using hsum
  have hfinal := mapCInfConvergenceOnCompacts_neg_log_sub_const isOpen_interior hconvV
    (hsm.mono fun _ h => h.1) (hvs.mono hVt) (fun y _ => hpos y) hc K hK hKL p
  have hlimf : (fun y => rowSliceGlueLimitPotentialGen R hR a n
      (φc.toSliceManifold ht hn (c'.symm y))) = fun y =>
      -Real.log (limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * a) := by
    funext y
    have hp : 0 < (4 * Real.pi * a) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos h4 _
    change -Real.log ((4 * Real.pi * a) ^ ((n : ℝ) / 2) *
      limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) = _
    rw [Real.log_mul hp.ne' (hpos y).ne', Real.log_rpow h4, hdim]
    ring
  rw [hlimf]
  exact hfinal

end RicciFlow.Bamler.Structure
