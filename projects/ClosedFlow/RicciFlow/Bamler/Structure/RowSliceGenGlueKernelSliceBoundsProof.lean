/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialTimeVariationProof
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialSliceDensityProof
import DifferentialGeometry.Analysis.Calculus.MapConvergence.DerivativeBounds

/-! # The uniform slice bounds of the row kernels over a slice-transition child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGlueKernelSliceBoundsGen_of_sliceTransition` proves
`RowSliceGlueKernelSliceBoundsStatementGen E n k Δ`
(`RowSliceGenGluePotentialTimeVariationProof.lean`) over one new child,
`RowSliceGlueSliceTransitionStatementGen E n k Δ` (**slice transitions**, geometric; no
kernel): for a compact `K ⊆ c'.target` there are `η > 0` and a compact `K'` of chart
coordinates of `ℛ*` such that, for every `p`, eventually there are maps
`Θ_i(σ, z) = (-a + σ, θ_i(σ, z))`, smooth on an open `U_i ⊇ [-η, η] × K`, with
`Θ_i([-η, η] × K) ⊆ K'`, `ψ_i(φ(c'⁻¹ θ_i(σ, z), -a + σ)) = ψ_i(φ(c'⁻¹ z, -a))` on `U_i`,
and `‖D^r Θ_i‖ ≤ B` on `[-η, η] × K` for `1 ≤ r ≤ p`, with `B` independent of `i`.

*Proof of the parent.* With `G_i(s, w) = K_i(ψ_i(φ(c'⁻¹ w, s)), s)` (the moving read of
`density_joint`), `H_i = G_i ∘ Θ_i` near `[-η, η] × K`. On an open chart region `O` around
`{-a} × K` the `G_i` are eventually smooth, the limit `v^∞` is smooth and `density_joint` holds
with the limit `v^∞` (as in `rowSliceGluePotentialSliceDensityGen`), so the `G_i` have uniform
`C^p` bounds on the compact `K' ∩ {|s + a| ≤ η}` (`exists_iteratedFDeriv_bound`). Faà di Bruno
(`norm_iteratedFDerivWithin_comp_le`) gives `‖D^r H_i‖ ≤ r! C max(1, B)^r`.

*Why the child is true.* In the chart, write `Ψ_i(s, w) = ψ_i(φ(c'⁻¹ w, s))`. By `joint_metric`
the forms `Ψ_i^* g_i` restricted to the spatial directions converge in `C^∞` to the chart metric,
so `dΨ_i(s, ·)` is eventually invertible with uniformly bounded inverse, and by `time_vector`
`∂_s Ψ_i = dΨ_i(s, ·) X_i` with `X_i → 0` in `C^∞` on compacta. The flow
`∂_σ θ = -X_i(-a + σ, θ)`, `θ(0, z) = z` exists for `|σ| ≤ η` uniformly in `i`, stays in a
compact tube `K'` around `{-a} × K` inside the chart region of `ℛ*` (`X_i` small), is jointly
smooth (smooth dependence on initial data), has `C^p` bounds uniform in `i` (Gronwall on the
variational equations, with the `C^p` bounds of `X_i`), and `Ψ_i(-a + σ, θ(σ, z))` is constant in
`σ` (its derivative is `dΨ_i(X_i) - dΨ_i(X_i) = 0`). This is the `C^p` version of the worldline
child `LimitRowGlueFloorsWorldlineStatement`.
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
open RicciFlow.Bamler.Structure.ChartScalar RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart region over an open set of space-time is open. -/
private theorem isOpen_lrstChartRegion₀'' {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

/-! ## The child -/

variable (E) in
/-- **Child (slice transitions).** In the situation of
`RowSliceGlueKernelSliceBoundsStatementGen`, for every compact `K ⊆ c'.target` there are
`η > 0` and a compact `K'` of chart coordinates of `ℛ*` such that, for every `p`, eventually
there are maps `Θ_i(σ, z) = (-a + σ, θ_i(σ, z))`, smooth on an open `U_i ⊇ [-η, η] × K`, with
`Θ_i([-η, η] × K) ⊆ K'`, `ψ_i(φ(c'⁻¹ θ_i(σ, z), -a + σ)) = ψ_i(φ(c'⁻¹ z, -a))` on `U_i`, and
`‖D^r Θ_i‖ ≤ B` on `[-η, η] × K` for `1 ≤ r ≤ p`, with `B` independent of `i`.

Why it is true: `θ_i` is the flow of `-X_i`, where `∂_s Ψ_i = dΨ_i X_i` for the space-time
read `Ψ_i` of `ψ_i` and `X_i → 0` in `C^∞` (`time_vector`, `joint_metric`); see the module
docstring. -/
def RowSliceGlueSliceTransitionStatementGen (n k Δ : ℕ) : Prop :=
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
    ∀ K ⊆ c'.target, IsCompact K → ∃ η : ℝ, 0 < η ∧
      ∃ K' : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim)), IsCompact K' ∧
      K' ⊆ lrstChartRegion₀ φc c'
        (limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn hcompat) ∧
      ∀ p : ℕ, ∃ B : ℝ, ∀ᶠ i in atTop,
        ∃ U : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim)), IsOpen U ∧ Icc (-η) η ×ˢ K ⊆ U ∧
        ∃ Θ : ℝ × EuclideanSpace ℝ (Fin φc.dim) → ℝ × EuclideanSpace ℝ (Fin φc.dim),
          ContDiffOn ℝ ∞ Θ U ∧ MapsTo Θ (Icc (-η) η ×ˢ K) K' ∧
          (∀ q ∈ U, (Θ q).1 = -a + q.1 ∧ ∀ h : (Θ q).1 ∈ φc.times,
            D.map i (φc.toSpaceTime (c'.symm (Θ q).2, ⟨(Θ q).1, h⟩)) =
              D.map i (φc.toSpaceTime (c'.symm q.2, ⟨-a, ht.1⟩))) ∧
          ∀ q ∈ Icc (-η) η ×ˢ K, ∀ r : ℕ, 1 ≤ r → r ≤ p → ‖iteratedFDeriv ℝ r Θ q‖ ≤ B

/-! ## The parent -/

open scoped Classical in
/-- **The uniform slice bounds of the row kernels over the slice-transition child.** See the
module docstring. -/
theorem rowSliceGlueKernelSliceBoundsGen_of_sliceTransition {n k Δ : ℕ}
    (hchild : RowSliceGlueSliceTransitionStatementGen.{u} E n k Δ) :
    RowSliceGlueKernelSliceBoundsStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ yr hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv a
    ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKt hK
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨η₁, hη₁, K', hK'c, hK'S, hΘall⟩ := hchild hdim hn0 hWA A X δ yr hrows htime hself
    φ hφ R hR hfc hRb hR0 C hCc hCs hconv a ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc
    ht hn c' hc' K hKt hK
  have ha0 : 0 < a := by linarith [ha.1]
  -- positivity of `v^∞` on `ℛ*`
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  have hpos : ∀ x ∈ limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI
      hIn hcompat, 0 < limitRowStarDensity R hR x := fun x hx =>
    limitRowStarDensityPos A hrows.limitRow hlim φ R _ hZ b M hlt hS hI hIn hcompat x hx
  -- the times near `-a`
  have hmem0 : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hint : -a ∈ interior φc.times ∩ Ioo b 0 :=
    ⟨RegularChart.mem_interior_times_of_mem_openTimes φc
        (by rw [hR]; exact ordConnected_Iic)
        (hmem0 (-a - 1) (by linarith)) (hmem0 0 le_rfl) (by linarith) (by linarith) ht,
      hb, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo) _ hint
  have hin : ∀ r : ℝ, |r - -a| < ε → r ∈ interior φc.times ∩ Ioo b 0 := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
  have hopen : ∀ r : ℝ, |r - -a| < ε → r ∈ φc.openTimes := fun r hr =>
    ⟨interior_subset (hin r hr).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hin r hr).1)⟩
  have hJr : ∀ r : ℝ, |r - -a| < ε → r ∈ R.times ∩ Iio 0 := fun r hr =>
    ⟨hmem0 r (hin r hr).2.2.le, (hin r hr).2.2⟩
  have e1 : |(-a - ε / 2) - -a| < ε := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have e2 : |(-a + ε / 2) - -a| < ε := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have e3 : |(-a + 3 * ε / 4) - -a| < ε := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
    (J := R.times ∩ Iio 0) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) φc
    (-a - ε / 2) (-a + ε / 2) (hJr _ e1) (hopen _ e1) (hJr _ e2) (hopen _ e2)
    ⟨-a + 3 * ε / 4, hJr _ e3, hopen _ e3, by linarith⟩ (by linarith)
  -- the compact `L` of chart coordinates and the index `N`
  have hη : 0 < min η₁ (ε / 4) := lt_min hη₁ (by linarith)
  have hηη₁ : min η₁ (ε / 4) ≤ η₁ := min_le_left _ _
  have hηε : min η₁ (ε / 4) ≤ ε / 4 := min_le_right _ _
  set L : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim)) :=
    K' ∩ {q | |q.1 - -a| ≤ min η₁ (ε / 4)} with hLdef
  have hLc : IsCompact L :=
    hK'c.inter_right (isClosed_le (by fun_prop) continuous_const)
  set d : R.flow.SpaceTime := φc.toSpaceTime (c'.symm 0, ⟨-a, ht.1⟩)
  have hLim : IsCompact (lrstRead (fun x : R.flow.SpaceTime => x) d φc c' '' L) :=
    hLc.image_of_continuousOn ((continuousOn_lrstRead_id φc c' d).mono fun q hq =>
      ⟨interior_subset (hK'S hq.1).1, (hK'S hq.1).2.1⟩)
  have hLsub : lrstRead (fun x : R.flow.SpaceTime => x) d φc c' '' L ⊆
      limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn hcompat := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff φc c' d _ q).1 (hK'S hq.1)).2.2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (D.exhausts _ hLim hLsub)
  -- the open chart region `O`
  have hOopen : IsOpen (lrstChartRegion₀ φc c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin φc.dim) | |q.1 - -a| < ε / 2}) :=
    (isOpen_lrstChartRegion₀'' φc c' (D.domain_open _)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  set O := lrstChartRegion₀ φc c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin φc.dim) | |q.1 - -a| < ε / 2}
  have hOS : O ⊆ lrstChartRegion₀ φc c' (limitRowStar hrows.limitRow φ R
      (hrows.pkbCorrespondence htime C) M b hI hIn hcompat) := fun q hq =>
    ⟨hq.1.1, hq.1.2.1, fun h => D.domain_subset _ (hq.1.2.2 h)⟩
  have hOt2 : ∀ q ∈ O, |q.1 - -a| < ε / 2 := fun q hq => hq.2
  have hOt : ∀ q ∈ O, |q.1 - -a| < ε := fun q hq => (hOt2 q hq).trans (by linarith)
  have hLO : L ⊆ O := by
    intro q hq
    refine ⟨(mem_lrstChartRegion₀_iff φc c' d _ q).2 ⟨(hK'S hq.1).1, (hK'S hq.1).2.1,
      hN₀ (max N₀ M) (le_max_left _ _) ⟨q, hq, rfl⟩⟩, ?_⟩
    have h2 : |q.1 - -a| ≤ min η₁ (ε / 4) := hq.2
    change |q.1 - -a| < ε / 2
    linarith
  -- smoothness of the joint kernel reads on `O`
  have hFsm : ∀ j, max N₀ M ≤ j → ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) => if h : q.1 ∈ φc.times then
        (X (φ (κ j))).kernel (X (φ (κ j))).data.basepoint (X (φ (κ j))).time
          (lrstSliceRead (D.map j) φc c' q.1 h q.2) ((X (φ (κ j))).time + q.1)
      else 0) O := by
    intro j hj
    have hOreg : O ⊆ lrstChartRegion₀ φc c' (D.domain j) :=
      fun q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_mono hj (hq.1.2.2 h)⟩
    have hJ := (D.joint_smooth φc j c' hc').mono hOreg
    have hT : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) => (X (φ (κ j))).time + q.1) O :=
      (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn
    have hG := (X (φ (κ j))).isKernel.smooth.contMDiffOn_earlier le_rfl
      (X (φ (κ j))).data.basepoint
    have hcomp := hG.comp (hT.prodMk hJ) fun q hq => by
      have h2 := (hin q.1 (hOt q hq)).2
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · have hMj : M ≤ κ j := (le_max_right N₀ M).trans (hj.trans (hκ.id_le j))
        have hks : (X (φ (κ j))).kernelStart < b := by
          have h1 := hlt (κ j - M)
          rw [Nat.sub_add_cancel hMj, hrows.limitRow_shiftStart (htime _)] at h1
          exact h1
        simp only [htime]
        linarith [h2.1]
      · simp only [htime]
        linarith [h2.2]
    refine contMDiffOn_iff_contDiffOn.1 (hcomp.congr fun q hq => ?_)
    have h1 : q.1 ∈ φc.times := interior_subset hq.1.1
    simp only [Function.comp_apply, lrstRead, dite_eq_left h1]
  -- smoothness of `v^∞` on `O`
  have hsymm : ContMDiffOn (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hG₀ : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
      lrstChartFun φc (limitRowStarDensity R hR) q.1 (c'.symm q.2)) O := by
    have hk : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim))
        (𝓘(ℝ, ℝ).prod (𝓡 φc.dim)) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) => (q.1, c'.symm q.2)) O :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hsymm.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.1.2.1)
    have h2 := hheat.jointSmooth.comp hk fun q hq => by
      have h3 := abs_sub_lt_iff.1 (hOt2 q hq)
      exact ⟨⟨by linarith [h3.2], by linarith [h3.1]⟩, mem_univ _⟩
    exact contMDiffOn_iff_contDiffOn.1 h2
  -- `D.densityLimit = v^∞` on `O`
  have hF₀c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
      lrstChartFun φc D.densityLimit q.1 (c'.symm q.2)) O :=
    continuousOn_of_mapCInfConvergenceOnCompacts hOopen hOS (D.density_joint φc c' hc')
      (eventually_atTop.2 ⟨max N₀ M, fun j hj => (hFsm j hj).continuousOn⟩)
  have hid : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
      lrstChartFun φc D.densityLimit q.1 (c'.symm q.2))
      (fun q => lrstChartFun φc (limitRowStarDensity R hR) q.1 (c'.symm q.2)) O := by
    intro q hq
    have hr := hopen q.1 (hOt q hq)
    have hrw : q.1 ∈ Ioo b 0 := (hin q.1 (hOt q hq)).2
    have : BorelSpace φc.Carrier := borelSpace_borelOf _
    have := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 φc.dim) (φc.metric q.1)
    have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 φc.dim) (φc.metric q.1)
    have hV : IsOpen {y : EuclideanSpace ℝ (Fin φc.dim) | (q.1, y) ∈ O} :=
      hOopen.preimage (Continuous.prodMk_right q.1)
    have hU : IsOpen (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) :=
      c'.continuousOn.isOpen_inter_preimage c'.open_source hV
    have hmaps : MapsTo (fun z => (q.1, c' z)) (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) O :=
      fun z hz => hz.2
    have hpc : ContinuousOn (fun z => (q.1, c' z)) (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) :=
      continuousOn_const.prodMk (c'.continuousOn.mono inter_subset_left)
    have hc1 : ContinuousOn (fun z => D.densityLimit (φc.toSpaceTime (z, ⟨q.1, hr.1⟩)))
        (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) := by
      refine (hF₀c.comp hpc hmaps).congr fun z hz => ?_
      simp only [Function.comp_apply, lrstChartFun, dite_eq_left hr.1, c'.left_inv hz.1]
    have hc2 : ContinuousOn
        (fun z => limitRowStarDensity R hR (φc.toSpaceTime (z, ⟨q.1, hr.1⟩)))
        (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) := by
      refine (hG₀.continuousOn.comp hpc hmaps).congr fun z hz => ?_
      simp only [Function.comp_apply, lrstChartFun, dite_eq_left hr.1, c'.left_inv hz.1]
    have hEq := ofReal_eqOn_of_withDensity_eq hU hc1 hc2
      ((D.density_eq φc q.1 hr hrw).symm.trans
        (limitRowStarDensity_density_eq R hR b φc q.1 hr hrw))
    have hz : c'.symm q.2 ∈ c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O} := by
      refine ⟨c'.map_target hq.1.2.1, ?_⟩
      simp only [mem_preimage, mem_ofPred_eq, c'.right_inv hq.1.2.1]
      exact hq
    have hp : 0 < limitRowStarDensity R hR (φc.toSpaceTime (c'.symm q.2, ⟨q.1, hr.1⟩)) :=
      hpos _ ((hOS hq).2.2 hr.1)
    have h4 := eq_of_ofReal_eq_of_pos (hEq hz) hp
    simp only [lrstChartFun, dite_eq_left hr.1]
    exact h4
  -- uniform bounds of the joint kernel reads on `L`
  have hconvO : MapCInfConvergenceOnCompacts O
      (fun j (q : ℝ × EuclideanSpace ℝ (Fin φc.dim)) => if h : q.1 ∈ φc.times then
        (X (φ (κ (j + max N₀ M)))).kernel (X (φ (κ (j + max N₀ M)))).data.basepoint
          (X (φ (κ (j + max N₀ M)))).time
          (lrstSliceRead (D.map (j + max N₀ M)) φc c' q.1 h q.2)
          ((X (φ (κ (j + max N₀ M)))).time + q.1)
      else 0)
      (fun q => lrstChartFun φc (limitRowStarDensity R hR) q.1 (c'.symm q.2)) :=
    fun L' hL' hL'O p => MapCPConvergenceOn.shift
      (mapCPConvergenceOn_congr_limit hOopen hL'O hid
        (D.density_joint φc c' hc' L' hL' (hL'O.trans hOS) p)) (max N₀ M)
  obtain ⟨Cb, hCb0, hCb⟩ := MapCInfConvergenceOnCompacts.exists_iteratedFDeriv_bound hOopen
    (fun j => hFsm (j + max N₀ M) (by omega)) hG₀ hconvO hLc hLO
  -- the bound
  refine ⟨min η₁ (ε / 4), hη, fun p => ?_⟩
  obtain ⟨B, hB⟩ := hΘall p
  set Cp : ℝ := ∑ j ∈ Finset.range (p + 1), Cb j with hCp
  have hCp0 : 0 ≤ Cp := Finset.sum_nonneg fun j _ => hCb0 j
  have hCpj : ∀ j ≤ p, Cb j ≤ Cp := fun j hj =>
    Finset.single_le_sum (f := Cb) (fun i _ => hCb0 i) (Finset.mem_range.2 (by omega))
  set Dd : ℝ := max 1 B with hDd
  have hDd1 : 1 ≤ Dd := le_max_left _ _
  refine ⟨(p.factorial : ℝ) * Cp * Dd ^ p, ?_⟩
  filter_upwards [hB, eventually_ge_atTop (max N₀ M)] with i hBi hiN
  obtain ⟨U, hUo, hKU, Θ, hΘs, hΘmaps, hΘid, hΘb⟩ := hBi
  intro q hq r hr
  have hqη₁ : q ∈ Icc (-η₁) η₁ ×ˢ K :=
    ⟨⟨(neg_le_neg hηη₁).trans hq.1.1, hq.1.2.trans hηη₁⟩, hq.2⟩
  have hqU : q ∈ U := hKU hqη₁
  have hΘq : Θ q ∈ L := by
    refine ⟨hΘmaps hqη₁, ?_⟩
    change |(Θ q).1 - -a| ≤ min η₁ (ε / 4)
    rw [(hΘid q hqU).1, show -a + q.1 - -a = q.1 by ring]
    exact abs_le.2 hq.1
  set s := U ∩ Θ ⁻¹' O with hsdef
  have hs : IsOpen s := hΘs.continuousOn.isOpen_inter_preimage hUo hOopen
  have hqs : q ∈ s := ⟨hqU, hLO hΘq⟩
  set Gi : ℝ × EuclideanSpace ℝ (Fin φc.dim) → ℝ := fun q => if h : q.1 ∈ φc.times then
        (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
          (lrstSliceRead (D.map i) φc c' q.1 h q.2) ((X (φ (κ i))).time + q.1)
      else 0 with hGi
  have hGis : ContDiffOn ℝ ∞ Gi O := hFsm i hiN
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
      (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
        (D.map i (φc.toSpaceTime (c'.symm q.2, ⟨-a, ht.1⟩))) (-a + q.1)) =ᶠ[𝓝 q] Gi ∘ Θ := by
    filter_upwards [hs.mem_nhds hqs] with x hx
    have h1 := hΘid x hx.1
    have hT : (Θ x).1 ∈ φc.times := interior_subset hx.2.1.1
    simp only [hGi, Function.comp_apply, dite_eq_left hT, lrstSliceRead]
    rw [h1.2 hT, h1.1, htime, zero_add]
  rw [(heq.iteratedFDeriv ℝ r).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen r hs hqs]
  have hC : ∀ j, j ≤ r → ‖iteratedFDerivWithin ℝ j Gi O (Θ q)‖ ≤ Cp := by
    intro j hj
    rw [iteratedFDerivWithin_of_isOpen j hOopen (hLO hΘq)]
    have h1 := hCb j (i - max N₀ M) (Θ q) hΘq
    rw [Nat.sub_add_cancel hiN] at h1
    exact h1.trans (hCpj j (hj.trans hr))
  have hD : ∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDerivWithin ℝ j Θ s q‖ ≤ Dd ^ j := by
    intro j hj1 hj2
    rw [iteratedFDerivWithin_of_isOpen j hs hqs]
    calc ‖iteratedFDeriv ℝ j Θ q‖ ≤ B := hΘb q hqη₁ j hj1 (hj2.trans hr)
      _ ≤ Dd := le_max_right _ _
      _ ≤ Dd ^ j := le_self_pow₀ hDd1 (by omega)
  have hcomp := norm_iteratedFDerivWithin_comp_le hGis (hΘs.mono inter_subset_left)
    (n := r) (by exact_mod_cast le_top) hOopen.uniqueDiffOn hs.uniqueDiffOn
    (fun x hx => hx.2) hqs hC hD
  calc _ ≤ (r.factorial : ℝ) * Cp * Dd ^ r := hcomp
    _ ≤ (p.factorial : ℝ) * Cp * Dd ^ p :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hr) hCp0)
        (pow_le_pow_right₀ hDd1 hr) (by positivity) (by positivity)

end RicciFlow.Bamler.Structure
