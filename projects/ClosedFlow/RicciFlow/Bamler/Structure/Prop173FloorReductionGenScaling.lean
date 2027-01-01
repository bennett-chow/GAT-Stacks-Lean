/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorReductionGen
import RicciFlow.Bamler.Structure.Prop173FactorTenScaling

/-! # Parabolic rescaling of the factor-ten entropy statement in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_improve_rrm_10` (line 7078):
"after parabolic rescaling, we may assume `r = 1`".

`factorTenEntropyScaleScalingGen` proves the child `FactorTenEntropyScaleScalingStatementGen`
of `selectedFiberFloorReductionGen_of_children`. It is the proof of the dimension-four
`factorTenEntropyScaleScaling` with the two-scalar fiber replaced by the regular fiber
`y(s, ·)⁻¹(a)` of `n - 2` scalars and its intrinsic path distance `subsetPathEDist`, which
scales by `√c` (`subsetPathEDist_scaleMetric`). The coordinate values are unchanged, so the
fiber, its value and its regularity are the same sets and maps.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The explicit path length scales by `√c` under `g ↦ c g`. -/
theorem riemannianPathELength_scaleMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {c : ℝ} (hc : 0 < c) (γ : ℝ → M) (a b : ℝ) :
    riemannianPathELength (scaleMetric c hc g) γ a b =
      ENNReal.ofReal (Real.sqrt c) * riemannianPathELength g γ a b := by
  unfold riemannianPathELength
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  rw [scaleMetric_inner, Real.sqrt_mul hc.le, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- The intrinsic path distance in a subset scales by `√c` under `g ↦ c g`. -/
theorem subsetPathEDist_scaleMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {c : ℝ} (hc : 0 < c) (S : Set M) (x x' : M) :
    subsetPathEDist (scaleMetric c hc g) S x x' =
      ENNReal.ofReal (Real.sqrt c) * subsetPathEDist g S x x' := by
  have h0 : ENNReal.ofReal (Real.sqrt c) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
  simp only [subsetPathEDist, riemannianPathELength_scaleMetric g hc,
    ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]

end Metric

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The parabolic rescaling `r = 1` to every `r > 0`** of the factor-ten entropy
statement in dimension `n` (`Lem_improve_rrm_10`, "after parabolic rescaling, assume
`r = 1`"). -/
theorem factorTenEntropyScaleScalingGen (n : ℕ) :
    FactorTenEntropyScaleScalingStatementGen.{u} E n := by
  intro hUnit hdim hn Y η Λ hη hΛ
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨D, εbar, hD, hεbar, hεbar100, hεbarΛ, hchild⟩ := hUnit hdim hn Y η Λ hη hΛ
  refine ⟨D, εbar, hD, hεbar, hεbar100, hεbarΛ, ?_⟩
  intro ε hε X y s a q r B hr hB ha hreg hstart htime hsmooth hheat hN hrad hsplit hstatic
    hfib hfloor
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = r⁻¹ ^ 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = s + 100 * r ^ 2 := ⟨_, rfl⟩
  have hdivc : ∀ t : ℝ, t / c = t * r ^ 2 := by
    intro t
    rw [hcdef, div_eq_mul_inv, inv_pow, inv_inv]
  have htimeT : s = T + -100 / c := by
    rw [hdivc, hTdef]
    ring
  subst htimeT
  -- scalar facts
  have hr0 : r ≠ 0 := hr.ne'
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hcr : c * r ^ 2 = 1 := by rw [hcdef, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr0)]
  have hsqrt : Real.sqrt c = r⁻¹ := by rw [hcdef]; exact Real.sqrt_sq (inv_nonneg.mpr hr.le)
  have hscale : Real.sqrt c * r = 1 := by rw [hsqrt, inv_mul_cancel₀ hr0]
  have hτ : T + -100 / c = T - 100 * r ^ 2 := by rw [hdivc]; ring
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2, hεbar100]⟩
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε.1
  have hεr : 0 < ε⁻¹ * r ^ 2 := mul_pos hεinv hr2
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, splittingStart (T + -100 / c) ε r = a₀ := ⟨_, rfl⟩
  have ha' : a₀ = T - 100 * r ^ 2 - ε⁻¹ * r ^ 2 := by rw [← ha₀, splittingStart, hτ]
  rw [ha₀] at hreg hstart hsmooth hheat hN
  have hTend : T + -100 / c + 100 * r ^ 2 = T := by rw [hτ]; ring
  rw [hTend] at hreg htime
  have hab : a₀ < T := by rw [ha']; linarith
  have hτT : T + -100 / c < T := by rw [hτ]; linarith
  have haτ : a₀ < T + -100 / c := by rw [hτ, ha']; linarith
  have hJ : Icc a₀ T ⊆ X.domain.regular := hreg
  have hTc : T ∈ X.domain.carrier := X.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
  -- the regular pole and its kernel
  let Z := X.atRegularPole a₀ T hab hJ
  have hZK : IsEvolvingHeatKernel X.data.S.base.metric a₀ T Z.kernel := Z.isKernel
  have hrow : ∀ s t : ℝ, a₀ ≤ s → s < t → t ≤ T → ∀ p y : X.data.M,
      Z.kernel p t y s = X.kernel p t y s := fun s t has hst htT p y =>
    X.atRegularPole_kernel_eq a₀ T hab hJ hstart htime has hst htT p y
  have hg : MetricFamilyLocallySmoothOn Z.data.S.base.metric Z.kernelStart Z.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  let X' := Z.parabolicAtPole c hc hTc hab hg
  -- the clock
  have hτc : c * (T + -100 / c - T) = -100 := by
    rw [hdivc]; linear_combination (-100) * hcr
  have hkS : c * (a₀ - T) = splittingStart (-100) ε 1 := by
    rw [ha', splittingStart]; linear_combination (-(100 + ε⁻¹)) * hcr
  have hmaps : ∀ t ∈ Icc (splittingStart (-100) ε 1) (-100 + 1),
      T + t / c ∈ Icc a₀ (T + -100 / c + r ^ 2) := by
    intro t ht
    simp only [splittingStart, one_pow, mul_one, mem_Icc] at ht
    rw [hdivc, hdivc, ha']
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ht.1 hr2.le]
    · nlinarith [mul_le_mul_of_nonneg_right ht.2 hr2.le]
  have hcoord : rescaledSplittingCoordinates c T
      (splittingLinearAction B (poleShiftedCoordinates y (T + -100 / c) q)) =
      splittingLinearAction (Real.sqrt c • B)
        (poleShiftedCoordinates (fun j t x => y j (T + t / c) x) (-100) q) := by
    funext i t x
    simp only [rescaledSplittingCoordinates, splittingLinearAction, poleShiftedCoordinates,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hband : ∀ t ∈ Icc (splittingStart (T + -100 / c) ε r) (splittingEnd (T + -100 / c) ε r),
      conjugateKernelMeasure X.data.S.base.metric X.kernel (T + -100 / c) q t =
        conjugateKernelMeasure X.data.S.base.metric Z.kernel (T + -100 / c) q t := by
    intro t ht
    have hord := splitting_time_order (T := T + -100 / c) hε1.1 hε1.2 hr
    have ht1 : a₀ ≤ t := by rw [← ha₀]; exact ht.1
    exact (conjugateKernelMeasure_eq_of_kernel_row_eq X.data.S.base.metric
      (fun y => hrow t _ ht1 (ht.2.trans_lt hord.2) hτT.le q y)).symm
  refine le_of_le_of_eq (hchild ε hε X' (fun j t x => y j (T + t / c) x) (-100) a q
    (Real.sqrt c • B) ?_ ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfib ?_) ?_
  · -- the matrix
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr hc).ne') hB
  · -- the regular slab
    intro t ht
    change T + t / c ∈ X.domain.regular
    apply hJ
    simp only [splittingStart, one_pow, mul_one, mem_Icc] at ht
    rw [hdivc, ha']
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ht.1 hr2.le]
    · nlinarith [mul_le_mul_of_nonneg_right ht.2 hr2.le]
  · -- the kernel start
    change c * (a₀ - T) ≤ splittingStart (-100) ε 1
    exact hkS.le
  · -- the pole time
    change (-100 : ℝ) + 100 ≤ 0
    norm_num
  · -- smoothness of the coordinates
    intro j
    have hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun z : ℝ × X.data.M => (T + z.1 / c, z.2)) := by
      have hh : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun z : ℝ × X.data.M => (T + z.1 * c⁻¹, z.2)) :=
        (contMDiff_const.add (contMDiff_fst.mul contMDiff_const)).prodMk contMDiff_snd
      simpa only [div_eq_mul_inv] using hh
    exact (hsmooth j).comp hψ.contMDiffOn (fun z hz => ⟨hmaps z.1 hz.1, mem_univ _⟩)
  · -- the heat equation
    intro j s hs x
    have hs' := hmaps s hs
    have hold := hheat j (T + s / c) hs' x
    have hlin : HasDerivWithinAt (fun s : ℝ => T + s / c) (1 / c)
        (Icc (splittingStart (-100) ε 1) (-100 + 1)) s :=
      (((hasDerivAt_id' s).div_const c).const_add T).hasDerivWithinAt
    have hd := hold.comp s hlin (fun t ht => hmaps t ht)
    have hf2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (y j (T + s / c)) x := by
      have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j (T + s / c)) := by
        apply contMDiffOn_univ.mp
        exact (hsmooth j).comp (contMDiffOn_const.prodMk contMDiffOn_id)
          (fun _ _ => ⟨hs', mem_univ _⟩)
      exact (h1 x).of_le (by simp)
    have hlap := sliceLaplacian_rescaledMetricFamily X.data.S.base.metric c hc T s hf2
    change HasDerivWithinAt (fun s => y j (T + s / c) x)
      (sliceLaplacian (rescaledMetricFamily X.data.S.base.metric c hc T) s
        (y j (T + s / c)) x)
      (Icc (splittingStart (-100) ε 1) (-100 + 1)) s
    rw [hlap]
    exact hd.congr_deriv (by ring)
  · -- the entropy budget
    have he := pointedNashEntropy_parabolic_rescale hZK le_rfl haτ hτT.le c hc T q
    rw [hkS, hτc] at he
    change -Y ≤ pointedNashEntropy (rescaledMetricFamily X.data.S.base.metric c hc T)
      (rescaledKernel (Module.finrank ℝ E) Z.kernel c T) (splittingStart (-100) ε 1) (-100) q
    rw [he, pointedNashEntropy_eq_of_kernel_row_eq X.data.S.base.metric
      (fun y => hrow a₀ _ le_rfl haτ hτT.le q y)]
    exact hN
  · -- the curvature radius at the pole
    have hcr' := curvatureRadius_parabolicSolution X.data.S T c hc hTc (-100) q
    change ENNReal.ofReal 1 ≤ curvatureRadius (parabolicSolution X.data.S T c hc hTc) q (-100)
    rw [hcr', hsqrt]
    calc ENNReal.ofReal 1 = ENNReal.ofReal r⁻¹ * ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr0]
      _ ≤ _ := mul_le_mul' le_rfl hrad
  · -- strong splitting
    have hsZ : IsStrongSplittingMap X.data.S.base.metric Z.kernel (T + -100 / c) ε r q
        (splittingLinearAction B (poleShiftedCoordinates y (T + -100 / c) q)) :=
      hsplit.of_conjugateKernelMeasure_eq hband
    have h9 := hsZ.rescaled hc T hε1 hr
    rw [hτc, hscale, hcoord] at h9
    exact h9
  · -- almost staticity
    have hstZ : IsScaleNormalizedAlmostStatic X.data.S Z.kernel (T + -100 / c) ε r q :=
      hstatic.of_conjugateKernelMeasure_eq hband
    have h10 := hstZ.rescaled hc T hTc
    rw [hτc, hscale] at h10
    exact h10
  · -- the curvature floor on the intrinsic fiber ball
    refine ⟨hfloor.1, fun (p : X.data.M) hp hd => ?_⟩
    have hd' : ENNReal.ofReal (Real.sqrt c) * subsetPathEDist
        (X.data.S.base.metric (T + -100 / c)) (splitFiber y (T + -100 / c) a) q p <
        ENNReal.ofReal D :=
      (subsetPathEDist_scaleMetric (X.data.S.base.metric (T + -100 / c)) hc _ q p).symm.trans_lt
        hd
    rw [hsqrt] at hd'
    have hlt' : subsetPathEDist (X.data.S.base.metric (T + -100 / c))
        (splitFiber y (T + -100 / c) a) q p < ENNReal.ofReal (D * r) := by
      by_contra hge
      have h1 := mul_le_mul' (le_refl (ENNReal.ofReal r⁻¹)) (not_lt.mp hge)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
        show r⁻¹ * (D * r) = D by rw [mul_comm D r, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]]
        at h1
      exact (not_lt.mpr h1) hd'
    have hfl := hfloor.2 p hp hlt'
    have hcr' := curvatureRadius_parabolicSolution X.data.S T c hc hTc (-100) p
    change ENNReal.ofReal (1 / 2) ≤
      curvatureRadius (parabolicSolution X.data.S T c hc hTc) p (-100)
    rw [hcr', hsqrt]
    calc ENNReal.ofReal (1 / 2) = ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
          congr 1
          field_simp
      _ ≤ _ := mul_le_mul' le_rfl hfl
  · -- the conclusion at scale `Λ`
    have hε0 : ε ≠ 0 := hε.1.ne'
    have hεΛ : ε * Λ ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right hε.2 (sq_nonneg Λ)).trans hεbarΛ
    have hΛ2 : Λ ^ 2 ≤ ε⁻¹ := by
      calc Λ ^ 2 = (ε * Λ ^ 2) * ε⁻¹ := by field_simp
        _ ≤ 1 * ε⁻¹ := by gcongr
        _ = ε⁻¹ := one_mul _
    have hΛr : 0 < Λ * r := mul_pos (by linarith) hr
    have hasΛ : a₀ ≤ T + -100 / c - (Λ * r) ^ 2 := by
      rw [hτ, ha']
      nlinarith [mul_le_mul_of_nonneg_right hΛ2 hr2.le]
    have hltΛ : T + -100 / c - (Λ * r) ^ 2 < T + -100 / c := by
      have := pow_pos hΛr 2
      linarith
    have he := pointedNashEntropy_parabolic_rescale hZK hasΛ hltΛ hτT.le c hc T q
    have hΛc : c * (T + -100 / c - (Λ * r) ^ 2 - T) = -100 - Λ ^ 2 := by
      rw [hdivc]; linear_combination (-(100 + Λ ^ 2)) * hcr
    rw [hΛc, hτc] at he
    exact he.trans (pointedNashEntropy_eq_of_kernel_row_eq X.data.S.base.metric
      (fun y => hrow _ _ hasΛ hltΛ hτT.le q y))

/-- **The slicing and factor-ten layer in dimension `n` over two children**, with the
rescaling child proved. -/
theorem selectedFiberFloorReductionGen_of_selection_of_floor {n : ℕ}
    (hSel : SplitFiberGoodSelectionStatementGen.{u} E n)
    (hFloor : SplitFiberFloorOfImprovementStatementGen.{u} E n) :
    SelectedFiberFloorReductionStatementGen.{u} E n :=
  selectedFiberFloorReductionGen_of_children hSel (factorTenEntropyScaleScalingGen n) hFloor

end RicciFlow.Bamler.Structure
