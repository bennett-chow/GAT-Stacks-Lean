/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FactorTenEntropy
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Structure.StrongSplittingScaling
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScalingGeometry
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.ModelChange

/-! # Parabolic rescaling of the factor-ten entropy statement to `r = 1`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_improve_rrm_10`
(line 7078): "after parabolic rescaling, we may assume `r = 1`".

`factorTenEntropyScaleScaling` proves `FactorTenEntropyScaleScalingStatement`. A row at
scale `r` with fiber time `t` is sent to the unit row obtained from
`X.atRegularPole (splittingStart t ε r) (t + 100 r²)` by `parabolicAtPole` with
`c = r⁻²`. The fiber time becomes `-100`. The coordinate values are unchanged, so the
levels stay in `(-1, 1)`. The factor `r⁻¹` goes into the matrix `B`, and the fiber
weight is taken to be zero. The intrinsic fiber distance scales by `r⁻¹`.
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

section Congruence
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Strong splitting depends on the kernel only through the conjugate measures of the
pole on the splitting band. -/
theorem IsStrongSplittingMap.of_conjugateKernelMeasure_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K L : KernelFunction M}
    {T ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T ε r p y)
    (h : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r),
      conjugateKernelMeasure g K T p t = conjugateKernelMeasure g L T p t) :
    IsStrongSplittingMap g L T ε r p y := by
  refine ⟨hy.smooth, hy.heat, ?_, ?_⟩
  · intro i j
    calc splittingGramError g L T ε r p y i j = splittingGramError g K T ε r p y i j := by
          unfold splittingGramError
          congr 1
          apply setLIntegral_congr_fun measurableSet_Icc
          intro t ht
          simp only [h t ht]
      _ ≤ _ := hy.gram i j
  · intro i t ht
    rw [← h t ht]
    exact hy.mean i t ht

/-- The scale-normalized almost-static condition depends on the kernel only through
the conjugate measures of the pole on the splitting band. -/
theorem IsScaleNormalizedAlmostStatic.of_conjugateKernelMeasure_eq
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K L : KernelFunction M}
    {T ε r : ℝ} {p : M} (hS : IsScaleNormalizedAlmostStatic S K T ε r p)
    (h : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r),
      conjugateKernelMeasure S.base.metric K T p t =
        conjugateKernelMeasure S.base.metric L T p t) :
    IsScaleNormalizedAlmostStatic S L T ε r p := by
  refine ⟨hS.epsilon_pos, hS.epsilon_lt_one, hS.radius_pos, hS.time_domain, ?_, ?_,
    hS.scalar_lower⟩
  · calc staticRicciEnergy S.base.metric L T ε r p =
          staticRicciEnergy S.base.metric K T ε r p := by
          unfold staticRicciEnergy
          congr 1
          apply setLIntegral_congr_fun measurableSet_Icc
          intro t ht
          simp only [h t ht]
      _ ≤ _ := hS.ricci_energy
  · intro t ht
    rw [← h t ht]
    exact hS.scalar_upper t ht

end Congruence

section Metric

/-- Changing the model by a linear equivalence commutes with constant scaling. -/
theorem transContinuousLinearEquiv_scaleMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (G : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) (c : ℝ) (hc : 0 < c) :
    (scaleMetric c hc G).transContinuousLinearEquiv e =
      scaleMetric c hc (G.transContinuousLinearEquiv e) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [SmoothRiemannianMetric.transContinuousLinearEquiv_inner, scaleMetric_inner,
    SmoothRiemannianMetric.transContinuousLinearEquiv_inner]
  exact scaleMetric_inner c hc G x _ _

/-- The induced metric on a regular level commutes with constant scaling. -/
theorem regularLevelMetric_scaleMetric
    {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (G : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    regularLevelMetric (scaleMetric c hc G) hf s hreg =
      scaleMetric c hc (regularLevelMetric G hf s hreg) := by
  intro _ _
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner]
  rfl

/-- The intrinsic distance of a second regular level inside a first regular level
scales by `√c` when the ambient metric is multiplied by `c`. -/
theorem regularLevelTwo_edist_of_eq_scaleMetric
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (G G' : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (hG : G' = scaleMetric c hc G)
    {f k : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    ∀ (hk : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : M // f x = s} => k x.1)) (b : ℝ)
      (hbreg : ∀ x : {x : M // f x = s}, k x.1 = b →
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
          (fun x : {x : M // f x = s} => k x.1) x ≠ 0),
    let _ := regularLevelChartedSpace hk b hbreg
    let _ := regularLevelIsManifold hk b hbreg
    ∀ q p : {x : {x : M // f x = s} // k x.1 = b},
      riemannianEDistOf (regularLevelMetric (regularLevelMetric G' hf s hreg) hk b hbreg)
          q p =
        ENNReal.ofReal (Real.sqrt c) *
          riemannianEDistOf (regularLevelMetric (regularLevelMetric G hf s hreg) hk b hbreg)
            q p := by
  intro _ _ hk b hbreg _ _ q p
  subst hG
  have h1 : regularLevelMetric (scaleMetric c hc G) hf s hreg =
      scaleMetric c hc (regularLevelMetric G hf s hreg) :=
    regularLevelMetric_scaleMetric G c hc hf s hreg
  have h2 : regularLevelMetric (scaleMetric c hc (regularLevelMetric G hf s hreg)) hk b hbreg =
      scaleMetric c hc (regularLevelMetric (regularLevelMetric G hf s hreg) hk b hbreg) :=
    regularLevelMetric_scaleMetric _ c hc hk b hbreg
  rw [h1, h2, edistOf_scale]

end Metric

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The parabolic rescaling `r = 1` to every `r > 0`** of the factor-ten entropy
statement (`Lem_improve_rrm_10`, "after parabolic rescaling, assume `r = 1`"). -/
theorem factorTenEntropyScaleScaling : FactorTenEntropyScaleScalingStatement.{u} E := by
  intro hUnit hdim Y η Λ hη hΛ
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨D, εbar, hD, hεbar, hεbar100, hεbarΛ, hchild⟩ := hUnit hdim Y η Λ hη hΛ
  refine ⟨D, εbar, hD, hεbar, hεbar100, hεbarΛ, ?_⟩
  intro ε hε X e y w T₀ L g
  rintro ⟨time, time_mem, first, first_mem, second, second_mem, firstSmooth, secondSmooth,
    firstRegular, nonempty, secondRegular, energy_lt⟩
  intro _ _ gL hhL _ _ gFiber q r B hr hB hreg hstart htime hsmooth hheat hN hrad hsplit
    hstatic hfloor
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = r⁻¹ ^ 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = time + 100 * r ^ 2 := ⟨_, rfl⟩
  have hdivc : ∀ t : ℝ, t / c = t * r ^ 2 := by
    intro t
    rw [hcdef, div_eq_mul_inv, inv_pow, inv_inv]
  have htimeT : time = T + -100 / c := by
    rw [hdivc, hTdef]
    ring
  subst htimeT
  dsimp only at hreg hstart htime hsmooth hheat hN hrad hsplit hstatic ⊢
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
  obtain ⟨a, ha⟩ : ∃ a, splittingStart (T + -100 / c) ε r = a := ⟨_, rfl⟩
  have ha' : a = T - 100 * r ^ 2 - ε⁻¹ * r ^ 2 := by rw [← ha, splittingStart, hτ]
  rw [ha] at hreg hstart hsmooth hheat hN
  have hTend : T + -100 / c + 100 * r ^ 2 = T := by rw [hτ]; ring
  rw [hTend] at hreg htime
  have hab : a < T := by rw [ha']; linarith
  have hτT : T + -100 / c < T := by rw [hτ]; linarith
  have haτ : a < T + -100 / c := by rw [hτ, ha']; linarith
  have hJ : Icc a T ⊆ X.domain.regular := hreg
  have hTc : T ∈ X.domain.carrier := X.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
  -- the regular pole and its kernel
  let Z := X.atRegularPole a T hab hJ
  have hZK : IsEvolvingHeatKernel X.data.S.base.metric a T Z.kernel := Z.isKernel
  have hrow : ∀ s t : ℝ, a ≤ s → s < t → t ≤ T → ∀ p y : X.data.M,
      Z.kernel p t y s = X.kernel p t y s := fun s t has hst htT p y =>
    X.atRegularPole_kernel_eq a T hab hJ hstart htime has hst htT p y
  have hg : MetricFamilyLocallySmoothOn Z.data.S.base.metric Z.kernelStart Z.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  let X' := Z.parabolicAtPole c hc hTc hab hg
  -- the clock
  have hτc : c * (T + -100 / c - T) = -100 := by
    rw [hdivc]; linear_combination (-100) * hcr
  have hkS : c * (a - T) = splittingStart (-100) ε 1 := by
    rw [ha', splittingStart]; linear_combination (-(100 + ε⁻¹)) * hcr
  have hmaps : ∀ t ∈ Icc (splittingStart (-100) ε 1) (-100 + 1),
      T + t / c ∈ Icc a (T + -100 / c + r ^ 2) := by
    intro t ht
    simp only [splittingStart, one_pow, mul_one, mem_Icc] at ht
    rw [hdivc, hdivc, ha']
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ht.1 hr2.le]
    · nlinarith [mul_le_mul_of_nonneg_right ht.2 hr2.le]
  have hcoord : rescaledSplittingCoordinates c T
      (splittingLinearAction B (poleShiftedCoordinates y (T + -100 / c) q.1.1)) =
      splittingLinearAction (Real.sqrt c • B)
        (poleShiftedCoordinates (fun j t x => y j (T + t / c) x) (-100) q.1.1) := by
    funext i t x
    simp only [rescaledSplittingCoordinates, splittingLinearAction, poleShiftedCoordinates,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hband : ∀ t ∈ Icc (splittingStart (T + -100 / c) ε r) (splittingEnd (T + -100 / c) ε r),
      conjugateKernelMeasure X.data.S.base.metric X.kernel (T + -100 / c) q.1.1 t =
        conjugateKernelMeasure X.data.S.base.metric Z.kernel (T + -100 / c) q.1.1 t := by
    intro t ht
    have hord := splitting_time_order (T := T + -100 / c) hε1.1 hε1.2 hr
    have ht1 : a ≤ t := by rw [← ha]; exact ht.1
    exact (conjugateKernelMeasure_eq_of_kernel_row_eq X.data.S.base.metric
      (fun y => hrow t _ ht1 (ht.2.trans_lt hord.2) hτT.le q.1.1 y)).symm
  refine le_of_le_of_eq (hchild ε hε X' e (fun j t x => y j (T + t / c) x) (fun _ _ => 0)
    (-100 + 3 / 2) 1 ⟨-100, by norm_num, first, first_mem, second, second_mem, firstSmooth,
      secondSmooth, firstRegular, nonempty, secondRegular, by simp⟩ q (Real.sqrt c • B)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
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
    change c * (a - T) ≤ splittingStart (-100) ε 1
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
    have he := pointedNashEntropy_parabolic_rescale hZK le_rfl haτ hτT.le c hc T q.1.1
    rw [hkS, hτc] at he
    change -Y ≤ pointedNashEntropy (rescaledMetricFamily X.data.S.base.metric c hc T)
      (rescaledKernel (Module.finrank ℝ E) Z.kernel c T) (splittingStart (-100) ε 1) (-100)
      q.1.1
    rw [he, pointedNashEntropy_eq_of_kernel_row_eq X.data.S.base.metric
      (fun y => hrow a _ le_rfl haτ hτT.le q.1.1 y)]
    exact hN
  · -- the curvature radius at the pole
    have hcr' := curvatureRadius_parabolicSolution X.data.S T c hc hTc (-100) q.1.1
    change ENNReal.ofReal 1 ≤
      curvatureRadius (parabolicSolution X.data.S T c hc hTc) q.1.1 (-100)
    rw [hcr', hsqrt]
    calc ENNReal.ofReal 1 = ENNReal.ofReal r⁻¹ * ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr0]
      _ ≤ _ := mul_le_mul' le_rfl hrad
  · -- strong splitting
    have hsZ : IsStrongSplittingMap X.data.S.base.metric Z.kernel (T + -100 / c) ε r q.1.1
        (splittingLinearAction B (poleShiftedCoordinates y (T + -100 / c) q.1.1)) :=
      hsplit.of_conjugateKernelMeasure_eq hband
    have h9 := hsZ.rescaled hc T hε1 hr
    rw [hτc, hscale, hcoord] at h9
    exact h9
  · -- almost staticity
    have hstZ : IsScaleNormalizedAlmostStatic X.data.S Z.kernel (T + -100 / c) ε r q.1.1 :=
      hstatic.of_conjugateKernelMeasure_eq hband
    have h10 := hstZ.rescaled hc T hTc
    rw [hτc, hscale] at h10
    exact h10
  · -- the curvature floor on the intrinsic fiber ball
    intro p hp
    have hmet : (X'.data.S.base.metric (-100)).transContinuousLinearEquiv e =
        scaleMetric c hc ((X.data.S.base.metric (T + -100 / c)).transContinuousLinearEquiv e) :=
      transContinuousLinearEquiv_scaleMetric (X.data.S.base.metric (T + -100 / c)) e c hc
    have hd := regularLevelTwo_edist_of_eq_scaleMetric
      ((X.data.S.base.metric (T + -100 / c)).transContinuousLinearEquiv e)
      ((X'.data.S.base.metric (-100)).transContinuousLinearEquiv e) hc hmet
      firstSmooth first firstRegular hhL second secondRegular q p
    have hlt : ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf gFiber q p <
        ENNReal.ofReal D := hd.symm.trans_lt hp
    rw [hsqrt] at hlt
    have hlt' : riemannianEDistOf gFiber q p < ENNReal.ofReal (D * r) := by
      by_contra hge
      have h1 := mul_le_mul' (le_refl (ENNReal.ofReal r⁻¹)) (not_lt.mp hge)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
        show r⁻¹ * (D * r) = D by rw [mul_comm D r, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]]
        at h1
      exact (not_lt.mpr h1) hlt
    have hfl := hfloor p hlt'
    have hcr' := curvatureRadius_parabolicSolution X.data.S T c hc hTc (-100) p.1.1
    change ENNReal.ofReal (1 / 2) ≤
      curvatureRadius (parabolicSolution X.data.S T c hc hTc) p.1.1 (-100)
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
    have hasΛ : a ≤ T + -100 / c - (Λ * r) ^ 2 := by
      rw [hτ, ha']
      nlinarith [mul_le_mul_of_nonneg_right hΛ2 hr2.le]
    have hltΛ : T + -100 / c - (Λ * r) ^ 2 < T + -100 / c := by
      have := pow_pos hΛr 2
      linarith
    have he := pointedNashEntropy_parabolic_rescale hZK hasΛ hltΛ hτT.le c hc T q.1.1
    have hΛc : c * (T + -100 / c - (Λ * r) ^ 2 - T) = -100 - Λ ^ 2 := by
      rw [hdivc]; linear_combination (-(100 + Λ ^ 2)) * hcr
    rw [hΛc, hτc] at he
    exact he.trans (pointedNashEntropy_eq_of_kernel_row_eq X.data.S.base.metric
      (fun y => hrow _ _ hasΛ hltΛ hτT.le q.1.1 y))

end RicciFlow.Bamler.Structure
