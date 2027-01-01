/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingMeanValue

/-! # `SliceRowHessianSmallStatement` off the one-dimensional mean value case

Add-only siblings of `sliceRowHessianUniform_of_children` and
`sliceRowHessianSmall_of_children` (`LimitFromStrongSplittingHessianSmall.lean`) that use
the local mean value inequality only in the dimension `Module.finrank ℝ E` actually needed.
For `2 ≤ Module.finrank ℝ E` (every Proposition 17.3 consumer has dimension four) it is
proved (`local_mean_value_of_isCurvatureRadius`), so `SliceRowHessianSmallStatement E k`
rests only on `HeatHessianSubsolutionStatement`. The dimension-one case
`RicciFlowLocalMeanValueDimOneStatement` stays a named off-path child.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler
open scoped Manifold ContDiff ENNReal Topology

universe u uE

namespace RicciFlow.Bamler.Structure

/-- `RicciFlowLocalMeanValueStatement` at one fixed dimension `n`. -/
def RicciFlowLocalMeanValueAtStatement (n : ℕ) : Prop :=
  ∀ (A : ℝ), 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D), IsSolutionOn S →
    RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
  ∀ (x : M) (t₀ r : ℝ), IsCurvatureRadius S x t₀ r → Icc (t₀ - r ^ 2) t₀ ⊆ D.regular →
    MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀ →
  ∀ f : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f)
      (Icc (t₀ - r ^ 2) t₀ ×ˢ univ) →
    (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y, 0 ≤ f s y) →
    (∀ s ∈ Ioo (t₀ - r ^ 2) t₀, ∀ y ∈ riemannianBallOf (S.base.metric t₀) x r,
      deriv (fun s' => f s' y) s ≤
        sliceLaplacian S.base.metric s (f s) y + A * r⁻¹ ^ 2 * f s y) →
    ENNReal.ofReal (f t₀ x) ≤
      ENNReal.ofReal (C / (r ^ 2 *
        (sliceVolume S.base.metric t₀ (riemannianBallOf (S.base.metric t₀) x (r / 4))).toReal)) *
      ∫⁻ s in Icc (t₀ - r ^ 2) t₀, ∫⁻ y in riemannianBallOf (S.base.metric t₀) x r,
        ENNReal.ofReal (f s y) ∂sliceVolume S.base.metric s

/-- The frozen statement gives every fixed dimension. -/
theorem ricciFlowLocalMeanValueAt_of_frozen (h : RicciFlowLocalMeanValueStatement.{u, uE})
    (n : ℕ) : RicciFlowLocalMeanValueAtStatement.{u, uE} n :=
  h n

/-- **The local mean value inequality in every dimension `n ≥ 2`**, unconditionally. -/
theorem ricciFlowLocalMeanValueAt_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    RicciFlowLocalMeanValueAtStatement.{u, uE} n := by
  intro A hA
  refine ⟨curvatureScaleMeanValueConstant n A,
    (curvatureScaleMeanValueConstant_pos n A).le, ?_⟩
  intro E _ _ _ _ hE M _ _ _ _ _ D S hS _ x t₀ r hcr hreg _ f hf hf0 hsub
  subst hE
  exact local_mean_value_of_isCurvatureRadius hn hS hA hcr hreg f hf hf0 hsub

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩


/-- **Uniform smallness of the row Hessian on chart images of compacta** at time `T + t`,
over the three children. -/
theorem sliceRowHessianUniform_of_meanValueAt [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hMV : RicciFlowLocalMeanValueAtStatement.{u, uE} (Module.finrank ℝ E))
    (hHess : HeatHessianSubsolutionStatement.{u, uE})
    (hBall : SliceChartBallStatement.{u} E)
    {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {y : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {t : ℝ} (ht : t < 0)
    {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (hd : d = Module.finrank ℝ E)
    (L : SliceConvergence X φ t g) (a : Fin k) {K : Set N} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ K, rowHessNormSq (X (φ i)) (y (φ i)) t a (L.chart i z) ≤ ε := by
  obtain ⟨K', hK', ρ, hρ, hball⟩ := hBall Y X φ t d N g hd L K hK
  obtain ⟨r₀, hr₀, hrad⟩ := L.radius_lower K hK
  obtain ⟨η, hη, c, hc, hden⟩ := L.density_lower K' hK'
  obtain ⟨r, hr, hrr₀, hrρ, hrη⟩ : ∃ r : ℝ, 0 < r ∧ r < r₀ ∧ r ≤ ρ ∧ r ^ 2 ≤ η := by
    refine ⟨min (r₀ / 2) (min ρ (Real.sqrt η)),
      lt_min (by positivity) (lt_min hρ (Real.sqrt_pos.mpr hη)),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h1 : min (r₀ / 2) (min ρ (Real.sqrt η)) ≤ Real.sqrt η :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc min (r₀ / 2) (min ρ (Real.sqrt η)) ^ 2 ≤ Real.sqrt η ^ 2 :=
          pow_le_pow_left₀ (lt_min (by positivity) (lt_min hρ (Real.sqrt_pos.mpr hη))).le h1 2
      _ = η := Real.sq_sqrt hη.le
  obtain ⟨v, hv, hballr⟩ := hball r hr hrρ
  obtain ⟨Cb, hCb, hHessC⟩ := hHess (Module.finrank ℝ E)
  obtain ⟨Ca, hCa, hMVC⟩ := hMV Cb hCb
  have hnt : 0 < -t := neg_pos.mpr ht
  have hrt : 0 < r ^ 2 - t := by nlinarith [sq_nonneg r]
  have hB0 : 0 ≤ Ca / (r ^ 2 * v) * c⁻¹ := by positivity
  obtain ⟨e, he0, he1, het, hte, heB⟩ : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ e ≤ -t ∧
      -e⁻¹ < t - r ^ 2 ∧ Ca / (r ^ 2 * v) * c⁻¹ * e ≤ ε := by
    set B := Ca / (r ^ 2 * v) * c⁻¹ with hB
    set e := min (min (1 / 2) (-t)) (min ((r ^ 2 - t)⁻¹ / 2) (ε / (B + 1))) with he
    have he0 : 0 < e := lt_min (lt_min (by norm_num) hnt)
      (lt_min (half_pos (inv_pos.mpr hrt)) (div_pos hε (by linarith)))
    refine ⟨e, he0, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num)),
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have h1 : e < (r ^ 2 - t)⁻¹ := (min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self (inv_pos.mpr hrt)))
      have h2 := (lt_inv_comm₀ he0 hrt).mp h1
      linarith
    · have h1 : e ≤ ε / (B + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 hB0
      have h3 : B * (ε / (B + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      linarith
  have hφt := hφ.tendsto_atTop
  have hlimφ : Tendsto (fun i => (X (φ i)).tolerance) atTop (𝓝 0) := hlim.comp hφt
  have hev12 := hφt.eventually
    (LimitRow.eventually_hessian_lintegral_le hlim hy ⟨he0, he1⟩ hte (τ₁ := t) (by linarith))
  have hevδ1 : ∀ᶠ i in atTop, (X (φ i)).tolerance < -t := hlimφ.eventually (gt_mem_nhds hnt)
  have hevδ2 : ∀ᶠ i in atTop, (X (φ i)).tolerance < (r ^ 2 - t)⁻¹ :=
    hlimφ.eventually (gt_mem_nhds (inv_pos.mpr hrt))
  filter_upwards [hev12, hevδ1, hevδ2, hballr, hrad, hden]
    with i hi12 hiδ1 hiδ2 hiball hirad hiden z hz
  have hδ := (X (φ i)).tolerance_mem
  have horder := splitting_time_order (T := (X (φ i)).T) hδ.1 hδ.2 one_pos
  have hinvδ : r ^ 2 - t < (X (φ i)).tolerance⁻¹ := (lt_inv_comm₀ hδ.1 hrt).mp hiδ2
  have hlo : splittingStart (X (φ i)).T (X (φ i)).tolerance 1 < (X (φ i)).T + t - r ^ 2 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hhi : (X (φ i)).T + t < splittingEnd (X (φ i)).T (X (φ i)).tolerance 1 := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hcyl : Icc ((X (φ i)).T + t - r ^ 2) ((X (φ i)).T + t) ⊆
      Ioo (splittingStart (X (φ i)).T (X (φ i)).tolerance 1)
        (splittingEnd (X (φ i)).T (X (φ i)).tolerance 1) :=
    fun s hs => ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩
  have hcar : Icc (splittingStart (X (φ i)).T (X (φ i)).tolerance 1)
      (splittingEnd (X (φ i)).T (X (φ i)).tolerance 1) ⊆ (X (φ i)).D.carrier :=
    (Icc_subset_Icc le_rfl horder.2.le).trans (X (φ i)).window
  have hreg : Ioo (splittingStart (X (φ i)).T (X (φ i)).tolerance 1)
      (splittingEnd (X (φ i)).T (X (φ i)).tolerance 1) ⊆ (X (φ i)).D.regular :=
    (Ioo_subset_Ioo le_rfl horder.2.le).trans (X (φ i)).regularSlab
  obtain ⟨hfsm, hfsub⟩ := hHessC E rfl (X (φ i)).M (X (φ i)).D (X (φ i)).S
    (X (φ i)).isSolutionOn (X (φ i)).flow _ _ horder.1 hcar hreg
    ((X (φ i)).locallySmooth.mono le_rfl horder.2.le) (y (φ i) a) ((hy (φ i)).smooth a)
    ((hy (φ i)).heat a)
  have hcr : IsCurvatureRadius (X (φ i)).S (L.chart i z) ((X (φ i)).T + t) r :=
    isCurvatureRadius_of_lt (X (φ i)).S hr
      (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hrr₀).trans_le (hirad z hz))
  have hsub : ∀ s ∈ Ioo ((X (φ i)).T + t - r ^ 2) ((X (φ i)).T + t),
      ∀ x ∈ riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) r,
      deriv (fun s' => hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s' x) s ≤
        sliceLaplacian (X (φ i)).S.base.metric s
          (hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s) x +
          Cb * r⁻¹ ^ 2 * hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s x := by
    intro s hs x hx
    have hsI := hcyl (Ioo_subset_Icc_self hs)
    have h1 := hfsub s hsI x
    have h2 : Real.sqrt (normSq0S ((X (φ i)).S.base.metric s) x 4 ((X (φ i)).S.base.rm04 s x))
        ≤ r⁻¹ ^ 2 :=
      hcr.2 s (hcar (Ioo_subset_Icc_self hsI))
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, sq_nonneg r]⟩) x hx
    have h3 : 0 ≤ hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s x :=
      normSq0S_nonneg _ _ _ _
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 hCb) h3))
  have hMVi := hMVC E rfl (X (φ i)).M (X (φ i)).D (X (φ i)).S (X (φ i)).isSolutionOn
    (X (φ i)).flow (L.chart i z) ((X (φ i)).T + t) r hcr (hcyl.trans hreg)
    ((X (φ i)).locallySmooth.mono hlo.le (by linarith))
    (hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a))
    (hfsm.mono (prod_mono hcyl Subset.rfl)) (fun s _ x => normSq0S_nonneg _ _ _ _) hsub
  have : IsFiniteMeasure (sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t)) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      _
  have hvol : v ≤ (sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t)
      (riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z)
        (r / 4))).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (hiball z hz).2
  have hdiv : Ca / (r ^ 2 * (sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t)
      (riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z)
        (r / 4))).toReal) ≤ Ca / (r ^ 2 * v) :=
    div_le_div_of_nonneg_left hCa (by positivity) (mul_le_mul_of_nonneg_left hvol (sq_nonneg r))
  have htrans : ∫⁻ s in Icc ((X (φ i)).T + t - r ^ 2) ((X (φ i)).T + t),
      ∫⁻ x in riemannianBallOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z) r,
        ENNReal.ofReal (hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s x)
          ∂sliceVolume (X (φ i)).S.base.metric s ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Icc ((X (φ i)).T + t - r ^ 2) ((X (φ i)).T + t), ∫⁻ x,
        ENNReal.ofReal (hessFamilyNormSq (X (φ i)).S.base.metric (y (φ i) a) s x)
          ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T
            (X (φ i)).p s := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    refine (X (φ i)).lintegral_le_conjugate (hlo.le.trans hs.1) (by linarith [hs.2])
      ((X (φ i)).measurableSet_riemannianBallOf _ _ _) hc (fun x hx => ?_) _
      (fun x => normSq0S_nonneg _ _ _ _)
    obtain ⟨z', hz', rfl⟩ := (hiball z hz).1 hx
    have := hiden (s - ((X (φ i)).T + t)) ⟨by linarith [hs.1], by linarith [hs.2]⟩ z' hz'
    rwa [show (X (φ i)).T + t + (s - ((X (φ i)).T + t)) = s by ring] at this
  have hi12' := hi12 a
  rw [show (X (φ i)).T + (t - r ^ 2) = (X (φ i)).T + t - r ^ 2 by ring] at hi12'
  have hfin : ENNReal.ofReal (rowHessNormSq (X (φ i)) (y (φ i)) t a (L.chart i z)) ≤
      ENNReal.ofReal (Ca / (r ^ 2 * v) * c⁻¹ * e) := by
    calc ENNReal.ofReal (rowHessNormSq (X (φ i)) (y (φ i)) t a (L.chart i z))
        ≤ _ := hMVi
      _ ≤ ENNReal.ofReal (Ca / (r ^ 2 * v)) * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal e) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hdiv) (htrans.trans (mul_le_mul' le_rfl hi12'))
      _ = ENNReal.ofReal (Ca / (r ^ 2 * v) * c⁻¹ * e) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ← ENNReal.ofReal_mul (by positivity),
            mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp (hfin.trans (ENNReal.ofReal_le_ofReal heB))

/-- **`SliceRowHessianSmallStatement`, over the three children.** The uniform bound
`|∇²yᵢ|² ≤ ε` on `chart i '' K` integrates to `≤ ε` against the probability measure `ν`. -/
theorem sliceRowHessianSmall_of_meanValueAt [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hMV : RicciFlowLocalMeanValueAtStatement.{u, uE} (Module.finrank ℝ E))
    (hHess : HeatHessianSubsolutionStatement.{u, uE})
    (hBall : SliceChartBallStatement.{u} E) :
    SliceRowHessianSmallStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L a K hK ε hε
  have hunif := sliceRowHessianUniform_of_meanValueAt hMV hHess hBall hlim hy hφ ht hd L a hK hε
  have hnt : 0 < -t := neg_pos.mpr ht
  have hev : ∀ᶠ i in atTop, (X (φ i)).tolerance < (-t)⁻¹ :=
    (hlim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (inv_pos.mpr hnt))
  filter_upwards [hunif, L.exhausts K hK, hev] with i hi hiK hiδ
  have hδ := (X (φ i)).tolerance_mem
  have hinv : -t < (X (φ i)).tolerance⁻¹ := (lt_inv_comm₀ hδ.1 hnt).mp hiδ
  have has : splittingStart (X (φ i)).T (X (φ i)).tolerance 1 ≤ (X (φ i)).T + t := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have : IsProbabilityMeasure (conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K
      (X (φ i)).T (X (φ i)).p ((X (φ i)).T + t)) :=
    (X (φ i)).heatKernel.isProbabilityMeasure_conjugate has (by linarith) le_rfl _
  have hAm : MeasurableSet (L.chart i '' K) :=
    (hK.image_of_continuousOn ((L.chart_smooth i).continuousOn.mono hiK)).isClosed.measurableSet
  calc ∫⁻ x in L.chart i '' K, ENNReal.ofReal (rowHessNormSq (X (φ i)) (y (φ i)) t a x)
        ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T (X (φ i)).p
          ((X (φ i)).T + t)
      ≤ ∫⁻ _ in L.chart i '' K, ENNReal.ofReal ε
        ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T (X (φ i)).p
          ((X (φ i)).T + t) :=
        setLIntegral_mono' hAm fun x hx => by
          obtain ⟨z, hz, rfl⟩ := hx
          exact ENNReal.ofReal_le_ofReal (hi z hz)
    _ = ENNReal.ofReal ε * conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K
          (X (φ i)).T (X (φ i)).p ((X (φ i)).T + t) (L.chart i '' K) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal ε * 1 := mul_le_mul' le_rfl prob_le_one
    _ = ENNReal.ofReal ε := mul_one _

/-- **`SliceRowHessianSmallStatement` in dimension `≥ 2`**, over the Hessian subsolution
inequality alone (the chart-ball child is `sliceChartBall`). -/
theorem sliceRowHessianSmall_of_subsolution_of_two_le [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (h2 : 2 ≤ Module.finrank ℝ E) (hB : HeatHessianSubsolutionStatement.{u, uE}) :
    SliceRowHessianSmallStatement.{u} E k :=
  sliceRowHessianSmall_of_meanValueAt (ricciFlowLocalMeanValueAt_of_two_le h2) hB
    sliceChartBall

end RicciFlow.Bamler.Structure
