/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedStopPrefix
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedStopContinuity
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFullPassingClosed
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointAssembly

/-! # The endpoint at a failing point for `k` coordinates

Bamler III, arXiv:2009.03243v2, `Prop_Transformation_Theorem` at the stopping radius. This
file proves `SplitChargedStopEndpointStatementGen` (`splitChargedStopEndpointGen`), porting
`originalStoppingPairEndpoint_of_gram_improvement` from `Fin 2` to `k = n - 2` coordinates.

A failing point has a radius `rb < rmin` with positive defect. The defect is continuous on
`[rb, 1/10]` (`ClosedUnitRicciSource.continuousOn_splitStoppingDefectGen`), so it has a last
nonnegative radius `ρ`, with strict passage above it. The top reserve, the closed endpoint
theorem, the strict Gram improvement `splitStoppingGramImprovementGen` and strict continuation
below a scale give the normalized branch on `(ρ, 1]`, closed at `ρ`. The transformed prefix
bounds follow from `splitPrefixJacobianGen_half_age_ge_of_strong` and
`splitPrefixJacobianGen_linearAction_lowerTriangular`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The endpoint for `k = n - 2` coordinates.** -/
theorem splitChargedStopEndpointGen (n : ℕ) : SplitChargedStopEndpointStatementGen.{u} E n := by
  intro hdim hn A G
  obtain ⟨ηi, hηi, himp⟩ := splitStoppingGramImprovementGen.{u} n hdim hn A G
  obtain ⟨ηt, hηt, -, htop⟩ :=
    exists_strict_normalizedSplittingGram_on_upper_range.{uE, uE, u} n
  obtain ⟨ηc, hηc, -, hclosed⟩ :=
    exists_closed_strong_normalizedSplittingGram_at_endpoint.{uE, uE, u} n
  set C := max (detPerturbationConstant (n - 2)) 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  set ηp : ℝ := 1 / (16 * C * ((n - 2 : ℕ) : ℝ) ^ 2 + 1) with hηpdef
  have hden : 0 < 16 * C * ((n - 2 : ℕ) : ℝ) ^ 2 + 1 := by positivity
  have hηp : 0 < ηp := by positivity
  let η₀ := min (min ηi ηt) (min ηc (min (1 / 24) ηp))
  have hη₀i : η₀ ≤ ηi := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀t : η₀ ≤ ηt := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀c : η₀ ≤ ηc := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀24 : η₀ ≤ 1 / 24 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₀p : η₀ ≤ ηp := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η₀, lt_min (lt_min hηi hηt) (lt_min hηc (lt_min (by norm_num) hηp)), ?_⟩
  intro η hη
  have hη24 : η ≤ 1 / 24 := hη.2.trans hη₀24
  have hsmall : 16 * C * ((n - 2 : ℕ) : ℝ) ^ 2 * η ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hη.2.trans hη₀p) hden.le
    rw [hηpdef, mul_one_div_cancel hden.ne'] at h
    nlinarith only [h, hη.1]
  obtain ⟨σ₀, hσ₀, himp⟩ := himp η ⟨hη.1, hη.2.trans hη₀i⟩
  refine ⟨min σ₀ (1 / 2), lt_min hσ₀ (by norm_num), ?_⟩
  intro σ hσ
  have hσ2 : σ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩
  obtain ⟨rmin, hrmin, δi, hδi, himp⟩ := himp σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩
  refine ⟨rmin, hrmin, ?_⟩
  have hrmin1 : rmin < 1 := hrmin.2.trans_lt (by norm_num)
  have hL : 1 ≤ rmin⁻¹ := (one_le_inv₀ hrmin.1).mpr hrmin1.le
  obtain ⟨δt, hδt, hδtη, htop⟩ := htop η hη.1 (hη.2.trans hη₀t) rmin⁻¹ hL
  let γ := min (1 / 10 : ℝ) δt
  have hγ : γ ∈ Ioc (0 : ℝ) (1 / 10) := ⟨lt_min (by norm_num) hδt, min_le_left _ _⟩
  have hγt : γ ≤ δt := min_le_right _ _
  have hγη : γ ≤ η := hγt.trans (hδtη.trans (by linarith only [hη.1]))
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ.1
  have hMpos : 0 < 2 + γ⁻¹ := by linarith only [hγinv]
  obtain ⟨δs, hδs, hshift⟩ := splitShiftedStrongSplittingStatementGen.{u} n hdim hn A G γ hγ
  let δ₀ := min (min δi δs) (2 + γ⁻¹)⁻¹
  refine ⟨δ₀, lt_min (lt_min hδi hδs) (inv_pos.mpr hMpos), ?_⟩
  intro X δ y hrow hδ t ht q hq hfail
  obtain ⟨htime, hδpos, hδ14, ha, hJ, hN, hy, -, hstatic⟩ := hrow
  have hδi' : δ ∈ Ioc (0 : ℝ) δi :=
    ⟨hδpos, hδ.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδs' : δ ∈ Ioc (0 : ℝ) δs :=
    ⟨hδpos, hδ.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδM : δ ≤ (2 + γ⁻¹)⁻¹ := hδ.trans (min_le_right _ _)
  let g := X.data.S.base.metric
  let z := poleShiftedCoordinates y t q
  have hz := hshift X htime δ hδs' ha hJ hN hstatic y hy t ht q hq
  have himp' := himp X htime δ hδi' ha hJ hN hstatic y hy t ht q hq
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hδinv : 2 + γ⁻¹ ≤ δ⁻¹ := by simpa only [inv_inv] using inv_anti₀ hδpos hδM
  have hinv4 : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδpos]
    linarith only [hδ14]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have hs₀ : splittingStart t γ 1 = t - γ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have has : X.kernelStart ≤ splittingStart t γ 1 := by
    rw [hs₀]
    linarith only [haδ, hδinv, ht.1]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hband : Icc (-3 : ℝ) (-1) ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hinv4, hδ14]
  have hfull : Icc (splittingStart t γ 1) t ⊆
      Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    rw [hs₀] at hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hδinv, ht.1, ht.2, hδ14]
  have hzs (i : Fin (n - 2)) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z i)) (Icc (splittingStart t γ 1) t ×ˢ univ) :=
    ((hy.smooth i).mono (prod_mono hfull Subset.rfl)).sub contMDiffOn_const
  have hzh (i : Fin (n - 2)) (v : ℝ) (hv : v ∈ Icc (splittingStart t γ 1) t)
      (x : X.data.M) :
      HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x)
        (Icc (splittingStart t γ 1) t) v := by
    have h := ((hy.heat i v (hfull hv) x).mono hfull).sub_const (y i t q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g v) (y i t q)
      (fun _ => (splitting_component_contMDiff (hy.smooth i) (hfull hv)).mdifferentiableAt
        (by simp)) x).symm
  have hreg : Ioo (splittingStart t γ 1) t ⊆ X.domain.regular := fun v hv =>
    hJ ⟨has.trans hv.1.le, hv.2.le.trans ht0⟩
  have hcar : Icc (splittingStart t γ 1) t ⊆ X.domain.carrier := fun v hv =>
    X.domain.regular_subset (hJ ⟨has.trans hv.1, hv.2.trans ht0⟩)
  have htop' := htop γ hγ.1 hγt E E X.data.M 𝓘(ℝ, E) hdim X.data.S X.data.isSolution
    X.kernel X.kernelStart 0 t 1 hK hg has ht0 one_pos hreg hcar q (n - 2) z hzs hzh hz
  -- the failing radius and the last nonnegative radius
  obtain ⟨rb, hrb, hbad⟩ : ∃ rb ∈ Ioo (0 : ℝ) rmin, 0 < splitStoppingDefectGen X y t q σ rb := by
    by_contra hcon
    push Not at hcon
    exact hfail hcon
  have hrb10 : rb ≤ 1 / 10 := hrb.2.le.trans hrmin.2
  have hwin : Icc (t - (1 / 10 : ℝ) ^ 2) (t - σ * rb ^ 2) ⊆
      Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    have hσr : 0 ≤ σ * rb ^ 2 := mul_nonneg hσ.1.le (sq_nonneg rb)
    refine hband ⟨?_, ?_⟩
    · nlinarith only [hv.1, ht.1]
    · linarith only [hv.2, ht.2, hσr]
  have hcont := X.continuousOn_splitStoppingDefectGen y htime hJ hσ2 hrb.1 hrb10
    (by nlinarith only [haδ, hinv4, ht.1]) ht0
    (fun i => (hy.smooth i).mono (prod_mono hwin Subset.rfl)) q
  obtain ⟨ρ, hρI, hρnn, hρneg⟩ := exists_last_nonneg_of_continuousOn hrb10 hcont hbad
  have hρpos : 0 < ρ := hrb.1.trans_le hρI.1
  have hρ1 : ρ < 1 := hρI.2.trans_lt (by norm_num)
  have hclosed' := hclosed η hη.1 (hη.2.trans hη₀c) γ hγ.1 (hγt.trans hδtη) E E X.data.M
    𝓘(ℝ, E) hdim X.data.S X.data.isSolution X.kernel X.kernelStart 0 t ρ 1 hK hg has ht0
    hρpos hρ1.le hreg hcar q (n - 2) z hzs hzh hz
  -- the continuation in the radius
  have hWρ : ∀ r ∈ Ioc ρ 1, ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η ≤ B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ ≤
        10 * Real.rpow (r / 1) (-η) := by
    have htopW : ∀ r ∈ Ioc rmin 1, ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
        IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
        (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
        (∀ i, 1 - η ≤ B i i) ∧
        ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ ≤
          10 * Real.rpow (r / 1) (-η) := by
      intro r hr
      obtain ⟨B, hB, -, herr, hdiag, hnorm⟩ :=
        htop' r ⟨by rw [one_div, inv_inv]; exact hr.1.le, hr.2⟩
      exact ⟨B, hB, fun i j => (herr i j).le, fun i => (hdiag i).le, hnorm.le⟩
    by_cases hρr : ρ ≤ rmin
    · refine weak_branch_of_closed_endpoint_and_strict_improvement
        (W := fun r => ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
          IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
          (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
          (∀ i, 1 - η ≤ B i i) ∧
          ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ ≤
            10 * Real.rpow (r / 1) (-η))
        (P := fun r => ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
          IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
          IsStrongSplittingMap g X.kernel t η r q (splittingLinearAction B z) ∧
          (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
          (∀ i, 1 - η < B i i) ∧
          ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η))
        (Q := fun r => ∃ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
          IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
          (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j < η) ∧
          (∀ i, 1 - η < B i i) ∧
          ‖Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B‖ <
            10 * Real.rpow (r / 1) (-η))
        hρr htopW ?closed ?imp ?below
      case closed =>
        intro s hs hW r hr
        obtain ⟨-, As, -, -, -, -, -, -, hbr⟩ := hclosed' s ⟨hs.1, hs.2.trans_lt hrmin1⟩ hW
        obtain ⟨B, hB, hstr, herr, hdiag, hnorm, -⟩ := hbr r hr
        exact ⟨B, hB, hstr, herr, hdiag, by simpa only [div_one] using hnorm⟩
      case imp =>
        intro s hs hP
        have hspos : 0 < s := hρpos.trans hs.1
        obtain ⟨B, hB, herr, hdiag, hnorm⟩ := himp' s ⟨hspos, hs.2⟩
          (fun r' hr' => (hρneg r' ⟨hs.1.trans_le hr'.1, hr'.2⟩).le) hP
        exact ⟨B, hB, herr, hdiag, by simpa only [div_one] using hnorm⟩
      case below =>
        intro s hs hQ
        obtain ⟨B, hB⟩ := hQ
        obtain ⟨σ', hσ', hbr⟩ := exists_strict_normalizedSplittingGram_below_scale g X.kernel
          X.kernelStart 0 t q γ η ρ 1 (n - 2) z hK hg hγ.1 hγη (by linarith only [hη24])
          hρpos hρ1.le has ht0 hzs s ⟨hs.1, hs.2.trans hrmin1.le⟩ B hB
        refine ⟨σ', hσ', fun r hr => ?_⟩
        obtain ⟨C', h1, h2, h3, h4⟩ := hbr r hr
        exact ⟨C', h1, fun i j => (h2 i j).le, fun i => (h3 i).le, h4.le⟩
    · intro r hr
      exact htopW r ⟨(lt_of_not_ge hρr).trans hr.1, hr.2⟩
  -- the closed endpoint at the stop
  obtain ⟨-, Aρ, -, hAρ, hstrρ, -, hdiagρ, hnormρ, hbrρ⟩ := hclosed' ρ ⟨le_rfl, hρ1⟩ hWρ
  -- the transformed prefix floors
  have hηγ : η⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ.1 hγη
  have hρsq1 : ρ ^ 2 ≤ 1 := by nlinarith only [hρpos, hρ1]
  have hapre : X.kernelStart ≤ splittingStart t η ρ := by
    have hh : η⁻¹ * ρ ^ 2 ≤ η⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.mpr hη.1.le) hρsq1
    have hs := has
    rw [hs₀] at hs
    simp only [splittingStart]
    linarith only [hs, hh, hηγ]
  have hρ2 : ρ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := (sq_le_sq₀ hρpos.le (by norm_num)).2 hρI.2
  have hdiff (j : Fin (n - 2)) (v : ℝ) (hv : v ∈ Icc (t - ρ ^ 2) (t - ρ ^ 2 / 2))
      (x : X.data.M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (y j v) x := by
    have hvD : v ∈ Icc (-3 : ℝ) (-1) := by
      constructor <;> nlinarith only [ht.1, ht.2, hv.1, hv.2, hρ2, sq_nonneg ρ]
    exact (splitting_component_contMDiff (hy.smooth j) (hband hvD)).mdifferentiableAt
      (by simp)
  have hvw : t - ρ ^ 2 ≤ t - ρ ^ 2 / 2 := by nlinarith only [sq_nonneg ρ]
  have hpre (l : Fin (n - 2 + 1)) : ρ ^ 2 / 4 ≤
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 2) => i.val < l.val), Aρ i i) *
        splitChargedStopDenominatorGen X y t q l ρ := by
    have h := splitPrefixJacobianGen_half_age_ge_of_strong X (splittingLinearAction Aρ z) hK hg
      hapre ht0 ⟨hη.1, by linarith only [hη24]⟩ hρpos hsmall hstrρ l
    refine h.trans (le_of_eq ?_)
    unfold splitChargedStopDenominatorGen
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hvw] at hv
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact splitPrefixJacobianGen_linearAction_lowerTriangular X y Aρ hAρ.1 hAρ.2.1 t q l v x
      (fun j => hdiff j v hv x)
  refine ⟨ρ, ⟨hρpos, hρI.2⟩, ?_, Aρ, hAρ, hstrρ, hdiagρ,
    by simpa only [div_one] using hnormρ, hpre, ?_⟩
  · have h := hρnn
    unfold splitStoppingDefectGen at h
    exact sub_nonneg.mp h
  · intro r hr
    obtain ⟨B, h1, h2, h3, h4, h5, -⟩ := hbrρ r hr
    exact ⟨B, h1, h2, h3, h4, by simpa only [div_one] using h5⟩

/-- **The charged stop over the charged radius alone.** The endpoint child is proved
(`splitChargedStopEndpointGen`). -/
theorem splitStoppingChargedStopGen_of_chargedRadius {n : ℕ}
    (hrad : SplitChargedRadiusAtStopStatementGen.{u} E n) :
    SplitStoppingChargedStopStatementGen.{u} E n :=
  splitStoppingChargedStopGen_of_children (splitChargedStopEndpointGen n) hrad

end RicciFlow.Bamler.Structure
