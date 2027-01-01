/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalStoppingGramImprovement
import RicciFlow.Bamler.Structure.SplittingGramTopReserve
import RicciFlow.Bamler.Structure.SplittingGramStrictContinuation
import RicciFlow.Bamler.Structure.StrongSplittingPrefixDenominators
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.OrderedJacobianAffineAction
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # The transformed strong pair at a positive stop (assembly)

Bamler III, arXiv:2009.03243v2, `Prop_Transformation_Theorem` in the proof of
`Prop_good_fibers`. Continuation in the radius: the top reserve gives the strict
branch on the fixed upper range, the closed endpoint theorem closes the branch at
its infimum, and the strict Gram improvement (the named analytic child
`OriginalStoppingGramImprovementStatement`) together with strict continuation
below a scale forces the infimum down to the positive stop.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure

/-- Abstract radius continuation. A weak branch on the top range, a closed
endpoint step, a strict improvement above `ρ` and strict continuation below a
strict scale give the weak branch on all of `(ρ, 1]`. -/
theorem weak_branch_of_closed_endpoint_and_strict_improvement
    {W P Q : ℝ → Prop} {ρ rmin : ℝ} (hρ : ρ ≤ rmin)
    (htop : ∀ r ∈ Ioc rmin 1, W r)
    (hclosed : ∀ s ∈ Icc ρ rmin, (∀ r ∈ Ioc s 1, W r) → ∀ r ∈ Icc s 1, P r)
    (himp : ∀ s ∈ Ioc ρ rmin, (∀ r ∈ Icc s 1, P r) → Q s)
    (hbelow : ∀ s ∈ Ioc ρ rmin, Q s → ∃ σ ∈ Ico ρ s, ∀ r ∈ Icc σ s, W r) :
    ∀ r ∈ Ioc ρ 1, W r := by
  let S := {s : ℝ | s ∈ Icc ρ rmin ∧ ∀ r ∈ Ioc s 1, W r}
  have hmem : rmin ∈ S := ⟨⟨hρ, le_rfl⟩, htop⟩
  have hbdd : BddBelow S := ⟨ρ, fun s hs => hs.1.1⟩
  have hne : S.Nonempty := ⟨rmin, hmem⟩
  have hρs : ρ ≤ sInf S := le_csInf hne (fun x hx => hx.1.1)
  have hsr : sInf S ≤ rmin := csInf_le hbdd hmem
  have hW : ∀ r ∈ Ioc (sInf S) 1, W r := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := exists_lt_of_csInf_lt hne hr.1
    exact hx.2 r ⟨hxr, hr.2⟩
  rcases eq_or_lt_of_le hρs with h | h
  · rw [h]
    exact hW
  · exfalso
    have hP := hclosed (sInf S) ⟨hρs, hsr⟩ hW
    have hQ := himp (sInf S) ⟨h, hsr⟩ hP
    obtain ⟨σ, hσ, hσW⟩ := hbelow (sInf S) ⟨h, hsr⟩ hQ
    have hσS : σ ∈ S := by
      refine ⟨⟨hσ.1, (hσ.2.trans_le hsr).le⟩, ?_⟩
      intro r hr
      by_cases hrs : r ≤ sInf S
      · exact hσW r ⟨hr.1.le, hrs⟩
      · exact hW r ⟨lt_of_not_ge hrs, hr.2⟩
    have hle := csInf_le hbdd hσS
    linarith only [hle, hσ.2]

section Prefix
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A strong centered lower-triangular transform of a pair gives the transformed
half-age prefix floors: `r²/4 ≤ A₀₀ · M₁` and `r²/4 ≤ det A · M₂` for the
original raw first-gradient and ordered two-Jacobian integrals. -/
theorem half_age_prefix_lower_of_lowerTriangular_strong
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T η r : ℝ} {p : M} {y : Fin 2 → ℝ → M → ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {c : Fin 2 → ℝ}
    (hA : A.IsLowerTriangular) (hdiag : ∀ i, 0 < A i i)
    (hw : IsStrongSplittingMap g K T η r p (fun i s x => ∑ j, A i j * (y j s x - c j)))
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart T η r) (hTb : T ≤ b)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 24)) (hr : 0 < r)
    (hy : ∀ j, ∀ v ∈ Icc (T - r ^ 2) (T - r ^ 2 / 2), ∀ x,
      MDifferentiableAt I 𝓘(ℝ) (y j v) x) :
    r ^ 2 / 4 ≤ A 0 0 * (∫ v in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x,
      regularizedGradientLength g (y 0) 0 v x ∂conjugateKernelMeasure g K T p v) ∧
    r ^ 2 / 4 ≤ A.det * (∫ v in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x,
      regularizedOrderedTwoJacobian g y 0 v x ∂conjugateKernelMeasure g K T p v) := by
  have hd := hw.half_age_prefix_jacobian_integrals_ge hK hg ha hTb hη hr
  have hvw : T - r ^ 2 ≤ T - r ^ 2 / 2 := by nlinarith only [sq_nonneg r]
  have heq (U V : ℝ → M → ℝ)
      (hh : ∀ v ∈ Icc (T - r ^ 2) (T - r ^ 2 / 2), ∀ x, U v x = V v x) :
      (∫ v in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x, U v x
        ∂conjugateKernelMeasure g K T p v) =
      ∫ v in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x, V v x
        ∂conjugateKernelMeasure g K T p v := by
    apply intervalIntegral.integral_congr
    intro v hv
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (hh v (uIcc_of_le hvw ▸ hv))
  have h01 : A 0 1 = 0 := hA (show (0 : Fin 2) < 1 by decide)
  have hdet : 0 < A.det := by
    rw [Matrix.det_of_isLowerTriangular A hA, Fin.prod_univ_two]
    exact mul_pos (hdiag 0) (hdiag 1)
  have h1 (v : ℝ) (hv : v ∈ Icc (T - r ^ 2) (T - r ^ 2 / 2)) (x : M) :
      regularizedGradientLength g (fun s x => ∑ j, A 0 j * (y j s x - c j)) 0 v x =
        A 0 0 * regularizedGradientLength g (y 0) 0 v x := by
    have hfun : (fun x => ∑ j, A 0 j * (y j v x - c j)) =
        fun x => A 0 0 * (y 0 v x - c 0) := by
      funext x
      rw [Fin.sum_univ_two, h01]
      ring
    have hsub : MDifferentiableAt I 𝓘(ℝ) (fun x => y 0 v x - c 0) x :=
      (hy 0 v hv x).sub mdifferentiableAt_const
    dsimp only [regularizedGradientLength]
    rw [hfun, DifferentialGeometry.Geometry.Operator.normGradSqFun_const_mul (g v) hsub,
      DifferentialGeometry.Geometry.Operator.normGradSqFun_sub_const (g v) (hy 0 v hv x)]
    simp only [sq (0 : ℝ), mul_zero, add_zero]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hdiag 0).le]
  have h2 (v : ℝ) (hv : v ∈ Icc (T - r ^ 2) (T - r ^ 2 / 2)) (x : M) :
      regularizedOrderedTwoJacobian g (fun i s x => ∑ j, A i j * (y j s x - c j)) 0 v x =
        A.det * regularizedOrderedTwoJacobian g y 0 v x := by
    rw [regularizedOrderedTwoJacobian_zero_centered_lowerTriangular g y A hA c v x
      (fun j => hy j v hv x), abs_of_pos hdet]
  constructor
  · refine hd.1.trans (le_of_eq ((heq _ _ h1).trans ?_))
    simp only [integral_const_mul, intervalIntegral.integral_const_mul]
  · refine hd.2.trans (le_of_eq ((heq _ _ h2).trans ?_))
    simp only [integral_const_mul, intervalIntegral.integral_const_mul]

end Prefix

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- **Endpoint assembly.** The strict Gram improvement at passing radii implies the
transformed strong pair endpoint at the original positive stop. -/
theorem originalStoppingPairEndpoint_of_gram_improvement
    (himp : OriginalStoppingGramImprovementStatement.{u, uE}) :
    OriginalStoppingPairEndpointStatement.{u, uE} := by
  intro A F
  obtain ⟨ηi, hηi, _hηicap, himp⟩ := himp A F
  obtain ⟨ηt, hηt, -, htop⟩ :=
    exists_strict_normalizedSplittingGram_on_upper_range.{uE, uE, u} 4
  obtain ⟨ηc, hηc, -, hclosed⟩ :=
    exists_closed_strong_normalizedSplittingGram_at_endpoint.{uE, uE, u} 4
  let η₀ := min (min ηi ηt) (min ηc (1 / 24))
  have hη₀i : η₀ ≤ ηi := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀t : η₀ ≤ ηt := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀c : η₀ ≤ ηc := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀24 : η₀ ≤ 1 / 24 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η₀, lt_min (lt_min hηi hηt) (lt_min hηc (by norm_num)),
    hη₀24.trans (by norm_num), ?_⟩
  intro η hη
  have hη24 : η ≤ 1 / 24 := hη.2.trans hη₀24
  obtain ⟨σ₀, hσ₀, himp⟩ := himp η ⟨hη.1, hη.2.trans hη₀i⟩
  refine ⟨σ₀, hσ₀, ?_⟩
  intro σ hσ
  obtain ⟨rmin, hrmin, δi, hδi, hδicap, himp⟩ := himp σ hσ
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
  obtain ⟨δs, hδs, -, hshift⟩ :=
    exists_original_row_shifted_strong_splitting_threshold.{u, uE} A F hγ
  obtain ⟨δp, hδp, -, hstop⟩ :=
    exists_original_row_positive_stopping_radius_threshold.{u, uE} A F
      ⟨hσ.1, hσ.2.trans hσ₀.2⟩ hrmin
  let δ₀ := min (min δi δs) (min δp (2 + γ⁻¹)⁻¹)
  refine ⟨δ₀, lt_min (lt_min hδi hδs) (lt_min hδp (inv_pos.mpr hMpos)),
    (min_le_left _ _).trans ((min_le_left _ _).trans hδicap), ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq rb hrb hbad g z M1 M2
  have hδi' : δ ∈ Ioc (0 : ℝ) δi :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδs' : δ ∈ Ioc (0 : ℝ) δs :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδp' : δ ∈ Ioc (0 : ℝ) δp :=
    ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hδM : δ ≤ (2 + γ⁻¹)⁻¹ := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ512 : δ ≤ 1 / 512 := hδi'.2.trans hδicap
  obtain ⟨ρ, hρ, hρeq, hρstrict⟩ :=
    hstop E hdim X htime δ hδp' ha hJ hN hstatic y hy t ht q hq rb hrb hbad
  have hz := hshift E hdim X htime δ hδs' ha hJ hN hstatic 2 y hy t ht q hq
  have himp' := himp E hdim X htime δ hδi' ha hJ hN hstatic y hy t ht q hq
  have hρpos : 0 < ρ := hrb.1.trans hρ.1
  have hρ10 : ρ < 1 / 10 := hρ.2.trans_le hrmin.2
  have hρ1 : ρ < 1 := hρ10.trans (by norm_num)
  -- The band of the shifted pair at the pole.
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hδinv : 2 + γ⁻¹ ≤ δ⁻¹ := by simpa only [inv_inv] using inv_anti₀ hδ.1 hδM
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ512]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have hs₀ : splittingStart t γ 1 = t - γ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have has : X.kernelStart ≤ splittingStart t γ 1 := by
    rw [hs₀]
    linarith only [haδ, hδinv, ht.1]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hfull : Icc (splittingStart t γ 1) t ⊆
      Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    rw [hs₀] at hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hδinv, ht.1, ht.2, hδ512]
  have hzs (i : Fin 2) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z i)) (Icc (splittingStart t γ 1) t ×ˢ univ) :=
    ((hy.smooth i).mono (prod_mono hfull Subset.rfl)).sub contMDiffOn_const
  have hzh (i : Fin 2) (v : ℝ) (hv : v ∈ Icc (splittingStart t γ 1) t) (x : X.data.M) :
      HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x)
        (Icc (splittingStart t γ 1) t) v := by
    have h := ((hy.heat i v (hfull hv) x).mono hfull).sub_const (y i t q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g v) (y i t q)
      (fun _ => (splitting_component_contMDiff (hy.smooth i) (hfull hv)).mdifferentiableAt
        (by simp)) x).symm
  have hreg : Ioo (splittingStart t γ 1) t ⊆ X.domain.regular := fun v hv =>
    hJ' ⟨has.trans hv.1.le, hv.2.le.trans ht0⟩
  have hcar : Icc (splittingStart t γ 1) t ⊆ X.domain.carrier := fun v hv =>
    X.domain.regular_subset (hJ' ⟨has.trans hv.1, hv.2.trans ht0⟩)
  have htop' := htop γ hγ.1 hγt E E X.data.M 𝓘(ℝ, E) hdim X.data.S X.data.isSolution
    X.kernel X.kernelStart 0 t 1 hK hg has ht0 one_pos hreg hcar q 2 z hzs hzh hz
  have hclosed' := hclosed η hη.1 (hη.2.trans hη₀c) γ hγ.1 (hγt.trans hδtη) E E X.data.M
    𝓘(ℝ, E) hdim X.data.S X.data.isSolution X.kernel X.kernelStart 0 t ρ 1 hK hg has ht0
    hρpos hρ1.le hreg hcar q 2 z hzs hzh hz
  -- The continuation in the radius.
  have hWρ := weak_branch_of_closed_endpoint_and_strict_improvement
    (W := fun r => ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η ≤ B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ ≤ 10 * Real.rpow (r / 1) (-η))
    (P := fun r => ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      IsStrongSplittingMap g X.kernel t η r q (splittingLinearAction B z) ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η))
    (Q := fun r => ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j < η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ < 10 * Real.rpow (r / 1) (-η))
    hρ.2.le ?top ?closed ?imp ?below
  case top =>
    intro r hr
    obtain ⟨B, hB, -, herr, hdiag, hnorm⟩ :=
      htop' r ⟨by rw [one_div, inv_inv]; exact hr.1.le, hr.2⟩
    exact ⟨B, hB, fun i j => (herr i j).le, fun i => (hdiag i).le, hnorm.le⟩
  case closed =>
    intro s hs hW r hr
    obtain ⟨-, As, -, -, -, -, -, -, hbr⟩ := hclosed' s ⟨hs.1, hs.2.trans_lt hrmin1⟩ hW
    obtain ⟨B, hB, hstr, herr, hdiag, hnorm, -⟩ := hbr r hr
    exact ⟨B, hB, hstr, herr, hdiag, by simpa only [div_one] using hnorm⟩
  case imp =>
    intro s hs hP
    have hspos : 0 < s := hρpos.trans hs.1
    obtain ⟨B, hB, herr, hdiag, hnorm⟩ := himp' s ⟨hspos, hs.2⟩
      (fun r' hr' => (hρstrict r' ⟨hs.1.trans_le hr'.1, hr'.2⟩).le) hP
    exact ⟨B, hB, herr, hdiag, by simpa only [div_one] using hnorm⟩
  case below =>
    intro s hs hQ
    obtain ⟨B, hB⟩ := hQ
    obtain ⟨σ', hσ', hbr⟩ := exists_strict_normalizedSplittingGram_below_scale g X.kernel
      X.kernelStart 0 t q γ η ρ 1 2 z hK hg hγ.1 hγη (by linarith only [hη24]) hρpos hρ1.le
      has ht0 hzs s ⟨hs.1, hs.2.trans hrmin1.le⟩ B hB
    refine ⟨σ', hσ', fun r hr => ?_⟩
    obtain ⟨C, h1, h2, h3, h4⟩ := hbr r hr
    exact ⟨C, h1, fun i j => (h2 i j).le, fun i => (h3 i).le, h4.le⟩
  -- The closed endpoint at the positive stop.
  obtain ⟨-, Aρ, -, hAρ, hstrρ, herrρ, hdiagρ, hnormρ, hbrρ⟩ :=
    hclosed' ρ ⟨le_rfl, hρ1⟩ hWρ
  -- The transformed half-age prefix floors.
  have hD : Icc (-3 : ℝ) (-1) ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hinv, hδ512]
  have hρ2 : ρ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := (sq_le_sq₀ hρpos.le (by norm_num)).2 hρ10.le
  have hdiff (j : Fin 2) (v : ℝ) (hv : v ∈ Icc (t - ρ ^ 2) (t - ρ ^ 2 / 2))
      (x : X.data.M) : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) (y j v) x := by
    have hvD : v ∈ Icc (-3 : ℝ) (-1) := by
      constructor <;> nlinarith only [ht.1, ht.2, hv.1, hv.2, hρ2, sq_nonneg ρ]
    exact (splitting_component_contMDiff (hy.smooth j) (hD hvD)).mdifferentiableAt (by simp)
  have hηγ : η⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ.1 hγη
  have hρsq1 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ2]
  have hapre : X.kernelStart ≤ splittingStart t η ρ := by
    have hh : η⁻¹ * ρ ^ 2 ≤ η⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.mpr hη.1.le) hρsq1
    have hs := has
    rw [hs₀] at hs
    simp only [splittingStart]
    linarith only [hs, hh, hηγ]
  have hpre := half_age_prefix_lower_of_lowerTriangular_strong (y := y)
    (c := fun j => y j t q) hAρ.1 hAρ.2.1 hstrρ hK hg hapre ht0 ⟨hη.1, hη24⟩ hρpos hdiff
  refine ⟨ρ, hρ, hρeq, hρstrict, Aρ, hAρ, hstrρ, herrρ, hdiagρ,
    by simpa only [div_one] using hnormρ, hpre.1, hpre.2, ?_⟩
  intro r hr
  obtain ⟨B, h1, h2, h3, h4, h5, h6⟩ := hbrρ r hr
  exact ⟨B, h1, h2, h3, h4, by simpa only [div_one] using h5, h6⟩

end RicciFlow.Bamler.Structure
