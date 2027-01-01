/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.TransformationEstimates
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.OneJacobianHeat

/-! # The actual one-coordinate Gram error from its wedge evolution

This is the rank-one analytic continuation step in Bamler III,
arXiv:2009.03243v2, `Prop_Transformation_Theorem` and
`Lem_transformation_estimates`. The previously checked clipped heat estimate
and actual Gram interpolation are reused, with the empty prefix constructed
internally. No last-coordinate Gram-error bound is a premise.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators Topology
open private transformation_actual_gram_interpolation
  transformation_original_clipped_band_bounds from
  RicciFlow.Bamler.Structure.TransformationEstimates
namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem evolution_sub_constant
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (c : ℝ) (x : M) :
    kernelEvolution g K s (fun z => φ z - c) t x = kernelEvolution g K s φ t x - c := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst htb x
  have hi : Integrable φ (conjugateKernelMeasure g K t x s) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hK.kernelEvolution_eq_integral has hst htb x,
    hK.kernelEvolution_eq_integral has hst htb x, integral_sub hi (integrable_const c)]
  simp only [integral_const, probReal_univ, one_smul]

/-- Actual normalized caloric data and polynomial old-time energy control
produce the first-coordinate Gram error from its actual uncentered
semigroup error. All constants precede the model and source. -/
theorem one_coordinate_gram_error_le_actual_wedge_evolution :
  ∀ n : ℕ, ∀ η : ℝ, η ∈ Ioo (0 : ℝ) (1 / 10) →
  ∃ Cw C : ℝ, 0 < Cw ∧ 1 ≤ C ∧
  ∀ Tlarge : ℝ, 2 * η⁻¹ < Tlarge →
  ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ min (η / 2) ((2 * Tlarge)⁻¹) ∧
  ∀ γ : ℝ, γ ∈ Ioc (0 : ℝ) (1 / 10) →
  ∀ b : ℝ, 0 < b → b ≤ b₀ →
  ∀ (E H M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  Module.finrank ℝ E = n →
  ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
  IsSolutionOn S → ∀ K : KernelFunction M,
  IsEvolvingHeatKernel S.base.metric (-(b⁻¹)) 0 K →
  MetricFamilyLocallySmoothOn S.base.metric (-(b⁻¹)) 0 →
  Ioo (-(b⁻¹)) 0 ⊆ J.regular → Icc (-(b⁻¹)) 0 ⊆ J.carrier →
  ∀ (p : M) (u : ℝ → M → ℝ),
  ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
    (Icc (-(b⁻¹)) (-b) ×ˢ univ) →
  (∀ t, t ∈ Icc (-(b⁻¹)) (-b) → ∀ x,
    HasDerivWithinAt (fun r => u r x) (sliceLaplacian S.base.metric t (u t) x)
      (Icc (-(b⁻¹)) (-b)) t) →
  (∀ t ∈ Icc (-(b⁻¹)) (-1),
    (∫ x, normGradSqFun (S.base.metric t) (u t) x
      ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 10 * |t| ^ γ) →
  ((η⁻¹ - η)⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
    normGradSqFun (S.base.metric t) (u t) x
      ∂conjugateKernelMeasure S.base.metric K 0 p t) = 1 →
  let g := S.base.metric
  let L := η⁻¹ - η
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let U := regularizedGradientLength g u 0
  let Eband := ∫ t in (-(η⁻¹))..(-η), ∫ x,
    |U t x - kernelEvolution g K (-Tlarge) (U (-Tlarge)) t x| ∂ν t
  let R := (Cw + Real.sqrt (2 / η)) * Tlarge ^ (γ / 2 - 1 / 6)
  (∫ t in (-(η⁻¹))..(-η), ∫ x, |normGradSqFun (g t) (u t) x - 1| ∂ν t) ≤
    2 * L * C * Real.sqrt (2 * Eband / L + 2 * R) := by
  intro n η hη
  obtain ⟨Cw, hCw, hw⟩ := transformation_original_clipped_band_bounds n
  obtain ⟨C, bI, hC, hbI, hi⟩ := transformation_actual_gram_interpolation n η hη
  refine ⟨Cw, C, hCw, hC, ?_⟩
  intro Tlarge hT
  obtain ⟨bW, hbW, hbWcap, hw⟩ := hw η hη Tlarge hT
  let b₀ := min bI bW
  refine ⟨b₀, lt_min hbI hbW, (min_le_right _ _).trans hbWcap, ?_⟩
  intro γ hγ b hb hbsmall E H M _ _ _ _ I _ _ _ _ _ _ hdim J S hS K hK hg
    hflow hcarrier p u hu hheat henergy hnorm
  let g := S.base.metric
  let L := η⁻¹ - η
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let U := regularizedGradientLength g u 0
  let avg := L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x, U t x ∂ν t
  let Z := fun t x => U t x - avg
  let Ec := ∫ t in (-(η⁻¹))..(-η), ∫ x,
    |Z t x - kernelEvolution g K (-Tlarge) (Z (-Tlarge)) t x| ∂ν t
  let Eraw := ∫ t in (-(η⁻¹))..(-η), ∫ x,
    |U t x - kernelEvolution g K (-Tlarge) (U (-Tlarge)) t x| ∂ν t
  let R := (Cw + Real.sqrt (2 / η)) * Tlarge ^ (γ / 2 - 1 / 6)
  have hη1 : η < 1 := hη.2.trans (by norm_num)
  have hinv : 1 < η⁻¹ := (one_lt_inv₀ hη.1).mpr hη1
  have hL : 0 < L := by dsimp only [L]; linarith only [hinv, hη1]
  have horder : -(η⁻¹) < -η := neg_lt_neg (hη1.trans hinv)
  have hTpos : 0 < Tlarge := by linarith only [hT, hinv]
  have hbW' : b ≤ bW := hbsmall.trans (min_le_right _ _)
  have hbI' : b ≤ bI := hbsmall.trans (min_le_left _ _)
  have hbηhalf : b ≤ η / 2 := hbW'.trans (hbWcap.trans (min_le_left _ _))
  have hbη : b ≤ η := by linarith only [hbηhalf, hη.1]
  have hbT : b ≤ (2 * Tlarge)⁻¹ := hbW'.trans (hbWcap.trans (min_le_right _ _))
  have hdeep := inv_anti₀ hb hbT
  simp only [inv_inv] at hdeep
  have hstart : -(b⁻¹) ≤ -Tlarge := by linarith only [hdeep, hTpos]
  have hend : -Tlarge ≤ -b := by linarith only [hT, hinv, hη1, hbηhalf]
  let y : Fin 1 → ℝ → M → ℝ := fun _ => u
  have hys (_i : Fin 1) := hu
  have hheat' (_i : Fin 1) (t : ℝ) (ht : t ∈ Icc (-(b⁻¹)) (-b)) (x : M) :=
    hheat t ht x
  have hempty : IsStrongSplittingMap g K 0 b 1 p
      (fun i : Fin 0 => y i.castSucc) := by
    constructor <;> intro i <;> exact Fin.elim0 i
  have hONB (i : Fin 1) :
      (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
        (g t).inner x (gradientFun (g t) (y i t) x)
          (gradientFun (g t) (y (Fin.last 0) t) x) ∂ν t) =
        if i = Fin.last 0 then 1 else 0 := by
    have he : i = Fin.last 0 := Subsingleton.elim _ _
    subst i
    simp only [↓reduceIte]
    exact hnorm
  have hclip := hw γ hγ b hb (le_min hbW' hbη) E H M I hdim S hS K hK hg
    hflow hcarrier p 0 (Nat.zero_le n) y hys hheat' hempty henergy hONB
  have hinterp := hi γ hγ b hb (le_min hbI' hbη) E H M I hdim S hS K hK hg
    hflow hcarrier p 0 (Nat.zero_le n) y hys hheat' hempty henergy hnorm
  have hU' (t : ℝ) (x : M) :
      Real.sqrt (Matrix.det (fun i j : Fin 1 =>
        (S.base.metric t).inner x (gradientFun (S.base.metric t) (y i t) x)
          (gradientFun (S.base.metric t) (y j t) x))) = U t x := by
    change Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 1 =>
        (S.base.metric t).inner x (gradientFun (S.base.metric t) (y i t) x)
          (gradientFun (S.base.metric t) (y j t) x))) = U t x
    rw [Matrix.det_fin_one, Matrix.of_apply]
    dsimp only [U, regularizedGradientLength, y, g]
    rw [zero_pow (by decide : 2 ≠ 0), add_zero]
    rfl
  have hW : (∫ t in (-(η⁻¹))..(-η), ∫ x, |U t x - avg| ∂ν t) ≤
      2 * Ec + 2 * L * R := by
    have h := hclip.2.2.2.1
    dsimp only at h
    simp only [hU'] at h
    exact h
  have hdiag : (∫ t in (-(η⁻¹))..(-η), ∫ x,
      |normGradSqFun (g t) (u t) x - 1| ∂ν t) ≤
      2 * L * C * Real.sqrt (L⁻¹ * ∫ t in (-(η⁻¹))..(-η), ∫ x,
        |U t x - avg| ∂ν t) := by
    have h := hinterp.2.2.2
    dsimp only at h
    simp only [hU', Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      MeasureTheory.integral_zero, intervalIntegral.integral_zero, mul_zero,
      Real.sqrt_zero, zero_add] at h
    exact h
  have hg0 : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc (-(b⁻¹)) 0) := hg
  have hUc := regularizedGradientLength_continuousOn g u (D := Icc (-(b⁻¹)) (-b))
    (hg0.mono (Icc_subset_Icc le_rfl (neg_nonpos.mpr hb.le))) hu 0
  have hUs : Continuous (U (-Tlarge)) :=
    continuousOn_univ.mp
      (ContinuousOn.uncurry_left (sα := Icc (-(b⁻¹)) (-b)) (sβ := univ)
        (-Tlarge) ⟨hstart, hend⟩ hUc)
  have hcancel (t : ℝ) (ht : t ∈ Icc (-(η⁻¹)) (-η)) (x : M) :
      Z t x - kernelEvolution g K (-Tlarge) (Z (-Tlarge)) t x =
        U t x - kernelEvolution g K (-Tlarge) (U (-Tlarge)) t x := by
    have hst : -Tlarge ≤ t := by linarith only [hT, hinv, ht.1]
    have ht0 : t ≤ 0 := by linarith only [ht.2, hη.1]
    dsimp only [Z]
    rw [evolution_sub_constant hK hstart hst ht0 hUs avg x]
    ring
  have hE : Ec = Eraw := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply integral_congr_ae
    filter_upwards with x
    rw [hcancel t (by simpa only [uIcc_of_le horder.le] using ht) x]
  rw [hE] at hW
  have hO := mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr hL.le)
  have halg : L⁻¹ * (2 * Eraw + 2 * L * R) = 2 * Eraw / L + 2 * R := by
    field_simp [hL.ne']
  rw [halg] at hO
  have hfinal := hdiag.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hO)
    (by positivity : 0 ≤ 2 * L * C))
  exact hfinal
end RicciFlow.Bamler.Structure
