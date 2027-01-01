/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SquaredPotentialComparisonTime
import RicciFlow.Bamler.Structure.SelfsimilarBracketProduct
import RicciFlow.Bamler.Structure.SelfsimilarTraceProduct
import RicciFlow.Geometry.Flow.RicciFlow.LaplacianProduct

/-! # The approximate twice-mean error from original selfsimilarity budgets

This supplies Bamler III `eq_nabu_approx_0_order` at arbitrary radius.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- Dimensionless comparison-error factor for the potential moment and gradient mean. -/
def selfsimilarPotentialComparisonBound (n : ℕ) (Y ε A δ : ℝ) : ℝ :=
  ε⁻¹ * (Real.sqrt (ε⁻¹ * δ) * Real.sqrt
    ((selfsimilarBracketSecondMomentBound n Y ε + ε⁻¹ ^ 5 * A) / 2) +
      Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) * Real.sqrt ((n : ℝ) * ε⁻¹ * δ)) +
    2 * (Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) * Real.sqrt ((n : ℝ) * δ))

/-- The comparison factor vanishes independently of the radius and time subinterval. -/
theorem tendsto_selfsimilarPotentialComparisonBound_zero (n : ℕ) (Y ε A : ℝ) :
    Tendsto (selfsimilarPotentialComparisonBound n Y ε A) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (selfsimilarPotentialComparisonBound n Y ε A) := by
    unfold selfsimilarPotentialComparisonBound
    fun_prop
  simpa only [selfsimilarPotentialComparisonBound, mul_zero, Real.sqrt_zero, zero_mul,
    add_zero] using hc.tendsto 0

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual potential moment is an approximate twice-gradient mean
with a radius-square integrated error tending to zero with selfsimilarity.
Only the source Hessian and weighted eighth-moment component budgets are used. -/
theorem IsAlmostSelfsimilar.potential_comparison_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d Y A : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hH : (∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * u t x ^ 8
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let Z := fun t => ∫ x, (T - t)⁻¹ * u t x ^ 2 *
      (kernelPotential S.family.metric K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W)) ∂ν t
    let Q := fun t => ∫ x, normGradSqFun (S.family.metric t) (u t) x ∂ν t
    IntegrableOn (fun t => |Z t - 2 * Q t|) (Icc s d) ∧
      (∫ t in s..d, |Z t - 2 * Q t|) ≤
        r ^ 2 * selfsimilarPotentialComparisonBound (Module.finrank ℝ E) Y ε A δ := by
  let n : ℝ := Module.finrank ℝ E
  let j₂ := Real.sqrt (ε⁻¹ * δ) * Real.sqrt
    ((selfsimilarBracketSecondMomentBound (Module.finrank ℝ E) Y ε + ε⁻¹ ^ 5 * A) / 2)
  let j₃ := Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) * Real.sqrt (n * ε⁻¹ * δ)
  let e := Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) * Real.sqrt (n * δ)
  have hr := h.radius_pos
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hs := (hband (left_mem_Icc.mpr hsd)).1
  have hd := (hband (right_mem_Icc.mpr hsd)).2
  have has := ha.trans (hstart.trans hs)
  have hdT := hd.trans_lt (splitting_time_order (T := T) hε.1 hε.2 hr).2
  have hL : T - s ≤ ε⁻¹ * r ^ 2 := by
    dsimp only [splittingStart] at hs
    linarith only [hs]
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have h₂ := (h.sq_mul_abs_bracket_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hanchor hsd hband u hu.continuousOn hA).2
  have h₃ := (h.sq_mul_abs_trace_integrable_and_le hS hK hg ha hTb hδε hε.2
    hsd hband u hu.continuousOn hA).2
  have hP := abs_mul_laplacian_time_le_of_homogeneous_eighth_moment S hS hK hg
    has hsd hdT hTb (htime.trans hcarrier) p u hu hL hr hH hA
  obtain ⟨hi, hb⟩ := sq_kernelPotential_comparison_time_integrable_and_le hK hg has hsd hdT hTb
    p (pointedNashEntropy S.family.metric K (T - r ^ 2) T p) u hu h₂ h₃ hP
  have hscale : (T - d)⁻¹ * r ^ 4 ≤ r ^ 2 * ε⁻¹ := by
    have hτ : ε * r ^ 2 ≤ T - d := by
      dsimp only [splittingEnd] at hd
      linarith only [hd]
    apply (mul_le_mul_of_nonneg_right
      (inv_anti₀ (mul_pos hε.1 (sq_pos_of_pos hr)) hτ) (pow_nonneg hr.le 4)).trans_eq
    rw [mul_inv_rev, show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    calc
      _ = ((r ^ 2)⁻¹ * r ^ 2) * (r ^ 2 * ε⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
  refine ⟨hi, hb.trans ?_⟩
  change (T - d)⁻¹ * (r ^ 4 * j₂ + r ^ 4 * j₃) + 2 * (r ^ 2 * e) ≤ _
  calc
    _ = ((T - d)⁻¹ * r ^ 4) * (j₂ + j₃) + r ^ 2 * (2 * e) := by ring
    _ ≤ (r ^ 2 * ε⁻¹) * (j₂ + j₃) + r ^ 2 * (2 * e) :=
      add_le_add (mul_le_mul_of_nonneg_right hscale
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) le_rfl
    _ = _ := by dsimp only [selfsimilarPotentialComparisonBound, j₂, j₃, e, n]; ring

end RicciFlow.Bamler.Structure
