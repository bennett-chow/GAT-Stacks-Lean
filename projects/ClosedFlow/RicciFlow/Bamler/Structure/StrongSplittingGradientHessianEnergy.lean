/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientMoments
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientPowers

/-! # Diagonal gradient-weighted Hessian energy of strong splitting coordinates

The actual gradient norm bound and original-band gradient-power dissipation
supply a uniform diagonal even-power case of `eq_nab2yypealphC`, Bamler III,
arXiv:2009.03243v2. The time-integrated energy is invariant under the
paper's parabolic coordinate rescaling. Arbitrary real powers and
exponential weights remain separate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every diagonal even-gradient weighted Hessian energy has an explicit
bound, independent of radius, dimension, entropy and coordinate count.
The exponent-dependent tolerance makes the needed gradient moment admissible. -/
theorem IsStrongSplittingMap.diagonal_gradient_hessian_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ)
    (hsmall : δ ≤ (min ε (2 * (n + 2 : ℝ))⁻¹) ^ 2 / 2) (i : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normGradSqFun (S.base.metric t) (y i t) x ^ (n + 1) *
        normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x)
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      (1 + δ) ^ (n + 2) / (2 * (n + 2 : ℝ)) := by
  let η := min ε (2 * (n + 2 : ℝ))⁻¹
  have hη0 : 0 < η := lt_min hε.1 (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδη : δ ≤ η := by linarith only [hsmall, hηsq, hη0]
  have hδε := hδη.trans hηε
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsubi := Ioo_subset_Ioo hstart hend
  have henergy := conjugate_heat_gradient_power_energy_le S hS hK hg (ha.trans hstart)
    horder.1.le horder.2.le hTb
    (fun t ht => hflow ⟨(hsubi ht).1, ht.2.trans horder.2⟩)
    (hsub.trans hcarrier) z (y i) ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
    (fun t ht x => (hy.heat i t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2)) n
  let t := splittingStart T ε r
  have htη : t ∈ Icc (splittingStart T η r) (splittingEnd T η r) := by
    refine ⟨?_, ?_⟩
    · exact sub_le_sub_left
        (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T
    · exact horder.1.le.trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T)
  have hp : (2 * (n + 2 : ℝ)) ≤ η⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hη0 (min_le_right ε (2 * (n + 2 : ℝ))⁻¹)
  have hmp : 2 * ((n + 2 : ℕ) : ℝ) ≤ η⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hp
  have hmoment := hy.gradient_energy_moment_le_on_epsilon_band hS hK hg ha hTb
    hflow hcarrier hδ ⟨hη0, hη1⟩ hsmall hr htη (m := n + 2) (by omega) hmp i
  have hend0 : 0 ≤ ∫ x,
      normGradSqFun (S.base.metric (splittingEnd T ε r)) (y i (splittingEnd T ε r)) x ^ (n + 2)
      ∂conjugateKernelMeasure S.base.metric K T z (splittingEnd T ε r) :=
    integral_nonneg (fun x => pow_nonneg (normGradSqFun_nonneg _ _ _) _)
  apply (le_div_iff₀ (show 0 < 2 * (n + 2 : ℝ) by positivity)).mpr
  dsimp only [t] at hmoment
  nlinarith only [henergy, hmoment, hend0]

end RicciFlow.Bamler.Structure
