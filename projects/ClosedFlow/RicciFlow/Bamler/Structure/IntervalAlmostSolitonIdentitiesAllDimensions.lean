/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalAlmostSolitonIdentities
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ZeroDimension
import RicciFlow.Bamler.Entropy.ZeroDimension
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TensorNormFinrankNeZero

/-! # The five weighted identities on the original interval in every dimension -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Local copy of the rank-zero soliton-defect vanishing, avoiding an import of
`ZeroDimensionEnergy`, whose `PointedDissipationScale` import clashes with
`PointedDissipation` in this checkout. -/
private theorem kernelSolitonDefectSq_eq_zero_of_finrank_eq_zero_local
    (hn : Module.finrank ℝ E = 0) (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s T : ℝ) (p x : M) :
    kernelSolitonDefectSq g K s T p x = 0 := by
  by_contra h
  exact Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero (g s) x (by decide : 0 < 2) _ h hn

omit [I.Boundaryless] in
private theorem scaledPotential_hasDerivAt_zero
    (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a T t : ℝ}
    (hK : IsEvolvingHeatKernel g a T K) (hat : a < t) (htT : t < T) (p x : M) :
    HasDerivAt (fun s => (T - s) * kernelPotential g K s T p x) 0 t := by
  apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hat htT] with s hs
  rw [kernelPotential_eq_zero_of_finrank_eq_zero hn hK hs.1.le hs.2 le_rfl, mul_zero]

/-- The five original weighted identities, with the same threshold and anchor,
including dimension zero. The ordinary derivative uses an open admitted slab. -/
theorem IsAlmostSelfsimilar.almost_soliton_identities_on_interval_all_dimensions
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r α Y : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostSolitonIdentitiesThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let f := fun t => kernelPotential S.family.metric K t T p
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
    (∫ t in band, ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * f t x) ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |(T - t) * (-normGradSqFun (S.family.metric t) (f t) x +
        laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x) +
          f t x - (Module.finrank ℝ E : ℝ) / 2 - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |deriv (fun s => (T - s) * f s x) t -
        sliceLaplacian S.family.metric t (fun y => (T - t) * f t y) x +
          (Module.finrank ℝ E : ℝ) / 2 + W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |-(T - t) * (normGradSqFun (S.family.metric t) (f t) x +
        metricScalarAt (S.family.metric t) x) + f t x - W| * Real.exp (α * f t x)
          ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    ∀ t ∈ band, (∫ x,
      |(T - t) * (2 * laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x -
        normGradSqFun (S.family.metric t) (f t) x + metricScalarAt (S.family.metric t) x) +
          f t x - (Module.finrank ℝ E : ℝ) - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hdhalf : δ ≤ ε / 2 :=
      (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hδε : δ < ε := by linarith only [hdhalf, hε.1]
    have haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
    have hk := hK (splittingStart T δ r) T haT h.time_domain
    have hs : splittingStart T δ r < splittingStart T ε r :=
      sub_lt_sub_left (mul_lt_mul_of_pos_right
        (inv_strictAnti₀ h.epsilon_pos hδε) (sq_pos_of_pos h.radius_pos)) T
    have ho := splitting_time_order (T := T) hε.1 hε.2 h.radius_pos
    have hb : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
        Ioo (splittingStart T δ r) T :=
      fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt ho.2⟩
    have hi : 1 ≤ δ⁻¹ := ((one_lt_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one).le
    have ha : splittingStart T δ r ≤ T - r ^ 2 := by
      exact sub_le_sub_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (sq_nonneg r)) T
    have hW : pointedNashEntropy S.family.metric K (T - r ^ 2) T p = 0 :=
      pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace hn hk ha
      (sub_lt_self T (sq_pos_of_pos h.radius_pos)) le_rfl p
    have hf (t : ℝ) (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
        kernelPotential S.family.metric K t T p = fun _ => 0 :=
      funext (kernelPotential_eq_zero_of_finrank_eq_zero hn hk (hb ht).1.le (hb ht).2 le_rfl p)
    have hd (t : ℝ) (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (x : M) :
        deriv (fun s => (T - s) * kernelPotential S.family.metric K s T p x) t = 0 :=
      (scaledPotential_hasDerivAt_zero hn hk (hb ht).1 (hb ht).2 p x).deriv
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [kernelSolitonDefectSq_eq_zero_of_finrank_eq_zero_local hn, mul_zero,
        zero_mul, integral_zero]
      exact hε.1.le
    · have hz (t : ℝ) (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
          (∫ x, |(T - t) * (-normGradSqFun (S.family.metric t) (kernelPotential S.family.metric K
              t T p) x +
              laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (kernelPotential
                  S.family.metric K t T p) x) +
              kernelPotential S.family.metric K t T p x - (Module.finrank ℝ E : ℝ) / 2 -
              pointedNashEntropy S.family.metric K (T - r ^ 2) T p| *
              Real.exp (α * kernelPotential S.family.metric K t T p x)
            ∂conjugateKernelMeasure S.family.metric K T p t) = 0 := by
        simp only [hf t ht, hW, hn, Nat.cast_zero,
          normGradSqFun_eq_zero_of_finrank_eq_zero hn, laplacian_const,
          mul_zero, zero_mul, zero_div, neg_zero, add_zero, sub_zero, abs_zero, integral_zero]
      rw [setIntegral_eq_zero_of_forall_eq_zero hz, mul_zero]
      exact hε.1.le
    · have hz (t : ℝ) (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
          (∫ x, |deriv (fun s => (T - s) * kernelPotential S.family.metric K s T p x) t -
              sliceLaplacian S.family.metric t (fun y => (T - t) * kernelPotential S.family.metric
                  K t T p y) x + (Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy S.family.metric
                  K (T - r ^ 2) T p| *
              Real.exp (α * kernelPotential S.family.metric K t T p x)
            ∂conjugateKernelMeasure S.family.metric K T p t) = 0 := by
        simp only [hd t ht]
        simp only [hf t ht, hW, hn, Nat.cast_zero, sliceLaplacian, laplacian_const,
          mul_zero, zero_mul, zero_div, add_zero, sub_zero, abs_zero, integral_zero]
      rw [setIntegral_eq_zero_of_forall_eq_zero hz, mul_zero]
      exact hε.1.le
    · have hz (t : ℝ) (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
          (∫ x, |-(T - t) * (normGradSqFun (S.family.metric t) (kernelPotential S.family.metric K
              t T p) x + metricScalarAt (S.family.metric t) x) +
              kernelPotential S.family.metric K t T p x -
              pointedNashEntropy S.family.metric K (T - r ^ 2) T p| *
              Real.exp (α * kernelPotential S.family.metric K t T p x)
            ∂conjugateKernelMeasure S.family.metric K T p t) = 0 := by
        simp only [hf t ht, hW,
          normGradSqFun_eq_zero_of_finrank_eq_zero hn,
          metricScalarAt_eq_zero_of_finrank_eq_zero (S.family.metric t) hn,
          mul_zero, zero_mul, add_zero, sub_zero, abs_zero, integral_zero]
      rw [setIntegral_eq_zero_of_forall_eq_zero hz, mul_zero]
      exact hε.1.le
    · intro t ht
      simp only [hf t ht, hW, hn, Nat.cast_zero,
          normGradSqFun_eq_zero_of_finrank_eq_zero hn,
          metricScalarAt_eq_zero_of_finrank_eq_zero (S.family.metric t) hn, laplacian_const,
          mul_zero, zero_mul, add_zero, sub_zero, abs_zero, integral_zero]
      exact hε.1.le
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact h.almost_soliton_identities_on_interval hinterval hregular hflow hK hε hsmall hα hanchor

end RicciFlow.Bamler.Structure
