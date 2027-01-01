/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedDissipation
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Bamler.Entropy.PointedPerelmanEndpoints
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical-time dissipation of the actual pointed W entropy

The canonical intrinsic soliton defect is measured with the same conjugate
kernel as the entropy. The physical-time sign is positive.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In physical time, pointed W differentiates to twice the conjugate
expectation of `τ |Ric + Hess f - g/(2τ)|²`, including the earliest slab face. -/
theorem pointedWEntropy_hasDerivWithinAt_time
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (ht : t ∈ Ico a T) (x : M) :
    HasDerivWithinAt (fun s ↦ densityWEntropy (S.family.metric s) (T - s)
      (fun y ↦ K x T y s))
      (2 * (∫ y, (T - t) * kernelSolitonDefectSq S.family.metric K t T x y
        ∂conjugateKernelMeasure S.family.metric K T x t)) (Ico a T) t := by
  have hτ : T - t ∈ Ioc 0 (T - a) := ⟨sub_pos.mpr ht.2, by linarith only [ht.1]⟩
  have hd := pointedWEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier hτ x
  dsimp only at hd
  simp only [hessianSec_eq_hessTensorAt, sub_sub_cancel] at hd
  rw [perelmanPotential_eq_kernelPotential hK ht.1 ht.2 hTb x] at hd
  have hmap : MapsTo (fun s : ℝ ↦ T - s) (Ico a T) (Ioc 0 (T - a)) := by
    intro s hs
    exact ⟨sub_pos.mpr hs.2, by linarith only [hs.1]⟩
  have hc := hd.comp t ((hasDerivWithinAt_id t (Ico a T)).const_sub T) hmap
  simp only [Function.comp_def, sub_sub_cancel, mul_neg_one, neg_mul, neg_neg] at hc
  have he := hK.kernelEvolution_eq_integral ht.1 ht.2.le hTb x
    (kernelSolitonDefectSq S.family.metric K t T x)
  simp only [kernelEvolution, ite_eq_right ht.2.ne'] at he
  rw [integral_const_mul, ← he]
  simpa only [kernelSolitonDefectSq, sliceVolume, mul_assoc] using hc

/-- Exact integrated physical-time dissipation on a closed band before the
pole. All spatial and time integrability follows from the actual geometry. -/
theorem integral_pointedSolitonDefect_eq_W_sub
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T s d : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (x : M) :
    2 * (∫ t in Icc s d, ∫ y, (T - t) * kernelSolitonDefectSq S.family.metric K t T x y
      ∂conjugateKernelMeasure S.family.metric K T x t) =
      densityWEntropy (S.family.metric d) (T - d) (fun y ↦ K x T y d) -
      densityWEntropy (S.family.metric s) (T - s) (fun y ↦ K x T y s) := by
  rcases hsd.eq_or_lt with rfl | hsd
  · simp
  let F := fun t y ↦ (T - t) * kernelSolitonDefectSq S.family.metric K t T x y
  let Q := fun t ↦ ∫ y, F t y ∂conjugateKernelMeasure S.family.metric K T x t
  let W := fun t ↦ densityWEntropy (S.family.metric t) (T - t) (fun y ↦ K x T y t)
  have hB : Icc s d ⊆ Icc a T := fun _ ht ↦ ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hB' : Icc s d ⊆ Ico a T := fun _ ht ↦ ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).mul
      (kernelSolitonDefectSq_continuousOn S hS hK hg has hsd hdT hTb
        (hB.trans hcarrier) x)
  have hQ : ContinuousOn Q (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdT)) hTb x hB F hF
  have hd (t : ℝ) (ht : t ∈ Icc s d) : HasDerivWithinAt W (2 * Q t) (Icc s d) t :=
    (pointedWEntropy_hasDerivWithinAt_time S hS hK hg hTb hflow hcarrier (hB' ht) x).mono hB'
  have hW : ContinuousOn W (Icc s d) := fun t ht ↦ (hd t ht).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsd.le hW
    (fun t ht ↦ (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((continuousOn_const.mul hQ).intervalIntegrable_of_Icc hsd.le)
  rw [intervalIntegral.integral_of_le hsd.le, ← integral_Icc_eq_integral_Ioc,
    integral_const_mul] at hFTC
  exact hFTC

end RicciFlow.Bamler.Entropy
