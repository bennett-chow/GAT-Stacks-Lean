/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingChargeWindowIdentity

/-! # One unregularized stopping numerator for the two original prefixes

The numerator uses the original scalar Jacobian, original Hessians and
unregularized endpoint means. Every positive regularization of the SAME
common ordinary charge bounds it, with a uniform endpoint error.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M

/-- The single original-coordinate stopping numerator, with no Jacobian
regularization. The endpoint drops belong to both original prefixes. -/
def twoCoordinateStoppingCost (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (y : Fin 2 → ℝ → M → ℝ) (T : ℝ) (p : M) (s d : ℝ) : ℝ :=
  let ν := fun t => conjugateKernelMeasure g K T p t
  (∫ t in s..d, ∫ x, |metricScalarAt (g t) x| *
    regularizedOrderedTwoJacobian g y 0 t x ∂ν t) +
  2 * (∫ t in s..d, ∫ x,
    normSq0S (g t) x 2 (hessTensorAt (g t) (y 0 t) x) +
    normSq0S (g t) x 2 (hessTensorAt (g t) (y 1 t) x) ∂ν t) +
  ((∫ x, regularizedGradientLength g (y 0) 0 s x ∂ν s) -
    ∫ x, regularizedGradientLength g (y 0) 0 d x ∂ν d) +
  ((∫ x, regularizedOrderedTwoJacobian g y 0 s x ∂ν s) -
    ∫ x, regularizedOrderedTwoJacobian g y 0 d x ∂ν d)
end RicciFlow.Geometry.Operator

namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every positive regularization of the original common charge bounds
the single unregularized stopping numerator, uniformly on each physical
window. Only two final endpoint errors are lost; the scalar term increases. -/
theorem IsSolutionOn.stopping_cost_le_slicing_charge_add_two_mul
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    {K : KernelFunction M} {a b s d T β : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (hband : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc a b)
    (hsub : Icc s d ⊆ Icc (-4 : ℝ) (-1 / 2)) (hβ : 0 < β) (p : M) :
    twoCoordinateStoppingCost S.base.metric K y T p s d ≤
      (∫ t in s..d, ∫ x, twoCoordinateSlicingCharge S.base.metric y β t x
        ∂conjugateKernelMeasure S.base.metric K T p t) + 2 * β := by
  let g := S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let U1 := fun b => regularizedGradientLength g (y 0) b
  let U2 := fun b => regularizedOrderedTwoJacobian g y b
  let A := fun b t x => |metricScalarAt (g t) x| * U2 b t x
  have hgD := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hU1 (b : ℝ) := regularizedGradientLength_continuousOn g (y 0) hgD (hy 0) b
  have hU2 (b : ℝ) := regularizedOrderedTwoJacobian_continuousOn g y hgD hy b
  have hAc (b : ℝ) : ContinuousOn (Function.uncurry (A b)) (D ×ˢ univ) :=
    ((contMDiffOn_scalar_of_joint_metric_normed g hgD.contMDiffOn).continuousOn.abs.mul
      (hU2 b))
  have htime : Icc s d ⊆ Icc a T := Icc_subset_Icc has hdT.le
  have haT := has.trans_lt (hsd.trans hdT)
  have hi (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (D ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : Integrable (F t) (ν t) := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp (hF.uncurry_left t (hsub ht))).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
  have hm (U : ℝ → ℝ → M → ℝ)
      (hU : ∀ b, ContinuousOn (Function.uncurry (U b)) (D ×ˢ univ))
      (herr : ∀ t x, U β t x - U 0 t x ∈ Icc (0 : ℝ) β)
      (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, U 0 t x ∂ν t) ≤ ∫ x, U β t x ∂ν t ∧
      (∫ x, U β t x ∂ν t) ≤ (∫ x, U 0 t x ∂ν t) + β := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (htime ht).1 (htime ht).2 hTb p
    constructor
    · exact integral_mono (hi _ (hU 0) t ht) (hi _ (hU β) t ht)
        (fun x => sub_nonneg.mp (herr t x).1)
    · have hh := integral_mono (hi _ (hU β) t ht)
        ((hi _ (hU 0) t ht).add (integrable_const (μ := ν t) β))
        (fun x => by
          change U β t x ≤ U 0 t x + β
          linarith only [(herr t x).2])
      have hadd := integral_add (hi _ (hU 0) t ht) (integrable_const (μ := ν t) β)
      change (∫ x, U 0 t x + β ∂ν t) =
        (∫ x, U 0 t x ∂ν t) + (∫ _, β ∂ν t) at hadd
      change (∫ x, U β t x ∂ν t) ≤ ∫ x, U 0 t x + β ∂ν t at hh
      rw [hadd] at hh
      simpa only [integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, one_mul] using hh
  have h1s := hm U1 hU1
    (regularizedGradientLength_sub_unregularized_mem_Icc g (y 0) hβ.le) s
    (left_mem_Icc.mpr hsd.le)
  have h1d := hm U1 hU1
    (regularizedGradientLength_sub_unregularized_mem_Icc g (y 0) hβ.le) d
    (right_mem_Icc.mpr hsd.le)
  have h2s := hm U2 hU2
    (regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc g y hβ.le) s
    (left_mem_Icc.mpr hsd.le)
  have h2d := hm U2 hU2
    (regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc g y hβ.le) d
    (right_mem_Icc.mpr hsd.le)
  have hAt (b : ℝ) :=
    (hK.continuousOn_conjugate_moving_integral hg haT hTb p htime (A b)
      ((hAc b).mono (prod_mono hsub Subset.rfl))).intervalIntegrable_of_Icc
        (μ := volume) hsd.le
  have hscalar : (∫ t in s..d, ∫ x, A 0 t x ∂ν t) ≤
      ∫ t in s..d, ∫ x, A β t x ∂ν t := by
    apply intervalIntegral.integral_mono_on hsd.le (hAt 0) (hAt β)
    intro t ht
    apply integral_mono (hi _ (hAc 0) t ht) (hi _ (hAc β) t ht)
    intro x
    exact mul_le_mul_of_nonneg_left
      (sub_nonneg.mp (regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc
        g y hβ.le t x).1) (abs_nonneg _)
  have hwin := hS.slicing_charge_window_identity y hJ hy hK hg has hsd hdT hTb
    hband hsub hβ p
  dsimp only at hwin
  change (∫ t in s..d, ∫ x, twoCoordinateSlicingCharge g y β t x ∂ν t) =
    (∫ t in s..d, ∫ x, A β t x ∂ν t) +
    2 * (∫ t in s..d, ∫ x,
      normSq0S (g t) x 2 (hessTensorAt (g t) (y 0 t) x) +
      normSq0S (g t) x 2 (hessTensorAt (g t) (y 1 t) x) ∂ν t) +
    ((∫ x, U1 β s x ∂ν s) - ∫ x, U1 β d x ∂ν d) +
    ((∫ x, U2 β s x ∂ν s) - ∫ x, U2 β d x ∂ν d) at hwin
  change (∫ t in s..d, ∫ x, A 0 t x ∂ν t) +
    2 * (∫ t in s..d, ∫ x,
      normSq0S (g t) x 2 (hessTensorAt (g t) (y 0 t) x) +
      normSq0S (g t) x 2 (hessTensorAt (g t) (y 1 t) x) ∂ν t) +
    ((∫ x, U1 0 s x ∂ν s) - ∫ x, U1 0 d x ∂ν d) +
    ((∫ x, U2 0 s x ∂ν s) - ∫ x, U2 0 d x ∂ν d) ≤ _
  linarith only [hwin, hscalar, h1s.1, h1d.2, h2s.1, h2d.2]
end DifferentialGeometry.PDE.RicciFlow
