/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeNormalizedKernel
import RicciFlow.Analysis.Heat.Evolving.HodgeNormalizedKernelIntegral
import RicciFlow.Geometry.Flow.RicciFlow.CotangentGaugeMap

/-! The actual heat kernel and normalized adjoint in the constructed
fixed cotangent bundle with terminal fiber metric. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "ι" => ricciFlowCovectorGauge g hst.le
  (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => And.symm hp)) hflow

private local instance (x : M) : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
  tensor0SSpaceNormedAddCommGroup 1 x
private local instance (x : M) : NormedSpace ℝ (Tensor0SSpace 1 I x) :=
  tensor0SSpaceNormedSpace 1 x
private local instance (x : M) : TopologicalSpace (Tensor0SSpace 1 I x) :=
  (tensor0SSpaceNormedAddCommGroup 1 x).toUniformSpace.toTopologicalSpace

/-- The heat kernel in the constructed fixed metric bundle. The initial
fiber is carried to the time-s cotangent fiber before applying the geometric
kernel. The terminal identification is the identity by construction. -/
def oneFormHeatFixedBundleKernel (x y : M) :
    Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 1 I x :=
  (oneFormHeatKernel g hst hg hflow x y).comp (ι s y).toContinuousLinearMap

/-- The fixed-bundle kernel recovers the entire actual propagated form
by a Bochner integral with the initial-time volume measure. -/
theorem oneFormHeatFixedBundleKernel_integral (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    (∫ y, oneFormHeatFixedBundleKernel g hst hg hflow x y ((ι s y).symm (η y))
      ∂riemannianVolumeMeasure I M (g s)) = oneFormHeatMap g hst hg hflow η x := by
  have he (y : M) :
      oneFormHeatFixedBundleKernel g hst hg hflow x y ((ι s y).symm (η y)) =
        oneFormHeatKernel g hst hg hflow x y (η y) := by
    change oneFormHeatKernel g hst hg hflow x y (ι s y ((ι s y).symm (η y))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (integral_congr_ae (Filter.Eventually.of_forall he)).trans
    (oneFormHeatKernel_integral g hst hg hflow x η)

/-- The normalized fixed-bundle kernel uses the same scalar heat density. -/
def oneFormHeatFixedBundleNormalizedKernel (K : KernelFunction M) (x y : M) :
    Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 1 I x :=
  (oneFormHeatNormalizedKernel g hst hg hflow K x y).comp (ι s y).toContinuousLinearMap

/-- Normalization commutes with the constructed bundle identification. -/
theorem oneFormHeatFixedBundleNormalizedKernel_eq (K : KernelFunction M) (x y : M) :
    oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K x y =
      (K x t y s)⁻¹ • oneFormHeatFixedBundleKernel g hst hg hflow x y := by
  ext a
  rfl

variable {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

include hK in
/-- The normalized fixed-bundle kernel represents the entire propagated
covector by expectation under the conjugate heat probability measure. -/
theorem oneFormHeatFixedBundleNormalizedKernel_integral (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    (∫ y, oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K x y ((ι s y).symm (η y))
      ∂conjugateKernelMeasure g K t x s) = oneFormHeatMap g hst hg hflow η x := by
  have he (y : M) :
      oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K x y ((ι s y).symm (η y)) =
        oneFormHeatNormalizedKernel g hst hg hflow K x y (η y) := by
    change oneFormHeatNormalizedKernel g hst hg hflow K x y (ι s y ((ι s y).symm (η y))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (integral_congr_ae (Filter.Eventually.of_forall he)).trans
    (oneFormHeatNormalizedKernel_integral g hst hg hflow hK x η)

/-- The fixed-metric adjoint is obtained by transporting the actual
endpoint-metric adjoint back to the terminal metric at the initial point. -/
def oneFormHeatFixedBundleNormalizedKernelAdjoint (x y : M) :
    Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I y :=
  (ι s y).symm.toContinuousLinearMap.comp
    (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y)

/-- This is the adjoint for the fixed terminal metric in both fibers. -/
theorem oneFormHeatFixedBundleNormalizedKernel_adjoint_pairing (x y : M)
    (a : Tensor0SSpace 1 I y) (b : Tensor0SSpace 1 I x) :
    inner0S (g t) x 1 (oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K x y a) b =
      inner0S (g t) y 1 a
        (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK x y b) := by
  change inner0S (g t) x 1
    (oneFormHeatNormalizedKernel g hst hg hflow K x y (ι s y a)) b = _
  rw [oneFormHeatNormalizedKernel_adjoint_pairing g hst hg hflow hK]
  have hi := ricciFlowCovectorGauge_isometry g hst.le
    (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩))
    hflow s ⟨le_rfl, hst.le⟩ y a
    ((ι s y).symm (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y b))
  change inner0S (g s) y 1 (ι s y a)
    (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y b) =
      inner0S (g t) y 1 a
        ((ι s y).symm (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y b))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hi

/-- The target form in the original time-s cotangent bundle is precisely
the gauge image of the fixed-bundle adjoint applied to the source metric dual. -/
theorem oneFormHeatTargetForm_eq_gauge_fixedBundleAdjoint (x y : M)
    (v : TangentSpace I x) :
    oneFormHeatTargetForm g hst hg hflow hK x v y =
      ι s y (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK x y
        (dualToCotangent (tangentFlatLinear (g t) x v))) := by
  change _ = ι s y ((ι s y).symm
    (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y
      (dualToCotangent (tangentFlatLinear (g t) x v))))
  rw [ContinuousLinearEquiv.apply_symm_apply, oneFormHeatNormalizedKernelAdjoint_flat]

/-- The fixed-bundle adjoint has the same pointwise Gram pairing as the
original geometric adjoint; the changing cotangent metric cancels exactly. -/
theorem oneFormHeatFixedBundleAdjoint_gram (x y : M)
    (a b : Tensor0SSpace 1 I x) :
    inner0S (g t) y 1
      (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK x y a)
      (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK x y b) =
    inner0S (g s) y 1
      (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y a)
      (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y b) :=
  ricciFlowCovectorGauge_symm_isometry g hst.le
    (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩))
    hflow s ⟨le_rfl, hst.le⟩ y _ _

include hK in
/-- Pointwise domination of the actual fixed-bundle kernel uses the
fixed terminal fiber metrics at both endpoints. -/
theorem oneFormHeatFixedBundleKernel_norm_le (x y : M) (a : Tensor0SSpace 1 I y) :
    Real.sqrt (normSq0S (g t) x 1 (oneFormHeatFixedBundleKernel g hst hg hflow x y a)) ≤
      K x t y s * Real.sqrt (normSq0S (g t) y 1 a) := by
  have hi : normSq0S (g s) y 1 (ι s y a) = normSq0S (g t) y 1 a := by
    rw [normSq0S_eq_inner, normSq0S_eq_inner]
    exact ricciFlowCovectorGauge_isometry g hst.le
      (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩))
      hflow s ⟨le_rfl, hst.le⟩ y a a
  exact (oneFormHeatKernel_norm_le g hst hg hflow hK x y (ι s y a)).trans_eq
    (congrArg (fun n => K x t y s * Real.sqrt n) hi)

include hK in
/-- The normalized fixed-bundle kernel is a contraction pointwise. -/
theorem oneFormHeatFixedBundleNormalizedKernel_norm_le (x y : M)
    (a : Tensor0SSpace 1 I y) :
    Real.sqrt (normSq0S (g t) x 1
      (oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K x y a)) ≤
        Real.sqrt (normSq0S (g t) y 1 a) := by
  have hi : normSq0S (g s) y 1 (ι s y a) = normSq0S (g t) y 1 a := by
    rw [normSq0S_eq_inner, normSq0S_eq_inner]
    exact ricciFlowCovectorGauge_isometry g hst.le
      (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩))
      hflow s ⟨le_rfl, hst.le⟩ y a a
  exact (oneFormHeatNormalizedKernel_norm_le g hst hg hflow hK x y (ι s y a)).trans_eq
    (congrArg Real.sqrt hi)

/-- The adjoint is a contraction for the same fixed fiber metrics. -/
theorem oneFormHeatFixedBundleNormalizedKernelAdjoint_norm_le (x y : M)
    (a : Tensor0SSpace 1 I x) :
    Real.sqrt (normSq0S (g t) y 1
      (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK x y a)) ≤
        Real.sqrt (normSq0S (g t) x 1 a) := by
  rw [normSq0S_eq_inner, oneFormHeatFixedBundleAdjoint_gram, ← normSq0S_eq_inner]
  exact oneFormHeatNormalizedKernelAdjoint_norm_le g hst hg hflow hK x y a

end RicciFlow.Analysis.Heat.Evolving
