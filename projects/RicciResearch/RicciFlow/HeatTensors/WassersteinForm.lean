/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPoissonInverse

/-!
# The transport-potential tensor of the evolving heat measure

The bilinear form uses the constructed normalized Poisson inverse. Its
identification with the quadratic transport metric is a separate theorem.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

/-- The bilinear form obtained by pulling back weighted Dirichlet energy along
the actual normalized transport-potential map. -/
def kernelWassersteinForm (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (smoothWeightedEnergy (g s) (kernelLogWeight hK has hst htb x)).compl₁₂
    (kernelPotential hK has hst htb hg hSR x) (kernelPotential hK has hst htb hg hSR x)

/-- The tensor is the integral of the gradients at the fixed earlier metric. -/
theorem kernelWassersteinForm_apply (x : M) (v w : TangentSpace I x) :
    kernelWassersteinForm hK has hst htb hg hSR x v w =
      ∫ y, (g s).inner y (gradFun (g s) (kernelPotential hK has hst htb hg hSR x v) y)
        (gradFun (g s) (kernelPotential hK has hst htb hg hSR x w) y)
          ∂conjugateKernelMeasure g K t x s := by
  rw [← weightedVolume_kernelLogWeight hK has hst htb x]
  exact smoothWeightedEnergy_apply (g s) _ _ _

/-- Symmetry follows from the actual Riemannian energy pairing. -/
theorem kernelWassersteinForm_symm (x : M) (v w : TangentSpace I x) :
    kernelWassersteinForm hK has hst htb hg hSR x v w =
      kernelWassersteinForm hK has hst htb hg hSR x w v := by
  rw [kernelWassersteinForm_apply, kernelWassersteinForm_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun y => (g s).symm y _ _))

/-- The inverse formula uses the same source score, potential, and heat measure. -/
theorem kernelWassersteinForm_eq_score_potential (x : M) (v w : TangentSpace I x) :
    kernelWassersteinForm hK has hst htb hg hSR x v w =
      ∫ y, kernelScore K t s x v y * kernelPotential hK has hst htb hg hSR x w y
        ∂conjugateKernelMeasure g K t x s := by
  rw [kernelWassersteinForm_symm hK has hst htb hg hSR x v w,
    kernelWassersteinForm_apply, ← kernel_weighted_green hK has hst htb x]
  simp_rw [positiveWeightedLaplacian_kernelPotential]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun y => mul_comm _ _))

/-- The constructed tensor is nonnegative. -/
theorem kernelWassersteinForm_nonneg (x : M) (v : TangentSpace I x) :
    0 ≤ kernelWassersteinForm hK has hst htb hg hSR x v v := by
  rw [kernelWassersteinForm_apply]
  exact integral_nonneg (fun y => metric_inner_self_nonneg (g s) y _)

/-- Its only possible degeneracy is exactly a vanishing source score. -/
theorem kernelWassersteinForm_eq_zero_iff_score (x : M) (v : TangentSpace I x) :
    kernelWassersteinForm hK has hst htb hg hSR x v v = 0 ↔
      ∀ y, kernelScore K t s x v y = 0 := by
  let f := kernelLogWeight hK has hst htb x
  let A := kernelPoissonInverse hK has hst htb hg hSR x
  let q := kernelScoreMeanZero hK has hst htb x v
  let : IsProbabilityMeasure (weightedVolume (g s) f) := by
    dsimp only [f]
    rw [weightedVolume_kernelLogWeight]
    exact hK.isProbabilityMeasure_conjugate has hst.le htb x
  change smoothWeightedEnergy (g s) f (A q).val (A q).val = 0 ↔ _
  rw [smoothWeightedEnergy_self_eq_zero_iff]
  constructor
  · intro h y
    have hq : q = 0 := A.injective (h.trans A.map_zero.symm)
    exact congrArg (fun u : smoothWeightedMeanZero (g s) f => u.val y) hq
  · intro h
    have hq : q = 0 := by
      apply Subtype.ext
      ext y
      exact h y
    rw [hq, A.map_zero]

/-- The exact energy split for every finite-energy weak velocity, now with
the Poisson solution constructed from the evolving heat kernel. -/
theorem kernelPotential_energy_pythagoras (x : M) (v : TangentSpace I x)
    (Z : ∀ y, TangentSpace I y)
    (hZZ : Integrable (fun y => (g s).inner y (Z y) (Z y)) (conjugateKernelMeasure g K t x s))
    (hZ : ∀ h : C^∞⟮I, M; ℝ⟯,
      Integrable (fun y => (g s).inner y (gradFun (g s) h y) (Z y))
        (conjugateKernelMeasure g K t x s) ∧
      (∫ y, (g s).inner y (gradFun (g s) h y) (Z y) ∂conjugateKernelMeasure g K t x s) =
        ∫ y, h y * kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s) :
    (∫ y, (g s).inner y (Z y) (Z y) ∂conjugateKernelMeasure g K t x s) =
      kernelWassersteinForm hK has hst htb hg hSR x v v +
      ∫ y, (g s).inner y
        (Z y - gradFun (g s) (kernelPotential hK has hst htb hg hSR x v) y)
        (Z y - gradFun (g s) (kernelPotential hK has hst htb hg hSR x v) y)
          ∂conjugateKernelMeasure g K t x s := by
  rw [kernelWassersteinForm_apply]
  rw [← weightedVolume_kernelLogWeight hK has hst htb x] at hZZ hZ ⊢
  exact weightedPoisson_energy_pythagoras (g s) _ _ _
    (positiveWeightedLaplacian_kernelPotential hK has hst htb hg hSR x v) Z hZZ hZ

end RicciFlow.HeatTensors
