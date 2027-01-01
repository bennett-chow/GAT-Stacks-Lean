/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.ScoreAdjoint
import RicciFlow.HeatTensors.FisherBound
import RicciFlow.Analysis.Heat.Evolving.KernelDirectionalInitial
import RicciFlow.Analysis.Manifold.PrescribedDifferential
import RicciFlow.HeatTensors.WassersteinForm

/-! # Nondegeneracy of the Fisher and transport forms -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
include hK has hst htb hg

/-- A tangent vector with identically zero source score must vanish. -/
theorem kernelScore_eq_zero_imp (x : M) (v : TangentSpace I x)
    (hq : ∀ y, kernelScore K t s x v y = 0) : v = 0 := by
  obtain ⟨φ, hφ, _, hdφ⟩ := exists_contMDiff_mfderiv_eq x ((g t).inner x v)
  have ht := hK.tendsto_directional_earlier hg ⟨has.trans_lt hst, htb⟩ φ
    (hφ.of_le (by simp)) x v
  let : NeBot (𝓝[Ico a t] t) := right_nhdsWithin_Ico_neBot (has.trans_lt hst)
  have hz : (fun r => mvfderiv (I := I) (kernelEvolution g K r φ t) x v) =ᶠ[𝓝[Ico a t] t]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hst).filter_mono nhdsWithin_le_nhds] with r hr hsr
    have hqr := kernelScore_zero_at_intermediate hK has hsr hr.2 htb hg x v hq
    change mfderiv I 𝓘(ℝ, ℝ) (kernelEvolution g K r φ t) x v = 0
    rw [kernelEvolution_directional_eq_score hK hr.1 hr.2 htb φ hφ.continuous]
    simp only [hqr, mul_zero, integral_zero]
    rfl
  have he : mvfderiv (I := I) φ x v = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' hz.symm)
  change mfderiv I 𝓘(ℝ, ℝ) φ x v = 0 at he
  rw [hdφ] at he
  by_contra hv
  exact ((g t).pos x v hv).ne' he

/-- The actual normalized Fisher form is strictly positive on every nonzero
source tangent vector, without a curvature-sign assumption. -/
theorem kernelFisherForm_pos (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < kernelFisherForm hK has hst htb x v v := by
  apply lt_of_le_of_ne (kernelFisherForm_nonneg hK has hst htb x v)
  intro he
  apply hv
  exact kernelScore_eq_zero_imp hK has hst htb hg x v
    ((kernelFisherForm_eq_zero_iff_score hK has hst htb x v).mp he.symm)

private local instance : MeasurableSpace M := borel M

/-- The unnormalized Fisher energy is strictly positive as well. -/
theorem kernelScore_sq_integral_pos (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < ∫ y, (kernelScore K t s x v y)^2 ∂conjugateKernelMeasure g K t x s := by
  have h := kernelFisherForm_pos hK has hst htb hg x v hv
  rw [kernelFisherForm_apply] at h
  simpa only [pow_two] using (pos_of_mul_pos_right h (by positivity : 0 ≤ 2 * (t-s)))

variable [ConnectedSpace M]

/-- The actual gradient-energy transport form is strictly positive on every
nonzero source vector. Its separate metric-speed identification is not used. -/
theorem kernelWassersteinForm_pos
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < kernelWassersteinForm hK has hst htb hg hSR x v v := by
  apply lt_of_le_of_ne (kernelWassersteinForm_nonneg hK has hst htb hg hSR x v)
  intro he
  apply hv
  exact kernelScore_eq_zero_imp hK has hst htb hg x v
    ((kernelWassersteinForm_eq_zero_iff_score hK has hst htb hg hSR x v).mp he.symm)

end RicciFlow.HeatTensors
