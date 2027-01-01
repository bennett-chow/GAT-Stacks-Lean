/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelHarnackMonotonicity
import RicciFlow.Analysis.Entropy.SolitonDefectRegularity

/-!
# Exact signed weighted Perelman dissipation for the same kernel

The exact local identity is paired with the actual forward heat evolution.
The resulting derivative retains the actual squared Ricci-Hessian defect and
the actual moving volume. Positivity of the test is unnecessary for the identity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Flow
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual forward-volume adjoint of the same kernel's Perelman density
is exactly its negative squared soliton defect source. -/
theorem terminalV_heatAdjoint_eq {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hτ : τ ∈ Ioo 0 (T - a)) (p x : M) :
    let g := S.base.metric (T - τ)
    let f := terminalPotential (Module.finrank ℝ E) K p T τ
    let hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
      (terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp_contMDiff
        (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨⟨hτ.1, hτ.2.le⟩, mem_univ y⟩)
    heatAdjoint S.base.metric (fun r => terminalV S K p T (T - r)) (T - τ) x =
      -2 * τ * normSq0S g x 2
        (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
          (1 / (2 * τ)) • metricTensor0S g x) * terminalDensity K p T τ x := by
  rw [heatAdjoint_reverse_eq S hS T (terminalV S K p T)
    (hreg ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) x, sub_sub_cancel,
    (terminalV_hasDerivAt S hS hreg hK hT hτ p x).deriv]
  dsimp only [sliceLaplacian, SolutionOn.scalar, SolutionFamily.scalar]
  ring

/-- The signed Harnack pairing has the exact squared-defect derivative in the
written blueprint, with coefficient minus twice backward time. -/
theorem harnackPairing_hasDerivAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T s₀ τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hs : s₀ ∈ Ico a T) (hτ : τ ∈ Ioo 0 (T - s₀))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    let g := S.base.metric (T - τ)
    let f := terminalPotential (Module.finrank ℝ E) K p T τ
    let hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
      (terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp_contMDiff
        (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨⟨hτ.1, by linarith [hτ.2, hs.1]⟩, mem_univ y⟩)
    HasDerivAt (harnackPairing S K p T s₀ φ)
      (-2 * τ * ∫ x, normSq0S g x 2
        (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
          (1 / (2 * τ)) • metricTensor0S g x) * terminalDensity K p T τ x *
            kernelEvolution S.base.metric K s₀ φ (T - τ) x
            ∂sliceVolume S.base.metric (T - τ)) τ := by
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => terminalV S K p T (T - q.1) q.2) (Ioo s₀ T ×ˢ univ) :=
    (terminalV_forward_contMDiffOn S hg hK hT p).mono
      (fun _ hq => ⟨⟨hs.1.trans hq.1.1.le, hq.1.2⟩, hq.2⟩)
  have hd := (heat_weight_pairing_hasDerivAt hg hK hs hT
    (t := T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ hφ
    (v := fun r => terminalV S K p T (T - r)) hv).comp_const_sub T τ
  have hd' : HasDerivAt (harnackPairing S K p T s₀ φ)
      (∫ x, heatAdjoint S.base.metric (fun r => terminalV S K p T (T - r)) (T - τ) x *
        kernelEvolution S.base.metric K s₀ φ (T - τ) x ∂sliceVolume S.base.metric (T - τ)) τ := by
    simpa only [sub_sub_cancel, neg_neg, harnackPairing] using! hd
  apply hd'.congr_deriv
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [terminalV_heatAdjoint_eq S hS hreg hK hT ⟨hτ.1, by linarith [hτ.2, hs.1]⟩ p x]
  ring

/-- For nonnegative smooth heat data the exact dissipation derivative is
nonpositive; no terminal value or pointwise sign of v is used. -/
theorem harnackPairing_deriv_nonpos {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T s₀ τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hs : s₀ ∈ Ico a T) (hτ : τ ∈ Ioo 0 (T - s₀))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ x, 0 ≤ φ x) (p : M) :
    deriv (harnackPairing S K p T s₀ φ) τ ≤ 0 := by
  rw [(harnackPairing_hasDerivAt S hS hreg hg hK hT hs hτ hφ p).deriv]
  apply mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hτ.1])
  apply integral_nonneg
  intro x
  exact mul_nonneg
    (mul_nonneg (normSq0S_nonneg _ _ _ _)
      (terminalDensity_pos hK hT ⟨hτ.1, by linarith [hτ.2, hs.1]⟩ p x).le)
    (kernelEvolution_nonneg S.base.metric hK hs.1 (by linarith [hτ.2])
      (by linarith [hτ.1]) hφpos x)

omit [I.Boundaryless] in
/-- The exact squared-defect integrand is genuinely integrable for every
signed smooth heat datum, at all positive ages including the oldest face. -/
theorem harnackPairing_defect_integrable {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {a b T s₀ τ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K) (hT : T ≤ b)
    (hs : s₀ ∈ Ico a T) (hτ : τ ∈ Ioc 0 (T - s₀))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    let g := S.base.metric (T - τ)
    let f := terminalPotential (Module.finrank ℝ E) K p T τ
    let hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
      (terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp_contMDiff
        (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨⟨hτ.1, by linarith [hτ.2, hs.1]⟩, mem_univ y⟩)
    Integrable (fun x => normSq0S g x 2
      (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
        (1 / (2 * τ)) • metricTensor0S g x) * terminalDensity K p T τ x *
          kernelEvolution S.base.metric K s₀ φ (T - τ) x) (sliceVolume S.base.metric (T - τ)) := by
  dsimp only
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T τ) :=
    (terminalDensity_contMDiffOn hK.smooth hT p).comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id)
    (fun y => ⟨⟨hτ.1, by linarith [hτ.2, hs.1]⟩, mem_univ y⟩)
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolution S.base.metric K s₀ φ (T - τ)) :=
    (hK.smoothInitial s₀ ⟨hs.1, hs.2.trans_le hT⟩ φ hφ).comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id)
    (fun y => ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, mem_univ y⟩)
  simpa only [mul_assoc, Pi.mul_apply, Function.comp_def, Function.uncurry, id_eq] using!
    integrable_solitonDefectSq_mul (S.base.metric (T - τ))
    ((terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨⟨hτ.1, by linarith [hτ.2, hs.1]⟩, mem_univ y⟩)) (1 / (2 * τ))
    (hu.continuous.mul hh.continuous)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
