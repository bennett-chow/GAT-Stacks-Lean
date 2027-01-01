/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPerelmanRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelRicciEquation
import RicciFlow.Analysis.Entropy.PerelmanEvolution

/-!
# Actual local Perelman evolution for the same original kernel

The actual supplied kernel constructs the backward heat interface. The local
potential equation, exact squared-defect v evolution and adjoint inequality
follow without any Harnack sign, entropy asymptotic or weighted identity input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Flow
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

omit [I.Boundaryless] in
/-- The original earlier-variable equation is the actual evolving-volume
adjoint equation at each strictly interior time, for an arbitrary metric family. -/
theorem kernel_heatAdjoint_eq_zero
    {g : ℝ → SmoothRiemannianMetric I M} {a b T t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hT : T ≤ b) (ht : t ∈ Ioo a T) (p x : M) :
    heatAdjoint g (fun r y => K p T y r) t x = 0 := by
  have hd := (hK.adjoint t T ht.1.le ht.2 hT p x).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  rw [volumeRateWithin_eq_half_traceTimeDerivMetric g ⟨ht.1, ht.2.trans_le hT⟩ x] at hd
  unfold heatAdjoint
  rw [hd.deriv]
  change -(-sliceLaplacian g t (fun y => K p T y t) x -
    (1 / 2 : ℝ) * traceTimeDerivMetric I g t x * K p T x t) -
      sliceLaplacian g t (fun y => K p T y t) x -
        (1 / 2 : ℝ) * traceTimeDerivMetric I g t x * K p T x t = 0
  ring

/-- The same supplied Ricci kernel constructs every field of the genuine
backward heat interface on the exact reflected open interval. -/
theorem terminalDensity_isHeatPotOn {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T τ₀ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hτ₀ : τ₀ ∈ Ioo 0 (T - a)) (p : M) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.openInterval 0 (T - a) τ₀ hτ₀)
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x)
      (terminalDensity K p T) :=
  isHeatPotOn_reverse_of_heatAdjoint_eq_zero (u := fun r y => K p T y r) S hS hτ₀
    (fun _ ht => hreg ⟨ht.1, ht.2.trans_le hT⟩)
    ((hK.smooth.contMDiffOn_fixed_pole hT p).mono
      (Set.prod_mono Ioo_subset_Ico_self Subset.rfl))
    (fun _ ht x => kernel_heatAdjoint_eq_zero hK hT ht p x)

/-- The exact normalized potential of the actual kernel satisfies its Ricci
backward equation, with the dimension term and scalar-curvature sign unchanged. -/
theorem terminalPotential_hasDerivAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hτ : τ ∈ Ioo 0 (T - a)) (p x : M) :
    let g := S.base.metric (T - τ)
    let f := terminalPotential (Module.finrank ℝ E) K p T τ
    HasDerivAt (fun r => terminalPotential (Module.finrank ℝ E) K p T r x)
      (sliceLaplacian S.base.metric (T - τ) f x -
        g.inner x (gradientFun g f x) (gradientFun g f x) + S.scalar (T - τ) x -
        (Module.finrank ℝ E : ℝ) / (2 * τ)) τ :=
  perelmanPotential_backward_evolution S T (terminalDensity K p T)
    (terminalDensity_isHeatPotOn S hS hreg hK hT hτ p) hτ hτ.1
    (fun y => terminalDensity_pos hK hT ⟨hτ.1, hτ.2.le⟩ p y) x

/-- The local Perelman evolution has the exact nonnegative squared soliton
defect, evaluated using the actual metric, Ricci tensor and Hessian. -/
theorem terminalV_hasDerivAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hτ : τ ∈ Ioo 0 (T - a)) (p x : M) :
    let g := S.base.metric (T - τ)
    let f := terminalPotential (Module.finrank ℝ E) K p T τ
    let hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
      (terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp_contMDiff
        (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨⟨hτ.1, hτ.2.le⟩, mem_univ y⟩)
    HasDerivAt (fun r => terminalV S K p T r x)
      (sliceLaplacian S.base.metric (T - τ) (terminalV S K p T τ) x -
        S.scalar (T - τ) x * terminalV S K p T τ x -
        2 * τ * normSq0S g x 2
          (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
            (1 / (2 * τ)) • metricTensor0S g x) * terminalDensity K p T τ x) τ := by
  have hu := terminalDensity_isHeatPotOn S hS hreg hK hT hτ p
  have hp : ∀ r ∈ (RealTimeInterval.openInterval 0 (T - a) τ hτ).regular ∩ Ioi (0 : ℝ),
      ∀ y, 0 < terminalDensity K p T r y := by
    intro r hr y
    exact terminalDensity_pos hK hT ⟨hr.1.1, hr.1.2.le⟩ p y
  have hh := slicePerelmanV_backward_evolution S hS T (terminalDensity K p T) hu hp
    hτ hτ.1 (hreg ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) x
  simpa only [terminalV_eq_slicePerelmanV] using! hh

/-- The actual local Perelman identity gives the adjoint inequality for the
same kernel. It does not assume or conclude the pointwise Harnack sign. -/
theorem terminalV_heatAdjoint_nonpos {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T t : ℝ} (hreg : Ioo a b ⊆ D.regular)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (ht : t ∈ Ioo a T) (p x : M) :
    heatAdjoint S.base.metric (fun r => terminalV S K p T (T - r)) t x ≤ 0 := by
  have hh := heatAdjoint_slicePerelmanV_nonpos (u := fun r y => K p T y r) S hS
    (fun _ hr => hreg ⟨hr.1, hr.2.trans_le hT⟩)
    ((hK.smooth.contMDiffOn_fixed_pole hT p).mono
      (Set.prod_mono Ioo_subset_Ico_self Subset.rfl))
    (fun r hr y => hK.positive r T hr.1.le hr.2 hT p y)
    (fun _ hr y => kernel_heatAdjoint_eq_zero hK hT hr p y) ht x
  have he : (fun r => terminalV S K p T (T - r)) =
      (fun r => slicePerelmanV (S.base.metric r) (fun y => K p T y r) (T - r)) := by
    funext r
    rw [terminalV_eq_slicePerelmanV]
    change slicePerelmanV (S.base.metric (T - (T - r)))
      (fun y => K p T y (T - (T - r))) (T - r) = _
    simp only [sub_sub_cancel]
  rw [he]
  exact hh

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
