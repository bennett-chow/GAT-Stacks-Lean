/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedHarnack
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import DifferentialGeometry.Geometry.Operator.LaplacianExponential

/-!
# Physical-time evolution of the actual normalized kernel potential

These exact identities supply the exponential test in Bamler III
`eq_int_M_ealph_computation`. They do not assume Harnack nonpositivity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The physical earlier-time derivative of the actual normalized potential,
with the exact scalar-curvature and Gaussian normalization terms. -/
theorem kernelPotential_earlier_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p x : M) :
    let f := kernelPotential S.base.metric K t T p
    HasDerivAt (fun r => kernelPotential S.base.metric K r T p x)
      (-sliceLaplacian S.base.metric t f x + normGradSqFun (S.base.metric t) f x -
        metricScalarAt (S.base.metric t) x + (Module.finrank ℝ E : ℝ) / (2 * (T - t))) t := by
  have hK' := hK.restrict hg le_rfl (ht.1.trans ht.2) hTb
  have hτ : T - t ∈ Ioo 0 (T - a) :=
    ⟨sub_pos.mpr ht.2, sub_lt_sub_left ht.1 T⟩
  have hd := terminalPotential_hasDerivAt S hS hflow hK' le_rfl hτ p x
  have heq (r : ℝ) (hr : r ∈ Ioo a T) :
      terminalPotential (Module.finrank ℝ E) K p T (T - r) =
        kernelPotential S.base.metric K r T p := by
    unfold terminalPotential
    have hu : terminalDensity K p T (T - r) = (fun y => K p T y r) := by
      funext y
      simp only [terminalDensity, sub_sub_cancel]
    rw [hu, perelmanPotential_eq_kernelPotential hK hr.1.le hr.2 hTb p]
  have hh := hd.comp t ((hasDerivAt_id t).const_sub T)
  dsimp only at hh ⊢
  simp only [sub_sub_cancel, heq t ht] at hh
  have hh' : HasDerivAt (fun r => terminalPotential (Module.finrank ℝ E) K p T (T - r) x)
      (-sliceLaplacian S.base.metric t (kernelPotential S.base.metric K t T p) x +
        normGradSqFun (S.base.metric t) (kernelPotential S.base.metric K t T p) x -
        metricScalarAt (S.base.metric t) x + (Module.finrank ℝ E : ℝ) / (2 * (T - t))) t := by
    apply hh.congr_deriv
    change (_ - normGradSqFun (S.base.metric t) (kernelPotential S.base.metric K t T p) x +
      metricScalarAt (S.base.metric t) x - _) * -1 = _
    ring
  apply hh'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact congrFun (heq r hr).symm x

/-- The source heat-operator identity, expressed by the actual scalar bracket. -/
theorem kernelPotential_heat_eq_bracket
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p x : M) :
    let f := kernelPotential S.base.metric K t T p
    deriv (fun r => kernelPotential S.base.metric K r T p x) t -
      sliceLaplacian S.base.metric t f x =
    -perelmanDifferentialBracket (S.base.metric t) (T - t) f x / (T - t) +
      f x / (T - t) - (Module.finrank ℝ E : ℝ) / (2 * (T - t)) := by
  dsimp only
  rw [(kernelPotential_earlier_hasDerivAt S hS hflow hg hK ht hTb p x).deriv]
  unfold perelmanDifferentialBracket sliceLaplacian
  field_simp [(sub_pos.mpr ht.2).ne']
  ring

/-- The exponential test has the exact heat-operator formula for every real
exponent. No smallness, sign or entropy hypothesis is needed. -/
theorem exp_kernelPotential_heat_eq
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p x : M) (α : ℝ) :
    let f := kernelPotential S.base.metric K t T p
    deriv (fun r => Real.exp (α * kernelPotential S.base.metric K r T p x)) t -
      sliceLaplacian S.base.metric t (fun y => Real.exp (α * f y)) x =
    (α * (-perelmanDifferentialBracket (S.base.metric t) (T - t) f x / (T - t) +
      f x / (T - t) - (Module.finrank ℝ E : ℝ) / (2 * (T - t))) -
      α ^ 2 * normGradSqFun (S.base.metric t) f x) * Real.exp (α * f x) := by
  let f := kernelPotential S.base.metric K t T p
  let g := S.base.metric t
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨⟨ht.1.le, ht.2⟩, mem_univ y⟩)
  have hl : laplacian (LeviCivita g) g (fun y => α * f y) x =
      α * laplacian (LeviCivita g) g f x :=
    laplacian_const_smul (LeviCivita g) g α (hf.mdifferentiable (by simp))
      ((gradFun_contMDiff_total g hf).mdifferentiableAt (by simp))
  have hg' : gradientFun g (fun y => α * f y) x = α • gradientFun g f x :=
    gradientFun_const_smul g α (hf.mdifferentiableAt (by simp))
  have hlap := laplacian_exp (LeviCivita g) g (φ := fun y => α * f y)
    (((contMDiff_const (c := α)).mul hf).contMDiffAt.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
      (x := x)
  rw [hl, hg'] at hlap
  simp only [map_smul, smul_apply, smul_eq_mul] at hlap
  have hd := ((kernelPotential_earlier_hasDerivAt S hS hflow hg hK ht hTb p x).const_mul α).exp
  dsimp only at hd ⊢
  rw [hd.deriv]
  change Real.exp (α * f x) * (α * (-laplacian (LeviCivita g) g f x +
      normGradSqFun g f x - metricScalarAt g x + _)) -
      laplacian (LeviCivita g) g (fun y => Real.exp (α * f y)) x = _
  rw [hlap]
  change Real.exp (α * f x) * (α * (-laplacian (LeviCivita g) g f x +
      normGradSqFun g f x - metricScalarAt g x + _)) -
      Real.exp (α * f x) * (α * laplacian (LeviCivita g) g f x +
        α * (α * normGradSqFun g f x)) = _
  unfold perelmanDifferentialBracket
  change _ = (α * (-( (T - t) * (2 * laplacian (LeviCivita g) g f x -
    normGradSqFun g f x + metricScalarAt g x) + f x - (Module.finrank ℝ E : ℝ)) /
    (T - t) + f x / (T - t) - (Module.finrank ℝ E : ℝ) / (2 * (T - t))) -
    α ^ 2 * normGradSqFun g f x) * Real.exp (α * f x)
  field_simp [(sub_pos.mpr ht.2).ne']
  ring

end RicciFlow.Bamler.Entropy
