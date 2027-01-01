/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Entropy.PointedHarnack
import RicciFlow.Analysis.Heat.Evolving.KernelPerelmanEvolution
import RicciFlow.Analysis.Heat.Evolving.KernelPerelmanRegularity
import RicciFlow.Analysis.Parabolic.HeatAdjoint

/-! # The actual Perelman weight for source-test Hessian estimates

The signed density is literally (w-|W|)K for the original closed kernel.
Its smoothness, sign, adjoint inequality and domination of |W-w|K are derived.
No independent density, mass, terminal entropy law or adjoint premise is used.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open _root_.RicciFlow.Analysis.Parabolic _root_.RicciFlow.Bamler.Entropy
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] in
private theorem weight_line_differentiable {a T t : ℝ} {v : ℝ → M → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioo a T ×ˢ univ))
    (ht : t ∈ Ioo a T) (x : M) : DifferentiableAt ℝ (fun r => v r x) t := by
  have h := (hv (t,x) ⟨ht,mem_univ x⟩).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
  have line := (h.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
  exact line.differentiableAt (by simp)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem weight_adjoint_sub_const_mul (g : ℝ → SmoothRiemannianMetric I M)
    {a T t : ℝ} {v ρ : ℝ → M → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Ioo a T ×ˢ univ))
    (hρ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry ρ) (Ioo a T ×ˢ univ))
    (ht : t ∈ Ioo a T) (c : ℝ) (x : M) :
    heatAdjoint g (fun r y => v r y-c*ρ r y) t x =
      heatAdjoint g v t x-c*heatAdjoint g ρ t x := by
  have hvt := weight_line_differentiable (I := I) (v := v) hv ht x
  have hρt := weight_line_differentiable (I := I) (v := ρ) hρ ht x
  have hvs : ContMDiff I 𝓘(ℝ) ∞ (v t) := hv.comp_contMDiff
    (f := fun y : M => (t,y)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have hρs : ContMDiff I 𝓘(ℝ) ∞ (ρ t) := hρ.comp_contMDiff
    (f := fun y : M => (t,y)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨ht,mem_univ _⟩)
  have hcs : ContMDiff I 𝓘(ℝ) ∞ (fun y => c*ρ t y) := contMDiff_const.mul hρs
  have sub := laplacian_sub (LeviCivita (g t)) (g t)
    (hvs.mdifferentiable (by simp)) (hcs.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt (g t) (hvs x)).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt (g t) (hcs x)).mdifferentiableAt (by simp))
  have mul : laplacian (LeviCivita (g t)) (g t) (fun y => c*ρ t y) x =
      c*laplacian (LeviCivita (g t)) (g t) (ρ t) x :=
    laplacian_const_smul (LeviCivita (g t)) (g t) c
      (hρs.mdifferentiable (by simp))
      ((gradientFun_contMDiffAt (g t) (hρs x)).mdifferentiableAt (by simp))
  have hdc : deriv (fun r => c*ρ r x) t = c*deriv (fun r => ρ r x) t :=
    (hρt.hasDerivAt.const_mul c).deriv
  unfold heatAdjoint
  rw [deriv_fun_sub hvt (hρt.const_mul c),hdc,sub,mul]
  ring

/-- The actual signed Perelman density used in the weighted Bochner step. -/
def closedTangentPerelmanSignedWeight {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (T : ℝ) (p : M) (W r : ℝ) (x : M) : ℝ :=
  terminalV S K p T (T-r) x-|W| * K p T x r

omit [I.Boundaryless] in
/-- The signed weight retains the original kernel and actual scalar bracket. -/
theorem closedTangent_perelman_weight_eq_bracket {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J)
    {a b t T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b) (p : M) (W : ℝ) (x : M) :
    closedTangentPerelmanSignedWeight S K T p W t x =
      (perelmanDifferentialBracket (S.base.metric t) (T-t)
        (kernelPotential S.base.metric K t T p) x-|W|)*K p T x t := by
  unfold closedTangentPerelmanSignedWeight
  rw [terminalV_eq_kernel_bracket_mul_density S hK hat htT hTb p x]
  ring

/-- The weight has its true nonpositive sign, including the earliest source face. -/
theorem closedTangent_perelman_weight_nonpos [NeZero (Module.finrank ℝ E)]
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b) (p : M) (W : ℝ) (x : M) :
    closedTangentPerelmanSignedWeight S K T p W t x ≤ 0 := by
  rw [closedTangent_perelman_weight_eq_bracket S hK hat htT hTb p W x]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK
      hat htT hTb p x).trans (abs_nonneg W))) (hK.positive t T hat htT hTb p x).le

/-- The negative weight dominates the literal scalar-defect density. -/
theorem closedTangent_perelman_weight_dominates_scalar_error [NeZero (Module.finrank ℝ E)]
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b) (p : M) (W : ℝ) (x : M) :
    |W-perelmanDifferentialBracket (S.base.metric t) (T-t)
      (kernelPotential S.base.metric K t T p) x| * K p T x t ≤
        -closedTangentPerelmanSignedWeight S K T p W t x := by
  have hw := kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK hat htT hTb p x
  have bound := abs_sub_le W 0 (perelmanDifferentialBracket (S.base.metric t) (T-t)
    (kernelPotential S.base.metric K t T p) x)
  simp only [sub_zero,zero_sub,abs_neg,abs_of_nonpos hw] at bound
  have scaled := mul_le_mul_of_nonneg_right bound (hK.positive t T hat htT hTb p x).le
  rw [closedTangent_perelman_weight_eq_bracket S hK hat htT hTb p W x]
  linarith only [scaled]

/-- Joint smoothness uses the same actual closed kernel and metric family. -/
theorem closedTangent_perelman_weight_joint_smooth {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) {a b T : ℝ}
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hTb : T ≤ b) (p : M) (W : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (closedTangentPerelmanSignedWeight S K T p W))
      (Ioo a T ×ˢ univ) :=
  ((terminalV_forward_contMDiffOn S hg hK hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)).sub
      (contMDiffOn_const.mul ((hK.smooth.contMDiffOn_fixed_pole hTb p).mono
        (prod_mono Ioo_subset_Ico_self Subset.rfl)))

/-- The actual Perelman weight has the required adjoint sign. The kernel is
restricted to the same pre-pole window, without changing its density. -/
theorem closedTangent_perelman_weight_adjoint_nonpos {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S) {a b t T : ℝ}
    (hflow : Ioo a T ⊆ J.regular) (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hTb : T ≤ b) (ht : t ∈ Ioo a T) (p : M) (W : ℝ) (x : M) :
    heatAdjoint S.base.metric (closedTangentPerelmanSignedWeight S K T p W) t x ≤ 0 := by
  have hK' := hK.restrict hg le_rfl (ht.1.trans ht.2) hTb
  have hv := terminalV_heatAdjoint_nonpos S hS hflow hK' (le_refl T) ht p x
  have hvSmooth := (terminalV_forward_contMDiffOn S hg hK hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hρSmooth := (hK.smooth.contMDiffOn_fixed_pole hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  change heatAdjoint S.base.metric
    (fun r y => terminalV S K p T (T-r) y-|W| * K p T y r) t x ≤ 0
  rw [weight_adjoint_sub_const_mul (I := I) S.base.metric
    (v := fun r y => terminalV S K p T (T-r) y) (ρ := fun r y => K p T y r)
    hvSmooth hρSmooth ht (|W|) x,
    kernel_heatAdjoint_eq_zero hK hTb ht p x,mul_zero,sub_zero]
  exact hv

end RicciFlow.VolumeDichotomy
