/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketSourceCommutator
import RicciFlow.Bamler.Entropy.PointedScaledPotential
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity

/-! # The actual ordinary closed-kernel potential supplies its own source

For H=(n/2+W)t+(T-t)f, with the actual logarithmic kernel potential f,
the genuine scalar source is W-w. It is derived from the native closed
kernel and Ricci flow. It is not set to zero on almost-selfsimilar rows.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

omit [I.Boundaryless] in
/-- The actual calibrated age potential is jointly smooth on the strict
source band. Only the original kernel's own regularity is used. -/
theorem closedTangent_kernel_age_potential_joint_smooth
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (p : M) (W : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => ((Module.finrank ℝ E : ℝ)/2+W)*z.1+
        (T-z.1)*kernelPotential g K z.1 T p z.2) (Ioo a T ×ˢ univ) := by
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  exact (contMDiffOn_const.mul contMDiffOn_fst).add
    ((contMDiffOn_const.sub contMDiffOn_fst).mul hf)

/-- The native Perelman identity gives the genuine time derivative of the
actual age potential, with its literal W-w scalar source. -/
theorem closedTangent_kernel_age_potential_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) (W : ℝ) (x : M) :
    let f (r : ℝ) := kernelPotential S.base.metric K r T p
    let H (r : ℝ) (y : M) := ((Module.finrank ℝ E : ℝ)/2+W)*r+(T-r)*f r y
    HasDerivAt (fun r => H r x)
      (sliceLaplacian S.base.metric t (H t) x+W-
        perelmanDifferentialBracket (S.base.metric t) (T-t) (f t) x) t := by
  intro f H
  have hf := kernelPotential_contMDiff hK ht.1.le ht.2 hTb p
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun y => (T-t)*f t y) := contMDiff_const.mul hf
  have lap : sliceLaplacian S.base.metric t (H t) x =
      sliceLaplacian S.base.metric t (fun y => (T-t)*f t y) x :=
    laplacian_add_const (LeviCivita (S.base.metric t)) (S.base.metric t)
      (((Module.finrank ℝ E : ℝ)/2+W)*t)
      (Eventually.of_forall (hs.mdifferentiable (by simp)))
      ((gradientFun_contMDiffAt (S.base.metric t) (hs x)).mdifferentiableAt (by simp))
  have hd := ((hasDerivAt_id t).const_sub T).fun_mul
    (kernelPotential_earlier_hasDerivAt S hS hflow hg hK ht hTb p x)
  simp only [id_eq] at hd
  have known := scaled_kernelPotential_heat_eq_bracket S hS hflow hg hK ht hTb p x
  dsimp only at known
  rw [hd.deriv] at known
  have main := ((hasDerivAt_id t).const_mul ((Module.finrank ℝ E : ℝ)/2+W)).add hd
  apply main.congr_deriv
  rw [lap]
  change ((Module.finrank ℝ E : ℝ)/2+W)*1+
    (-1*f t x+(T-t)*(-sliceLaplacian S.base.metric t (f t) x+
      normGradSqFun (S.base.metric t) (f t) x-metricScalarAt (S.base.metric t) x+
        (Module.finrank ℝ E : ℝ)/(2*(T-t)))) = _
  linarith only [known]

/-- The exact commutator of an actual ordinary closed-kernel potential.
Both Perelman defects are derived from the original flow and kernel; there
is no soliton or zero-source premise. -/
theorem closedTangent_actual_kernel_scalar_heat_commutator
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b) (ht : t ∈ Ioo s d)
    (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo s d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo s d, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r)
    (x : M) :
    let g := S.base.metric
    let f (r : ℝ) := kernelPotential g K r T p
    let H (r : ℝ) (y : M) := ((Module.finrank ℝ E : ℝ)/2+W)*r+(T-r)*f r y
    let w (r : ℝ) (y : M) := perelmanDifferentialBracket (g r) (T-r) (f r) y
    let B (r : ℝ) (y : M) := (T-r)*sliceLaplacian g r (u r) y-
      (g r).inner y (gradientFun (g r) (H r) y) (gradientFun (g r) (u r) y)
    HasDerivAt (fun r => B r x)
      (sliceLaplacian g t (B t) x+
        2*inner0S (g t) x 2 ((T - t) • metricRicciAt (g t) x+
          hessTensorAt (g t) (H t) x-(1 / 2 : ℝ) • metricTensor0S (g t) x)
          (hessTensorAt (g t) (u t) x)-
        (g t).inner x (gradientFun (g t) (fun y => W-w t y) x)
          (gradientFun (g t) (u t) x)) t := by
  intro g f H w B
  have hsub : Ioo s d ⊆ Ioo a T := fun r hr => ⟨has.trans_lt hr.1,hr.2.trans hdT⟩
  have hH : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry H) (Ioo s d ×ˢ univ) :=
    (closedTangent_kernel_age_potential_joint_smooth hK hTb p W).mono
      (prod_mono hsub Subset.rfl)
  have hf := kernelPotential_contMDiff hK (hsub ht).1.le (hsub ht).2 hTb p
  have he : ContMDiff I 𝓘(ℝ) ∞ (fun y => W-w t y) :=
    contMDiff_const.sub (perelmanDifferentialBracket_contMDiff (g t) (T-t) hf)
  have hforced (y : M) : HasDerivAt (fun r => H r y)
      (sliceLaplacian g t (H t) y+(W-w t y)) t := by
    have actual := closedTangent_kernel_age_potential_hasDerivAt S hS hflow hg hK
      (hsub ht) hTb p W y
    apply actual.congr_deriv
    ring
  exact closedTangent_forced_scalar_heat_commutator S hS hg has (hdT.le.trans hTb)
    (hsub.trans hflow) T H u (fun y => W-w t y) hH hu he ht hforced hheat x

end RicciFlow.VolumeDichotomy
