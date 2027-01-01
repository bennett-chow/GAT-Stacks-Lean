/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualKernel
import RicciFlow.Geometry.Operator.ScalarGenerator

/-!
# Classical positive-gap regularity of the actual finite parametrix

The original geometric producer gives genuine smooth positive-gap slices and
actual time derivatives. The differential residual is the same causal kernel
used in the correction series, with the canonical potential sign.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- With the original earlier time and pole fixed, the actual parametrix is
jointly smooth in positive later time and the output point. -/
theorem NormalParametrixAtlas.contMDiffOn_parametrix_fixed_pole
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (s : ℝ) (y : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normalParametrix g d.coefficients d.domain d.radius N s (p.1, y, p.2))
      ((J ∩ Ioi s) ×ˢ univ) := by
  have h := contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base d.radius N
    d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero
  exact h.comp (contMDiffOn_const.prodMk
    (contMDiffOn_fst.prodMk (contMDiffOn_const.prodMk contMDiffOn_snd)))
    (fun p hp => ⟨hp.1.2, d.full_base _ hp.1.1 y⟩)

omit [I.Boundaryless] [T2Space M] in
/-- The actual positive-gap parametrix has genuine spatial smoothness and a
pointwise derivative equal to its canonical generator plus the original residual. -/
theorem NormalParametrixAtlas.parametrix_pointwise_generator
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (s : ℝ) (y : M) (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) (hst : s < t) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)) ∧
      ∀ x : M, HasDerivAt
        (fun r => normalParametrix g d.coefficients d.domain d.radius N s (r, y, x))
        (laplacianSubPotential (g t) (Q t)
          (fun v => normalParametrix g d.coefficients d.domain d.radius N s (t, y, v)) x +
          normalResidualKernel g Q d.coefficients d.domain d.radius N (t, x) (s, y)) t := by
  have h := d.contMDiffOn_parametrix_fixed_pole b g Q N s y
  refine ⟨?_, ?_⟩
  · rw [← contMDiffOn_univ]
    exact h.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨⟨ht, hst⟩, mem_univ _⟩)
  · intro x
    have hc : ContDiffOn ℝ ∞
        (fun r => normalParametrix g d.coefficients d.domain d.radius N s (r, y, x))
        (J ∩ Ioi s) :=
      (h.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun _ hr => ⟨hr, mem_univ _⟩)).contDiffOn
    have hd := (hc.contDiffAt ((hJ.inter isOpen_Ioi).mem_nhds ⟨ht, hst⟩)).differentiableAt
      (by norm_num)
    apply hd.hasDerivAt.congr_deriv
    simp only [normalResidualKernel, normalCausalResidual, ite_eq_left hst,
      coefficientHeatOperator, laplacianSubPotential]
    ring

end HeatParametrix
