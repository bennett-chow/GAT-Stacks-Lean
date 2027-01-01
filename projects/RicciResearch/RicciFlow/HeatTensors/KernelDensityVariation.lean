/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelContinuity
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

/-! # The smooth source variation of the heat density -/

noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)

/-- The unnormalized source derivative of the density, bundled as a smooth
function of the earlier target. -/
def kernelDensityVariation (x : M) (v : TangentSpace I x) : C^∞⟮I, M; ℝ⟯ :=
  kernelDensity hK has hst htb x *
    ⟨kernelScore K t s x v, kernelScore_contMDiff hK has hst htb x v⟩

omit [I.Boundaryless] in
/-- This is the actual source derivative of the original heat kernel. -/
theorem kernelDensityVariation_apply (x : M) (v : TangentSpace I x) (y : M) :
    kernelDensityVariation hK has hst htb x v y =
      mfderiv I 𝓘(ℝ, ℝ) (fun z => K z t y s) x v := by
  change K x t y s * kernelScore K t s x v y = _
  rw [kernelScore_eq_derivative_div_density hK has hst htb]
  exact mul_div_cancel₀ _ (hK.positive s t has hst htb x y).ne'

/-- The density variation in a fixed source coordinate direction is jointly
smooth in source coordinates and the earlier target. -/
theorem contMDiffOn_kernelDensityVariation_chart (p : M) (v : E) :
    ContMDiffOn (𝓘(ℝ, E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : E × M => kernelDensityVariation hK has hst htb ((extChartAt I p).symm z.1)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z.1)) z.2)
      ((extChartAt I p).target ×ˢ univ) := by
  let k : E × M → ℝ := fun z => K ((extChartAt I p).symm z.1) t z.2 s
  have hk : ContMDiffOn (𝓘(ℝ, E).prod I) 𝓘(ℝ, ℝ) ∞ k
      ((extChartAt I p).target ×ˢ univ) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp_contMDiffOn
      (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
        (fun _ hz => hz.1)).prodMk contMDiffOn_snd)
  have hd : ContMDiffOn (𝓘(ℝ, E).prod I) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun z : E × M => fderiv ℝ (fun q => k (q, z.2)) z.1)
      ((extChartAt I p).target ×ˢ univ) := by
    intro z hz
    exact ((hk.contMDiffAt (((isOpen_extChartAt_target p).prod isOpen_univ).mem_nhds hz)).fderiv_fst
      (m := ∞) (by simp)).contMDiffWithinAt
  have hdv : ContMDiffOn (𝓘(ℝ, E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : E × M => fderiv ℝ (fun q => k (q, z.2)) z.1 v)
      ((extChartAt I p).target ×ˢ univ) := hd.clm_apply contMDiffOn_const
  apply hdv.congr
  intro z hz
  rw [kernelDensityVariation_apply]
  have hsource : (extChartAt I p).symm z.1 ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using (extChartAt I p).map_target hz.1
  have hkd : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => K x t z.2 s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk contMDiff_const (I := I))
  have he := mvfderiv_tangentConstInChart_eq_fderiv hsource
    (hkd.mdifferentiableAt (by simp)) v
  rw [(extChartAt I p).right_inv hz.1] at he
  have hrep : writtenInExtChartAt I 𝓘(ℝ, ℝ) p (fun x => K x t z.2 s) =
      (fun q => k (q, z.2)) := by
    funext q
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
    rfl
  rw [hrep] at he
  exact he

end RicciFlow.HeatTensors
