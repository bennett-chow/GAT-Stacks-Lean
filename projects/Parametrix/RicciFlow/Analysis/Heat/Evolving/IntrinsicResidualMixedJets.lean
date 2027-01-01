/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualMixedJets
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixResidual

/-! # Sharp residual jets in the original arbitrary normed model and its charts -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- In every original preferred product chart and arbitrary compact coordinate
core, the actual differential residual has the sharp mixed Gaussian estimate.
Neither the original norm nor its chart derivatives are replaced by Euclidean ones. -/
theorem intrinsicNormalResidual_mixed_jet_bound
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    (N k l : ℕ) (x₀ y₀ : M) {K : Set ((ℝ × E) × (ℝ × E))} (hK : IsCompact K)
    (hKU : ∀ z ∈ K, z.1.1 ∈ J ∧ z.1.2 ∈ (extChartAt I x₀).target ∧
      z.2.2 ∈ (extChartAt I y₀).target) (Horizon : ℝ) :
    ∃ C > 0, ∀ x ∈ K, x.2.1 < x.1.1 → x.1.1 - x.2.1 ≤ Horizon →
      ∀ (v : Fin k → E × E) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l)
        (fun z => intrinsicNormalResidual g Q d.coefficients d.domain d.radius N
          (z.1.1, (extChartAt I x₀).symm z.1.2) (z.2.1, (extChartAt I y₀).symm z.2.2)) x)
        ((Fin.append (fun j => ((0, (v j).1), (0, (v j).2)))
          (fun j => (((w j).1, (0 : E)), ((w j).2, 0)))) ∘ σ)‖ ≤
        C * (x.1.1 - x.2.1) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 - (k : ℝ) / 2 - l) *
          Real.exp (-(riemannianEDistOf (g x.1.1) ((extChartAt I y₀).symm x.2.2)
            ((extChartAt I x₀).symm x.1.2)).toReal ^ 2 / (16 * (x.1.1 - x.2.1))) *
              (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (p : M) : Φ p = p := rfl
  have hQG : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (J₀ ×ˢ univ) :=
    (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
      (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  have hxchart : ContMDiffOn 𝓘(ℝ, E) (I.transContinuousLinearEquiv e) ∞
      (extChartAt I x₀).symm (extChartAt I x₀).target :=
    Φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) x₀)
  have hychart : ContMDiffOn 𝓘(ℝ, E) (I.transContinuousLinearEquiv e) ∞
      (extChartAt I y₀).symm (extChartAt I y₀).target :=
    Φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) y₀)
  obtain ⟨C, hC, hb⟩ := d.residual_mixed_jet_bound_in_coordinates b G hJ₀ hJ
    (modelChangeMetric_contMDiffOn e g J₀ hg) Q hQG N k l
    (isOpen_extChartAt_target x₀) (isOpen_extChartAt_target y₀)
    (extChartAt I x₀).symm (extChartAt I y₀).symm hxchart hychart hK hKU Horizon
  refine ⟨C, hC, ?_⟩
  intro x hx ht hH v w σ
  have heq : (fun z : (ℝ × E) × (ℝ × E) =>
      normalResidualKernel G Q d.coefficients d.domain d.radius N
        (z.1.1, (extChartAt I x₀).symm z.1.2) (z.2.1, (extChartAt I y₀).symm z.2.2))
      =ᶠ[𝓝 x] (fun z => intrinsicNormalResidual g Q d.coefficients d.domain d.radius N
        (z.1.1, (extChartAt I x₀).symm z.1.2) (z.2.1, (extChartAt I y₀).symm z.2.2)) := by
    filter_upwards [(hJ.preimage continuous_fst.fst).mem_nhds (hKU x hx).1] with z hz
    dsimp only [normalResidualKernel, normalCausalResidual, intrinsicNormalResidual]
    split_ifs with hzt
    · exact normalParametrix_heatOperator_modelChange e b g Q hJ d N hz hzt _ _
    · rfl
  have hj := (heq.iteratedFDeriv ℝ (k + l)).eq_of_nhds
  have hh := hb x hx ht hH v w σ
  rw [hj] at hh
  simpa only [G, modelChangeMetric_edist, ← e.toLinearEquiv.finrank_eq] using hh

end HeatParametrix
