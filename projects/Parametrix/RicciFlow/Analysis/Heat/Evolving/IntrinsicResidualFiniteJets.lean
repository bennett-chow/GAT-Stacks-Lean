/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicResidualMixedJets
import RicciFlow.Analysis.Heat.Evolving.IntrinsicResidualFlatJets

/-! # One sharp residual constant for every chart in a finite family -/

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

/-- One positive constant controls every original chart in the selected finite family,
including an empty family and cores crossing the time diagonal. -/
theorem intrinsicNormalResidual_finite_chart_mixed_jet_bound {ι : Type*} [Finite ι]
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    (N k l : ℕ) (x₀ y₀ : ι → M) (K : ι → Set ((ℝ × E) × (ℝ × E)))
    (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, ∀ z ∈ K i, z.1.1 ∈ J ∧ z.1.2 ∈ (extChartAt I (x₀ i)).target ∧
      z.2.2 ∈ (extChartAt I (y₀ i)).target) (Horizon : ℝ) :
    ∃ C > 0, ∀ i, ∀ x ∈ K i, x.2.1 < x.1.1 → x.1.1 - x.2.1 ≤ Horizon →
      ∀ (v : Fin k → E × E) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l)
        (fun z => intrinsicNormalResidual g Q d.coefficients d.domain d.radius N
          (z.1.1, (extChartAt I (x₀ i)).symm z.1.2) (z.2.1, (extChartAt I (y₀ i)).symm z.2.2)) x)
        ((Fin.append (fun j => ((0, (v j).1), (0, (v j).2)))
          (fun j => (((w j).1, (0 : E)), ((w j).2, 0)))) ∘ σ)‖ ≤
        C * (x.1.1 - x.2.1) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 - (k : ℝ) / 2 - l) *
          Real.exp (-(riemannianEDistOf (g x.1.1) ((extChartAt I (y₀ i)).symm x.2.2)
            ((extChartAt I (x₀ i)).symm x.1.2)).toReal ^ 2 / (16 * (x.1.1 - x.2.1))) *
              (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  classical
  let := Fintype.ofFinite ι
  have hex (i : ι) := intrinsicNormalResidual_mixed_jet_bound e b g hJ₀ hJ hg Q hQ d
    N k l (x₀ i) (y₀ i) (hK i) (hKU i) Horizon
  choose C hC hb using hex
  let D := 1 + ∑ i, C i
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  have hD : 0 < D := by dsimp [D]; linarith
  have hi (i : ι) : C i ≤ D := by
    have hh : C i ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
    exact hh.trans (by dsimp [D]; linarith)
  refine ⟨D, hD, ?_⟩
  intro i x hx ht hH v w σ
  exact (hb i x hx ht hH v w σ).trans (by gcongr; exact hi i)

end HeatParametrix
