/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualKernel
import RicciFlow.Analysis.Heat.Parametrix.EndpointGaussianMixedJets

/-! # Sharp mixed Gaussian jets of the actual finite normal residual -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E X H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Every mixed derivative of the actual finite residual has the sharp
Gaussian bound in any smooth spatial coordinate parametrizations. The compact
core can cross equal times and the boundary of the normal domain. -/
theorem NormalParametrixAtlas.residual_mixed_jet_bound_in_coordinates
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) (N k l : ℕ)
    {V₁ V₂ : Set X} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (φ ψ : X → M) (hφ : ContMDiffOn 𝓘(ℝ, X) I ∞ φ V₁)
    (hψ : ContMDiffOn 𝓘(ℝ, X) I ∞ ψ V₂)
    {K : Set ((ℝ × X) × (ℝ × X))} (hK : IsCompact K)
    (hKU : ∀ z ∈ K, z.1.1 ∈ J ∧ z.1.2 ∈ V₁ ∧ z.2.2 ∈ V₂) (Horizon : ℝ) :
    ∃ C > 0, ∀ x ∈ K, x.2.1 < x.1.1 → x.1.1 - x.2.1 ≤ Horizon →
      ∀ (v : Fin k → X × X) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l)
        (fun z => normalResidualKernel g Q d.coefficients d.domain d.radius N
          (z.1.1, φ z.1.2) (z.2.1, ψ z.2.2)) x)
        ((Fin.append (fun j => ((0, (v j).1), (0, (v j).2)))
          (fun j => (((w j).1, (0 : X)), ((w j).2, 0)))) ∘ σ)‖ ≤
        C * (x.1.1 - x.2.1) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 - (k : ℝ) / 2 - l) *
          Real.exp (-(riemannianEDistOf (g x.1.1) (ψ x.2.2) (φ x.1.2)).toReal ^ 2 /
            (16 * (x.1.1 - x.2.1))) * (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  let U := {z : (ℝ × X) × (ℝ × X) | z.1.1 ∈ J ∧ z.1.2 ∈ V₁ ∧ z.2.2 ∈ V₂}
  have hU : IsOpen U := (hJ.preimage continuous_fst.fst).inter
    ((hV₁.preimage continuous_fst.snd).inter (hV₂.preimage continuous_snd.snd))
  let F (z : (ℝ × X) × (ℝ × X)) : ℝ × (M × M) := (z.1.1, ψ z.2.2, φ z.1.2)
  let G (z : (ℝ × X) × (ℝ × X)) : ℝ × (ℝ × (M × M)) := (z.2.1, F z)
  have hφ' : ContMDiffOn 𝓘(ℝ, (ℝ × X) × (ℝ × X)) I ∞ (fun z => φ z.1.2) U :=
    hφ.comp contDiff_fst.snd.contMDiff.contMDiffOn (fun _ hz => hz.2.1)
  have hψ' : ContMDiffOn 𝓘(ℝ, (ℝ × X) × (ℝ × X)) I ∞ (fun z => ψ z.2.2) U :=
    hψ.comp contDiff_snd.snd.contMDiff.contMDiffOn (fun _ hz => hz.2.2)
  have hF : ContMDiffOn 𝓘(ℝ, (ℝ × X) × (ℝ × X))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ F U :=
    contDiff_fst.fst.contMDiff.contMDiffOn.prodMk (hψ'.prodMk hφ')
  have hG : ContMDiffOn 𝓘(ℝ, (ℝ × X) × (ℝ × X))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) ∞ G U :=
    contDiff_snd.fst.contMDiff.contMDiffOn.prodMk hF
  let V := U ∩ F ⁻¹' d.domain
  have hV : IsOpen V := hF.continuousOn.isOpen_inter_preimage hU d.isOpen_domain
  let S (z : (ℝ × X) × (ℝ × X)) :=
    (riemannianEDistOf (g (F z).1) (F z).2.1 (F z).2.2).toReal ^ 2
  let A (z : (ℝ × X) × (ℝ × X)) := normalCutoff g d.domain d.radius (F z) *
    coefficientHeatOperator g Q (d.coefficients N) (F z)
  let B (z : (ℝ × X) × (ℝ × X)) :=
    normalAnnularAmplitude g d.coefficients d.domain d.radius N (G z).1 (G z).2
  have hS : ContDiffOn ℝ ∞ S V :=
    (d.smooth_phase.comp (hF.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hAi := (contMDiffOn_normalCutoff_interior g d.isOpen_domain d.radius d.smooth_phase).mul
    (contMDiffOn_coefficientHeatOperator g hJ₀ hg Q hQ d.isOpen_domain d.domain_time
      (d.smooth_coefficients N))
  have hA : ContDiffOn ℝ ∞ A V :=
    (hAi.comp (hF.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hBi := contMDiffOn_normalAnnularAmplitude g hJ₀ hg d.coefficients d.isOpen_domain
    d.domain_time d.base d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j)
    d.cutoff_zero
  have hB : ContDiffOn ℝ ∞ B V := (hBi.comp (hG.mono inter_subset_left)
    (fun z hz => d.full_base z.1.1 hz.1.1 (ψ z.2.2))).contDiffOn
  apply exists_endpoint_gaussian_mixed_jet_bound hV hK hKU hS hA hB
    (fun _ _ => sq_nonneg _) (sq_pos_of_pos d.radius_pos) ?_
    (Module.finrank ℝ E) Horizon N k l ?_ ?_
  · intro z hz hs
    have hd : (riemannianEDistOf (g (F z).1) (F z).2.1 (F z).2.2).toReal < d.radius := by
      dsimp only [S] at hs
      nlinarith [d.radius_pos]
    exact (normalAnnularAmplitude_eventually_zero g d.coefficients d.isOpen_domain d.base
      d.radius_pos d.smooth_phase.continuousOn d.cutoff_zero N z.2.1
      (d.full_base _ hz.1.1 _) (fun h => (not_le_of_gt hd) h.2.1)).eq_of_nhds
  · intro z hz ht
    simp only [normalResidualKernel, normalCausalResidual, ht, ite_true]
    exact normalParametrix_residual_two_terms g Q d.coefficients d.isOpen_domain d.base
      d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.eikonal
      d.transport_zero (fun j _ => d.transport_succ j) d.cutoff_zero ht
      (d.full_base _ hz.1.1 _)
  · intro z hz hv
    have hzD : F z ∉ d.domain := fun hd => hv ⟨hz, hd⟩
    have hzero := normalResidual_joint_eventually_zero_of_cutoff_zero g Q d.coefficients
      d.domain d.radius N z.2.1 (d.cutoff_zero (F z) (d.full_base _ hz.1 _) hzD)
    have hn := hzero.comp_tendsto ((hG.continuousOn z hz).continuousAt (hU.mem_nhds hz))
    filter_upwards [hn] with p hp
    dsimp only [normalResidualKernel, normalCausalResidual]
    split_ifs
    · exact hp
    · rfl

end HeatParametrix
