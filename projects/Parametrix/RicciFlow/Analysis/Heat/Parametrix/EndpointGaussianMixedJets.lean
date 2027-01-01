/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.SupportedGaussianMixedJets
import RicciFlow.Analysis.Calculus.EndpointGapCoordinates

/-! # Sharp Gaussian jets in the original two endpoint time coordinates -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
open RicciFlow.Analysis.Calculus
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The two-term Gaussian estimate in the actual endpoint coordinates. Spatial
directions can mix either point, and temporal directions can mix either time.
All constants precede the points and directions. -/
theorem exists_endpoint_gaussian_mixed_jet_bound {U V K : Set ((ℝ × E) × (ℝ × E))}
    (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    {R S A B : ((ℝ × E) × (ℝ × E)) → ℝ} (hS : ContDiffOn ℝ ∞ S V)
    (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B V)
    (hS0 : ∀ z ∈ V, 0 ≤ S z) {c : ℝ} (hc : 0 < c)
    (hzero : ∀ z ∈ V, S z < c → B z = 0) (d H : ℝ) (N k l : ℕ)
    (hformula : ∀ z ∈ V, z.2.1 < z.1.1 →
      R z = gaussianPhase d (z.1.1 - z.2.1) (S z) *
        ((z.1.1 - z.2.1) ^ N * A z + (z.1.1 - z.2.1)⁻¹ * B z))
    (hexterior : ∀ z ∈ U, z ∉ V → R =ᶠ[𝓝 z] 0) :
    ∃ C > 0, ∀ x ∈ K, x.2.1 < x.1.1 → x.1.1 - x.2.1 ≤ H →
      ∀ (v : Fin k → E × E) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l) R x)
        ((Fin.append (fun j => ((0, (v j).1), (0, (v j).2)))
          (fun j => (((w j).1, (0 : E)), ((w j).2, 0)))) ∘ σ)‖ ≤
        C * (x.1.1 - x.2.1) ^ ((N : ℝ) - d / 2 - (k : ℝ) / 2 - l) *
          Real.exp (-S x / (16 * (x.1.1 - x.2.1))) * (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  let T := endpointGapEquiv (E := E)
  let V' := T.symm ⁻¹' V
  let K' := T '' K
  have hV' : IsOpen V' := hV.preimage T.symm.continuous
  have hK' : IsCompact K' := hK.image T.continuous
  have hKU' : K' ⊆ T.symm ⁻¹' U := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hKU hx
  have hS' := hS.comp T.symm.contDiff.contDiffOn (fun _ hz => hz)
  have hA' := hA.comp T.symm.contDiff.contDiffOn (fun _ hz => hz)
  have hB' := hB.comp T.symm.contDiff.contDiffOn (fun _ hz => hz)
  obtain ⟨C, hC, hb⟩ := exists_supported_gaussian_mixed_jet_bound
    hV' hK' hKU' hS' hA' hB' (fun z hz => hS0 (T.symm z) hz) hc
    (fun z hz ht => hzero (T.symm z) hz ht) d H N k l
    (R := R ∘ T.symm) (fun z hz ht => by
      have hh := hformula (T.symm z) hz (by change z.1.2 < z.1.2 + z.2; linarith)
      have hgap : (T.symm z).1.1 - (T.symm z).2.1 = z.2 := by
        change (z.1.2 + z.2) - z.1.2 = z.2
        ring
      simpa only [hgap, Function.comp_apply] using hh)
    (fun z hz hv => (hexterior (T.symm z) hz hv).comp_tendsto T.symm.continuousAt)
  refine ⟨C * 2 ^ l, by positivity, ?_⟩
  intro x hx ht hH v w σ
  have heq : R = (R ∘ T.symm) ∘ T := by ext z; simp
  have hj := iteratedFDeriv_comp_equiv T (R ∘ T.symm) x (k + l)
  rw [← heq] at hj
  rw [hj, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hslots : (fun i => T (((Fin.append (fun j => ((0, (v j).1), (0, (v j).2)))
      (fun j => (((w j).1, (0 : E)), ((w j).2, 0)))) ∘ σ) i)) =
      (Fin.append (fun j => ((v j, 0), 0))
        (fun j => ((0, (w j).2), (w j).1 - (w j).2))) ∘ σ := by
    funext i
    change T (Fin.append _ _ (σ i)) = Fin.append _ _ (σ i)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) (σ i)
    · simp only [Fin.append_left, T, endpointGapEquiv_spatial]
    · simp only [Fin.append_right, T, endpointGapEquiv_temporal]
  simp only [ContinuousLinearEquiv.coe_coe]
  rw [hslots]
  have hh := hb (T x) ⟨x, hx, rfl⟩ (sub_pos.mpr ht) hH v
    (fun j => ((w j).2, (w j).1 - (w j).2)) σ
  have hcancel : (S ∘ T.symm) (T x) = S x := congrArg S (T.symm_apply_apply x)
  rw [hcancel] at hh
  calc
    _ ≤ C * (x.1.1 - x.2.1) ^ ((N : ℝ) - d / 2 - (k : ℝ) / 2 - l) *
        Real.exp (-S x / (16 * (x.1.1 - x.2.1))) * (∏ i, ‖v i‖) *
          (∏ i, ‖((w i).2, (w i).1 - (w i).2)‖) := hh
    _ ≤ C * (x.1.1 - x.2.1) ^ ((N : ℝ) - d / 2 - (k : ℝ) / 2 - l) *
        Real.exp (-S x / (16 * (x.1.1 - x.2.1))) * (∏ i, ‖v i‖) *
          (2 ^ l * ∏ i, ‖w i‖) := by
      apply mul_le_mul_of_nonneg_left (prod_norm_endpoint_gap_time_le w)
      positivity
    _ = _ := by ring

end HeatParametrix
