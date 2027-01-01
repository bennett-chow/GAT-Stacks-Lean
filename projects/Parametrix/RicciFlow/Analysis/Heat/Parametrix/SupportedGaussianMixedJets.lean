/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianTwoTermMixedJets
import Mathlib.Topology.Algebra.Support

/-! # Sharp residual jets on compact cores crossing the normal-domain boundary -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exterior zero germs and the actual two-term formula suffice for sharp
mixed residual bounds on arbitrary compact cores. Smoothness of the phase is
needed only in the open normal domain, including its equal-time points. -/
theorem exists_supported_gaussian_mixed_jet_bound {U V K : Set ((E × ℝ) × ℝ)}
    (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    {R S A B : ((E × ℝ) × ℝ) → ℝ} (hS : ContDiffOn ℝ ∞ S V)
    (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B V)
    (hS0 : ∀ z ∈ V, 0 ≤ S z) {c : ℝ} (hc : 0 < c)
    (hzero : ∀ z ∈ V, S z < c → B z = 0) (d H : ℝ) (N k l : ℕ)
    (hformula : ∀ z ∈ V, 0 < z.2 →
      R z = gaussianPhase d z.2 (S z) * (z.2 ^ N * A z + z.2⁻¹ * B z))
    (hexterior : ∀ z ∈ U, z ∉ V → R =ᶠ[𝓝 z] 0) :
    ∃ C > 0, ∀ x ∈ K, 0 < x.2 → x.2 ≤ H →
      ∀ (v : Fin k → E) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l) R x)
        ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)‖ ≤
        C * x.2 ^ ((N : ℝ) - d / 2 - (k : ℝ) / 2 - l) *
          Real.exp (-S x / (16 * x.2)) * (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  let K' := K ∩ tsupport R
  have hK' : IsCompact K' := hK.inter_right (isClosed_tsupport R)
  have hKV : K' ⊆ V := by
    intro z hz
    by_contra hv
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hexterior z (hKU hz.1) hv)) hz.2
  obtain ⟨C, hC, hb⟩ := exists_gaussian_two_term_mixed_jet_bound
    hV hK' hKV hS hA hB hS0 hc hzero d H N k l
  refine ⟨C, hC, ?_⟩
  intro x hx ht hH v w σ
  by_cases hs : x ∈ tsupport R
  · have hv := hKV ⟨hx, hs⟩
    have heq : R =ᶠ[𝓝 x] (fun z => gaussianPhase d z.2 (S z) *
        (z.2 ^ N * A z + z.2⁻¹ * B z)) := by
      filter_upwards [hV.mem_nhds hv,
        (isOpen_lt continuous_const continuous_snd).mem_nhds ht] with z hz hz0
      exact hformula z hz hz0
    rw [(heq.iteratedFDeriv ℝ (k + l)).eq_of_nhds]
    exact hb x ⟨hx, hs⟩ ht hH v w σ
  · have heq := notMem_tsupport_iff_eventuallyEq.mp hs
    rw [(heq.iteratedFDeriv ℝ (k + l)).eq_of_nhds]
    rw [iteratedFDeriv_zero]
    change ‖(0 : ℝ)‖ ≤ _
    rw [norm_zero]
    positivity

end HeatParametrix
