/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.CompactGaussianMixedJets
import RicciFlow.Analysis.Heat.Parametrix.GaussianDecay

/-! # Sharp mixed jets of signed annular Gaussian terms -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed positive phase absorbs an arbitrary loss in the time power while
retaining a Gaussian factor. -/
theorem exists_gaussian_power_absorption {c : ℝ} (hc : 0 < c) (a b H : ℝ) :
    ∃ D > 0, ∀ h S : ℝ, 0 < h → h ≤ H → c ≤ S →
      h ^ a * Real.exp (-S / (2 * h)) ≤ D * h ^ b * Real.exp (-S / (4 * h)) := by
  obtain ⟨D, hD, hb⟩ := exists_rpow_mul_exp_neg_div_le
    (show 0 < c / 4 by positivity) a b H
  refine ⟨D + 1, by positivity, ?_⟩
  intro h S hh hH hS
  have he : Real.exp (-S / (4 * h)) ≤ Real.exp (-(c / 4) / h) := by
    apply Real.exp_le_exp.mpr
    calc
      -S / (4 * h) ≤ -c / (4 * h) := by gcongr
      _ = _ := by ring
  calc
    _ = (h ^ a * Real.exp (-S / (4 * h))) * Real.exp (-S / (4 * h)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (h ^ a * Real.exp (-(c / 4) / h)) * Real.exp (-S / (4 * h)) := by gcongr
    _ ≤ (D * h ^ b) * Real.exp (-S / (4 * h)) :=
      mul_le_mul_of_nonneg_right (hb h hh hH) (Real.exp_pos _).le
    _ ≤ _ := by gcongr; linarith

/-- A signed amplitude vanishing on a fixed low-phase neighborhood has every
mixed Gaussian derivative at any prescribed principal time order. -/
theorem exists_annular_gaussian_mixed_jet_bound {U K : Set ((E × ℝ) × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {S B : ((E × ℝ) × ℝ) → ℝ} (hS : ContDiffOn ℝ ∞ S U) (hB : ContDiffOn ℝ ∞ B U)
    (hS0 : ∀ z ∈ U, 0 ≤ S z) {c : ℝ} (hc : 0 < c)
    (hzero : ∀ z ∈ U, S z < c → B z = 0) (a b H : ℝ) (k l : ℕ) :
    ∃ C > 0, ∀ x ∈ K, 0 < x.2 → x.2 ≤ H →
      ∀ (v : Fin k → E) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l)
        (fun z => z.2 ^ a * Real.exp (-S z / z.2) * B z) x)
        ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)‖ ≤
        C * x.2 ^ (b - (k : ℝ) / 2 - l) * Real.exp (-S x / (4 * x.2)) *
          (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  obtain ⟨C, hC, hb⟩ := exists_compact_gaussian_mixed_jet_bound_all_gaps
    hU hK hKU hS hB hS0 a k l
  obtain ⟨D, hD, hd⟩ := exists_gaussian_power_absorption hc
    (a - (k : ℝ) / 2 - l) (b - (k : ℝ) / 2 - l) H
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro x hx ht hH v w σ
  by_cases hSc : S x < c
  · have hnear : ∀ᶠ z in 𝓝 x, z ∈ U ∧ S z < c :=
      Filter.Eventually.and (hU.mem_nhds (hKU hx))
        (((hS.continuousOn x (hKU hx)).continuousAt (hU.mem_nhds (hKU hx))).eventually
          (gt_mem_nhds hSc))
    have heq : (fun z => z.2 ^ a * Real.exp (-S z / z.2) * B z) =ᶠ[𝓝 x]
        (fun _ => (0 : ℝ)) := hnear.mono (fun z hz => by simp [hzero z hz.1 hz.2])
    rw [(heq.iteratedFDeriv ℝ (k + l)).eq_of_nhds, iteratedFDeriv_fun_zero]
    change ‖(0 : ℝ)‖ ≤ _
    rw [norm_zero]
    positivity
  · have hb' := hb x hx ht v w σ
    have hd' := hd x.2 (S x) ht hH (le_of_not_gt hSc)
    calc
      _ ≤ C * x.2 ^ (a - (k : ℝ) / 2 - l) * Real.exp (-S x / (2 * x.2)) *
          (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := hb'
      _ = C * (x.2 ^ (a - (k : ℝ) / 2 - l) * Real.exp (-S x / (2 * x.2))) *
          (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by ring
      _ ≤ C * (D * x.2 ^ (b - (k : ℝ) / 2 - l) * Real.exp (-S x / (4 * x.2))) *
          (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by gcongr
      _ = _ := by ring

end HeatParametrix
