/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianSupportedCausal
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Causal Gaussian regularity on an actual manifold product

Preferred product charts preserve the final real gap coordinate. Thus the
actual scalar causal Gaussian estimates apply to actual finite-smooth phase
and amplitude functions on a boundaryless manifold times the gap line.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
namespace HeatParametrix
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem contMDiffOn_causal_of_chart_rule
    {U : Set (M × ℝ)} (hU : IsOpen U) {q : ℕ} {S A : M × ℝ → ℝ}
    (a : ℝ)
    (hrule : ∀ x : M × ℝ, let κ := extChartAt (I.prod 𝓘(ℝ, ℝ)) x
      let V := κ.target ∩ κ.symm ⁻¹' U
      ContDiffOn ℝ q ({z : E × ℝ | 0 < z.2}.indicator
        (fun z => z.2 ^ a * Real.exp (-S (κ.symm z) / z.2) * A (κ.symm z))) V) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q
      ({z : M × ℝ | 0 < z.2}.indicator
        (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) U := by
  intro x hx
  let κ := extChartAt (I.prod 𝓘(ℝ, ℝ)) x
  let V := κ.target ∩ κ.symm ⁻¹' U
  have hV : IsOpen V := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hxV : κ x ∈ V := ⟨mem_extChartAt_target x, by
    simpa only [mem_preimage, κ, extChartAt_to_inv] using hx⟩
  have hsnd (z : E × ℝ) : (κ.symm z).2 = z.2 := by
    dsimp only [κ]
    rw [extChartAt_prod]
    rfl
  have heq : ({z : M × ℝ | 0 < z.2}.indicator
      (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) ∘ κ.symm =
      ({z : E × ℝ | 0 < z.2}.indicator
        (fun z => z.2 ^ a * Real.exp (-S (κ.symm z) / z.2) * A (κ.symm z))) := by
    funext z
    simp only [Function.comp_apply, indicator_apply, mem_ofPred_eq, hsnd]
  have hreg := (hrule x).contDiffAt (hV.mem_nhds hxV)
  have hm : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q
      ({z : M × ℝ | 0 < z.2}.indicator
        (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) x := by
    apply (contMDiffAt_iff_source_of_mem_source (I := I.prod 𝓘(ℝ, ℝ))
      (I' := 𝓘(ℝ, ℝ)) (mem_chart_source (ModelProd H ℝ) x)).mpr
    change ContMDiffWithinAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) q _ _ (κ x)
    rw [heq]
    exact hreg.contMDiffAt.contMDiffWithinAt
  exact hm.contMDiffWithinAt

/-- Actual manifold phase and amplitude give causal Cq regularity when the
principal gap exponent exceeds q. Phase nonnegativity is only needed for h>0. -/
theorem contMDiffOn_causal_gaussian
    {U : Set (M × ℝ)} (hU : IsOpen U) {q : ℕ} {S A : M × ℝ → ℝ}
    (hS : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q S U)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q A U)
    (hS0 : ∀ z ∈ U, 0 < z.2 → 0 ≤ S z) {a : ℝ} (ha : (q : ℝ) < a) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q
      ({z : M × ℝ | 0 < z.2}.indicator
        (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) U := by
  apply contMDiffOn_causal_of_chart_rule hU a
  intro x
  let κ := extChartAt (I.prod 𝓘(ℝ, ℝ)) x
  let V := κ.target ∩ κ.symm ⁻¹' U
  have hV : IsOpen V := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hc := (contMDiffOn_extChartAt_symm (I := I.prod 𝓘(ℝ, ℝ)) (n := q) x).mono
    (show V ⊆ κ.target from inter_subset_left)
  have hSV : ContDiffOn ℝ q (S ∘ κ.symm) V :=
    (hS.comp hc (fun z hz => hz.2)).contDiffOn
  have hAV : ContDiffOn ℝ q (A ∘ κ.symm) V :=
    (hA.comp hc (fun z hz => hz.2)).contDiffOn
  apply contDiffOn_causal_gaussian hV hSV hAV _ ha
  intro z hz ht
  apply hS0 _ hz.2
  have heq : (κ.symm z).2 = z.2 := by
    dsimp only [κ]
    rw [extChartAt_prod]
    rfl
  rwa [heq]

/-- Actual inner phase vanishing of the manifold amplitude permits arbitrary
real gap exponents, including the inverse powers in the annular residual. -/
theorem contMDiffOn_causal_gaussian_of_amplitude_zero
    {U : Set (M × ℝ)} (hU : IsOpen U) {q : ℕ} {S A : M × ℝ → ℝ}
    (hS : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q S U)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q A U)
    {c : ℝ} (hc : 0 < c) (hz : ∀ z ∈ U, S z < c → A z = 0) (a : ℝ) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q
      ({z : M × ℝ | 0 < z.2}.indicator
        (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) U := by
  apply contMDiffOn_causal_of_chart_rule hU a
  intro x
  let κ := extChartAt (I.prod 𝓘(ℝ, ℝ)) x
  let V := κ.target ∩ κ.symm ⁻¹' U
  have hV : IsOpen V := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hd := (contMDiffOn_extChartAt_symm (I := I.prod 𝓘(ℝ, ℝ)) (n := q) x).mono
    (show V ⊆ κ.target from inter_subset_left)
  exact contDiffOn_causal_gaussian_of_amplitude_zero hV
    (hS.comp hd (fun z h => h.2)).contDiffOn (hA.comp hd (fun z h => h.2)).contDiffOn hc
    (fun z h hs => hz _ h.2 hs) a

end HeatParametrix
