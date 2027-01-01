/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MapConvergence.EventualComposition
import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit

/-! # Smooth local inverse branches of maps converging to the identity -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a compact parameter set, the inverses of smoothly convergent
perturbations of the identity exist and converge smoothly. The quantitative
uniqueness on a fixed tube identifies the branches with prescribed lifts. -/
theorem MapCInfConvergenceOnCompacts.exists_inverse_branch
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : ℕ → E → E} (hc : MapCInfConvergenceOnCompacts U f id)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U) :
    ∃ (V : Set E) (δ : ℝ) (b : ℕ → E → E), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ 0 < δ ∧
      MapCInfConvergenceOnCompacts V b id ∧ (∀ n, ContDiffOn ℝ ∞ (b n) V) ∧
      ∀ᶠ n in atTop, MapsTo (b n) V U ∧ (∀ x ∈ V, f n (b n x) = x) ∧
        ∀ x ∈ V, ∀ y, dist y x < δ → (f n y = x ↔ y = b n x) := by
  let D := U ×ˢ U
  let F (n : ℕ) (z : E × E) := f n z.2 - z.1
  let L (z : E × E) := z.2 - z.1
  have hD : IsOpen D := hU.prod hU
  have hpre := hc.precomp_fixed_eventually (U := D) hD hU contDiffOn_id hf
    (a := Prod.snd) contDiffOn_snd (fun _ hx => hx.2)
  have hF : MapCInfConvergenceOnCompacts D F L := by
    intro T hT hTD p ε hε
    obtain ⟨N, hN⟩ := hpre T hT hTD p ε hε
    refine ⟨N, fun n hn k hk z hz => ?_⟩
    have he : (fun z => F n z - L z) = fun z : E × E => f n z.2 - z.2 :=
      funext fun z => by dsimp [F, L]; abel
    simpa only [mapDerivNorm, he, Function.comp_apply, id_eq] using! hN n hn k hk z hz
  have hFc : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (F n) D :=
    hf.mono fun n hn => (hn.comp contDiffOn_snd (fun _ hz => hz.2)).sub contDiffOn_fst
  obtain ⟨T⟩ := exists_compactRootTube (D := D) (W₀ := U) (FInf := L) (PhiInf := id)
    hD hU hK hKU (contDiff_snd.sub contDiff_fst).contDiffOn contDiffOn_id
    (fun _ hx => ⟨hx, hx⟩) (fun x _ => sub_self x) (fun p _ => by
      rw [partialFDeriv₂_eq (differentiableAt_snd.sub differentiableAt_fst)
        ((hasFDerivAt_id p).sub_const p)]
      exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩)
  obtain ⟨N, b, hb, hbc, hr, hu⟩ := T.exists_cInf_tail hFc hF
  refine ⟨T.parameterDomain, T.rho, b, T.isOpen_parameterDomain, T.K_subset_parameterDomain,
    subset_closure.trans T.closure_parameterDomain_subset, T.rho_pos, hb, hbc, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨fun x hx => (T.tube_subset x (subset_closure hx) ?_).2,
    fun x hx => sub_eq_zero.mp (hr n hn x (subset_closure hx)).2.1, ?_⟩
  · exact ((hr n hn x (subset_closure hx)).1.trans (by linarith [T.rho_pos])).le
  · intro x hx y hy
    simpa only [F, sub_eq_zero] using hu n hn x (subset_closure hx) y hy

end DifferentialGeometry.CheegerGromovCompactness
