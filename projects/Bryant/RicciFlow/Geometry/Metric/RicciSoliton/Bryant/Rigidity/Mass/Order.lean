/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.JetBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Flux

/-! # Decay order and zero ADM mass from rapid Cartesian decay -/
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
namespace BryantBlueprint

theorem inner_coordinateAxis (i j : Fin 4) :
    inner ℝ (coordinateAxis i) (coordinateAxis j) = if i = j then 1 else 0 := by
  change inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1) = _
  by_cases h : i = j <;> simp [EuclideanSpace.inner_single_left, h]

/-- A uniform exterior bound for every component and any specified inverse power. -/
theorem component_bound_of_rapid {G : Fin 4 → Fin 4 → Euc 4 → ℝ}
    (h : ∀ i j, RapidJetDecay (fun y => G i j y - if i = j then 1 else 0)) (k N : ℕ) :
    ∃ S : ℝ, ∀ z : Euc 4, S < ‖z‖ → ∀ i j : Fin 4,
      ‖iteratedFDeriv ℝ k (fun y => G i j y - if i = j then 1 else 0) z‖ ≤ 1 / ‖z‖ ^ N := by
  let L := comap (norm : Euc 4 → ℝ) atTop
  have hN : Tendsto (norm : Euc 4 → ℝ) L atTop := tendsto_comap
  have hb : ∀ᶠ z in L, ∀ i j : Fin 4, ‖z‖ ^ N *
      ‖iteratedFDeriv ℝ k (fun y => G i j y - if i = j then 1 else 0) z‖ < 1 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (h i j k N).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_comap.mp
    (hb.and (hN.eventually (eventually_gt_atTop (0 : ℝ)))))
  refine ⟨S, fun z hz i j => ?_⟩
  obtain ⟨hij, hpos⟩ := hS ‖z‖ hz.le z rfl
  exact (le_div_iff₀ (pow_pos hpos N)).mpr (by simpa [mul_comm] using (hij i j).le)

/-- Order two in the usual real-power convention for all derivative orders. -/
theorem order_two_of_rapid {G : Fin 4 → Fin 4 → Euc 4 → ℝ}
    (h : ∀ i j, RapidJetDecay (fun y => G i j y - if i = j then 1 else 0)) (r₀ : ℝ) (k : ℕ) :
    ∃ C > 0, ∃ S ≥ r₀, ∀ z : Euc 4, S < ‖z‖ → ∀ i j : Fin 4,
      ‖iteratedFDeriv ℝ k (fun y => G i j y - if i = j then 1 else 0) z‖ ≤
        C * ‖z‖ ^ (-((2 : ℝ) + k)) := by
  obtain ⟨S, hS⟩ := component_bound_of_rapid h k (2 + k)
  refine ⟨1, by norm_num, max r₀ S, le_max_left .., fun z hz i j => ?_⟩
  have hh := hS z ((le_max_right ..).trans_lt hz) i j
  have he : (2 : ℝ) + k = ((2 + k : ℕ) : ℝ) := by norm_num
  rw [one_mul, he, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← one_div]
  exact hh

/-- The ADM mass in this chart vanishes, with the dimension-four boundary integral above. -/
theorem zero_adm_of_rapid {G : Fin 4 → Fin 4 → Euc 4 → ℝ}
    (h : ∀ i j, RapidJetDecay (fun y => G i j y - if i = j then 1 else 0)) : HasADMMass G 0 := by
  obtain ⟨S, hS⟩ := component_bound_of_rapid h 1 4
  apply hasADMMass_zero_of_derivative_bound G (S := S) (C := 1)
  intro z hz i j
  simpa only [norm_iteratedFDeriv_one, fderiv_sub_const] using hS z hz i j

end BryantBlueprint
