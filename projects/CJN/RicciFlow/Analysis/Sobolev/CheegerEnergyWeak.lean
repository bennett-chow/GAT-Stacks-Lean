/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergyConvexity
import Mathlib.Analysis.LocallyConvex.WeakSpace

/-! The actual Cheeger energy has convex, strongly closed sublevel sets.
Separation of closed convex sets therefore makes it lower semicontinuous
for the weak topology of the fixed L2 space. This does not assert a
varying-space Mosco lower bound. -/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem convex_sublevel_cheegerEnergy (μ : Measure X) (c : ℝ≥0∞) :
    Convex ℝ {u : Lp ℝ 2 μ | cheegerEnergy μ u ≤ c} := by
  intro u hu v hv a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := by apply NNReal.coe_injective; exact hab
  have h := cheegerEnergy_convex_combination hab' u v
  change cheegerEnergy μ (a • u + b • v) ≤ c
  apply h.trans
  calc
    _ ≤ (a' : ℝ≥0∞) * c + (b' : ℝ≥0∞) * c := by
      gcongr
      · exact hu
      · exact hv
    _ = c := by rw [← add_mul, ← ENNReal.coe_add, hab', ENNReal.coe_one, one_mul]

theorem isClosed_weak_sublevel_cheegerEnergy (μ : Measure X) (c : ℝ≥0∞) :
    IsClosed {w : WeakSpace ℝ (Lp ℝ 2 μ) |
      cheegerEnergy μ ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm w) ≤ c} := by
  let s : Set (Lp ℝ 2 μ) := {u | cheegerEnergy μ u ≤ c}
  have hs : IsClosed s := (lowerSemicontinuous_cheegerEnergy μ).isClosed_preimage c
  have hconv := convex_sublevel_cheegerEnergy μ c
  have hcl : closure ((toWeakSpace ℝ (Lp ℝ 2 μ)) '' s) =
      (toWeakSpace ℝ (Lp ℝ 2 μ)) '' s := by
    rw [← hconv.toWeakSpace_closure ℝ, hs.closure_eq]
  have hc := closure_eq_iff_isClosed.mp hcl
  convert hc using 1
  ext w
  constructor
  · intro hw
    exact ⟨(toWeakSpace ℝ (Lp ℝ 2 μ)).symm w, hw, LinearEquiv.apply_symm_apply _ _⟩
  · rintro ⟨u, hu, rfl⟩
    exact hu

theorem lowerSemicontinuous_weak_cheegerEnergy (μ : Measure X) :
    LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ 2 μ) =>
      cheegerEnergy μ ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm w)) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr (isClosed_weak_sublevel_cheegerEnergy μ)

theorem cheegerEnergy_le_liminf_of_weak {μ : Measure X} {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ}
    (hu : Tendsto (fun n => toWeakSpace ℝ (Lp ℝ 2 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) v))) :
    cheegerEnergy μ v ≤ liminf (fun n => cheegerEnergy μ (u n)) atTop := by
  have h := (lowerSemicontinuous_iff_le_liminf.mp (lowerSemicontinuous_weak_cheegerEnergy μ))
    (toWeakSpace ℝ (Lp ℝ 2 μ) v)
  exact h.trans hu.liminf_le_liminf_comp
end MeasureTheory
