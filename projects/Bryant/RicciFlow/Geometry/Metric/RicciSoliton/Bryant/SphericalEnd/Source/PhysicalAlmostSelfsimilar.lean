/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalEntropyLimit
import RicciFlow.Bamler.Structure.IntervalSelfsimilarEntropy

/-! # Selfsimilarity detection on the physical closed source sequence

Bamler III, arXiv:2009.03243v2, Proposition 7.1 gives the forward Nash-drop
criterion at each fixed spatial radius.
The resulting almost selfsimilarity holds for the canonical source Ricci
solution, its physical kernel, and the projected second pole of the prescribed
measured tangent.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open scoped Topology NNReal ENNReal ContDiff Manifold
namespace BryantBlueprint.EntropyFlatTangent
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
variable (E : EntropyFlatTangent S Q) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)

/-- All fixed positive radii and tolerances give almost selfsimilarity at the
actual second poles along these canonical smooth approximating rows. -/
theorem eventually_isAlmostSelfsimilar {ε r : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    ∀ᶠ j in atTop, IsAlmostSelfsimilar (B.originalSolution j) (B.normalizedKernel j) 0 ε r
      ((S.coords (E.physicalPoleTime (B.index j))).symm (E.physicalPole (B.index j))) := by
  let δ := nashSelfsimilarThreshold (Module.finrank ℝ (Euc 4)) B.Y ε
  have hδ : 0 < δ := nashSelfsimilarThreshold_pos _ _ hε.1
  have hr₂ := sq_pos_of_pos hr
  have h₁ := E.tendsto_canonicalEntropy B (mul_pos hδ hr₂)
  have h₂ := E.tendsto_canonicalEntropy B (mul_pos (inv_pos.mpr hδ) hr₂)
  have hdrop : ∀ᶠ j in atTop, E.canonicalEntropy B j (δ * r ^ 2) -
      E.canonicalEntropy B j (δ⁻¹ * r ^ 2) < δ := by
    have h := h₁.sub h₂
    rw [sub_self] at h
    exact h.eventually_lt_const hδ
  filter_upwards [hdrop, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (max (δ⁻¹ * r^2) (r^2))] with j hj hjT
  have hTj := (le_max_left (δ⁻¹*r^2) (r^2)).trans hjT
  have hrj := (le_max_right (δ⁻¹*r^2) (r^2)).trans hjT
  have ht : Icc (splittingStart 0 δ r) 0 ⊆ (PhysicalSourceSlabs.originalInterval j).carrier := by
    intro u hu
    change -((j : ℝ) + 1) < u ∧ u ≤ 0
    obtain ⟨h,u0⟩ := hu
    change 0 - δ⁻¹ * r^2 ≤ u at h
    exact ⟨by linarith,u0⟩
  apply isAlmostSelfsimilar_of_nash_drop_on_interval (B.originalSolution j) ordConnected_Ioc
    (PhysicalSourceSlabs.interior_subset_regular j) (B.ricci j) (B.rescaled j) hδ hε hr ht le_rfl
  · rw [zero_sub]
    exact B.entropy j _ ⟨hr₂,by linarith⟩
  · simp only [zero_sub]
    exact sub_le_comm.mp hj.le

/-- Choose errors tending to zero on the entire canonical sequence, so any
independent subsequence used for convergence charts retains selfsimilarity. -/
theorem exists_vanishing_selfsimilar_error {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ j in atTop,
      IsAlmostSelfsimilar (B.originalSolution j) (B.normalizedKernel j) 0 (ε j) r
        ((S.coords (E.physicalPoleTime (B.index j))).symm (E.physicalPole (B.index j))) := by
  let e := fun m : ℕ => 1 / ((m : ℝ) + 2)
  have he (m : ℕ) : e m ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [e]; positivity, (div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 2)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  choose N hN using fun m : ℕ => eventually_atTop.mp (E.eventually_isAlmostSelfsimilar B (he m) hr)
  let a := fun j : ℕ => Nat.findGreatest (fun k => N k ≤ j) j
  have ha : Tendsto a atTop atTop := by
    rw [tendsto_atTop]
    intro m
    filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (N m)] with j hj hN
    exact Nat.le_findGreatest hj hN
  have he0 : Tendsto e atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    simpa only [e, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      using hh
  refine ⟨e ∘ a,he0.comp ha,?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with j hj
  exact hN (a j) j (Nat.findGreatest_spec (P := fun k => N k ≤ j) (Nat.zero_le j) hj)

/-- A single strictly increasing sequence satisfies the fixed-radius hypothesis
of Bamler III, Theorem 15.69 with explicit errors tending to zero. -/
theorem exists_selfsimilar_subsequence {r : ℝ} (hr : 0 < r) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ m : ℕ,
      IsAlmostSelfsimilar (B.originalSolution (κ m)) (B.normalizedKernel (κ m)) 0
        (1 / ((m : ℝ) + 2)) r ((S.coords (E.physicalPoleTime (B.index (κ m)))).symm
          (E.physicalPole (B.index (κ m)))) := by
  apply Filter.extraction_forall_of_eventually (P := fun m j =>
    IsAlmostSelfsimilar (B.originalSolution j) (B.normalizedKernel j) 0 (1 / ((m : ℝ) + 2)) r
      ((S.coords (E.physicalPoleTime (B.index j))).symm (E.physicalPole (B.index j))))
  intro m
  apply E.eventually_isAlmostSelfsimilar B _ hr
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  exact ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 2)).mpr (by linarith)⟩

end BryantBlueprint.EntropyFlatTangent
