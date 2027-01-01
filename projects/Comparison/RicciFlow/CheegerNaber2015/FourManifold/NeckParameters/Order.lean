/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Gauge

/-! Effective finite orders agree for independently selected sufficiently accurate marked shells. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

private theorem IsAlignedShellTransition.card_le {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    {Q D : RoundSphereQuotient V 3}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    {e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞} {l r η ε : ℝ} {K : Set V}
    {A : V ≃ₗᵢ[ℝ] V} {F : V → V} (H : IsAlignedShellTransition Q D e e' l r K η ε A F) :
    Nat.card Q.Γ ≤ Nat.card D.Γ := by
  choose f hf using H.deck
  apply Nat.card_le_card_of_injective f
  intro a b hab
  apply orth_rep_injective_of_free_sphere_action Q.ρ Q.action_free
  ext1 x
  apply A.injective
  rw [hf,hf,hab]

private theorem exists_order_inequality_on_common_band (Q D : RoundSphereQuotient.{0, 0} V 3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞),
      IsMarkedC1RoundShellApproximation Q g p (1/2) 1 ε e →
      IsMarkedC1RoundShellApproximation D g p (1/2) 1 ε e' → Nat.card Q.Γ ≤ Nat.card D.Γ := by
  obtain ⟨t,ht,H⟩ := exists_aligned_marked_shell_transition Q D
    (a := 1/2) (b := 1) (c := 1/2) (d := 1) (l := 5/8) (r := 7/8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (K := ∅) isCompact_empty (empty_subset _) (η := 1) zero_lt_one
  refine ⟨t,ht,?_⟩
  intro M top ch sm g p e e' h₁ h₂
  obtain ⟨_,_,h⟩ := H M g p e e' h₁ h₂
  exact h.card_le

/-- Two-sided original chart capture allows alignment in each direction on one common
annulus. Effectiveness gives two finite group injections and hence equality of orders. -/
theorem exists_equal_order_on_common_marked_shell (Q D : RoundSphereQuotient.{0, 0} V 3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞),
      IsMarkedC1RoundShellApproximation Q g p (1/2) 1 ε e →
      IsMarkedC1RoundShellApproximation D g p (1/2) 1 ε e' → Nat.card Q.Γ = Nat.card D.Γ := by
  obtain ⟨a,ha,H⟩ := exists_order_inequality_on_common_band Q D
  obtain ⟨b,hb,H'⟩ := exists_order_inequality_on_common_band D Q
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro M top ch sm g p e e' h₁ h₂
  exact le_antisymm (H M g p e e' (h₁.mono (min_le_left ..)) (h₂.mono (min_le_left ..)))
    (H' M g p e' e (h₂.mono (min_le_right ..)) (h₁.mono (min_le_right ..)))

/-- No matching group or common comparison is assumed for the chosen neighboring original
charts. The correction recovers the exact group equivalence from their shared overlap. -/
theorem exists_dyadic_shell_gauge_of_marked_charts (Q D : RoundSphereQuotient.{0, 0} V 3)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (s : ℝ) (hs : 0 < s)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞),
      IsMarkedC1RoundShellApproximation Q (scaleMetric (s⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr hs)) g) p (1/4) 3 ε e →
      IsMarkedC1RoundShellApproximation D (scaleMetric ((s/2)⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr (half_pos hs))) g) p (1/4) 3 ε e' →
      Nonempty (DyadicShellGauge Q D e e' δ) := by
  obtain ⟨t,ht,H⟩ := exists_equal_order_on_common_marked_shell Q D
  obtain ⟨u,hu,huδ,H'⟩ := exists_dyadic_shell_gauge Q D hδ
  let ε := min (t / 2) u
  have hε : 0 < ε := lt_min (half_pos ht) hu
  have heh : ε ≤ t/2 := min_le_left ..
  have heu : ε ≤ u := min_le_right ..
  refine ⟨ε,hε,heu.trans huδ,?_⟩
  intro M top ch sm g p s hs e e' h₁ h₂
  have hD := h₂.rescaled (by norm_num) hε (s := 2) (by norm_num)
  rw [common_dyadic_metric g hs] at hD
  apply H' M g p s hs e e' _ (h₁.mono heu) (h₂.mono heu)
  exact H M _ p e _ ((h₁.restrict_band (by norm_num) (by norm_num)).mono (by linarith))
    ((hD.restrict_band (by norm_num) (by norm_num)).mono (by linarith))

end DifferentialGeometry.FourManifold
