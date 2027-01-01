/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Marked
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.DeckGroup

/-! A single compatible Euclidean normalization for maps made in two distinct dyadic units. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

theorem IsMarkedC1RoundShellApproximation.mono {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 4) ∞ M] {Q : RoundSphereQuotient V 3} {g : SmoothRiemannianMetric (𝓡 4) M}
    {p : M} {a b ε η : ℝ} {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    (h : IsMarkedC1RoundShellApproximation Q g p a b ε e) (hh : ε ≤ η) :
    IsMarkedC1RoundShellApproximation Q g p a b η e := by
  constructor
  · refine ⟨h.source,?_,fun z hz => (h.forward z hz).trans_le hh,fun x hx hx' => ?_⟩
    · intro z hz u w
      apply (h.metric z hz u w).trans
      gcongr
    · obtain ⟨hx₀,hm⟩ := h.capture x hx hx'
      exact ⟨hx₀,hm.trans_le hh⟩
  · intro x hx hx'
    exact ⟨(h.cartesian x hx hx').1.trans_le hh,(h.cartesian x hx hx').2.trans_le hh⟩

private theorem dyadic_metric_identity {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) {s : ℝ} (hs : 0 < s) :
    scaleMetric ((2:ℝ)⁻¹ ^ 2) (by norm_num)
        (scaleMetric ((s/2)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (half_pos hs))) g) =
      scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  simp only [scaleMetric_inner]
  field_simp

/-- Independently selected shell charts at original scales s and s/2 have an actual
smooth lifted transition in the larger length unit. Its orthogonal normalization is
uniform on every prescribed compact subset of the radial overlap (1/2,1). -/
theorem exists_aligned_original_dyadic_shell_transition (Q D : RoundSphereQuotient.{0, 0} V 3)
    {l r : ℝ} (hl : 1 / 2 ≤ l) (hlr : l < r) (hr : r < 1)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ openCartesianAnnulus l r) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (s : ℝ) (hs : 0 < s)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞),
      IsMarkedC1RoundShellApproximation Q (scaleMetric (s⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr hs)) g) p (1/2) 2 ε e →
      IsMarkedC1RoundShellApproximation D (scaleMetric ((s/2)⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr (half_pos hs))) g) p (1/2) 2 ε e' →
      ∃ (A : V ≃ₗᵢ[ℝ] V) (F : V → V), IsAlignedShellTransition Q D e
        (rescaledRoundShellMap D e' (s := 2) (by norm_num)) l r K η (2*ε) A F := by
  obtain ⟨t,ht,h⟩ := exists_aligned_marked_shell_transition Q D
    (a := 1/2) (b := 2) (c := 1/4) (d := 1) (by norm_num) (by norm_num) hl
    (by linarith) hlr (by linarith) hr hK hKU hη
  refine ⟨t/2,half_pos ht,?_⟩
  intro M top ch sm g p s hs e e' he he'
  have h' := he'.rescaled (by norm_num) (half_pos ht) (s := 2) (by norm_num)
  rw [dyadic_metric_identity g hs] at h'
  have heq : 2*(t/2) = t := by ring
  rw [show (1/2:ℝ)/2 = 1/4 by norm_num,show (2:ℝ)/2 = 1 by norm_num,heq] at h'
  rw [heq]
  exact h M _ p e _ (he.mono (half_le_self ht.le)) h'

end DifferentialGeometry.FourManifold
