/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.ExteriorBarrier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Annular
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PotentialBarrier

/-! # Exterior power comparison for curvature decay

The normalized soliton drift admits a strict inverse-power supersolution.
This gives an elliptic version of the maximum-principle comparison used for
the weighted squared deviation in Zhao–Zhu, Proposition 2.4.
-/

noncomputable section
open Filter Manifold Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Compact potential bands above the start of the selected end. -/
def NormalEndChart.CompactTailBands (C : NormalEndChart g f) : Prop :=
  ∀ a : ℝ, C.start < a → ∀ b : ℝ, IsCompact {x : M | a ≤ f x ∧ f x ≤ b}

omit [T3Space M] in
theorem NormalEndChart.compactTailBands (C : NormalEndChart g f) : C.CompactTailBands :=
  fun _ ha b => C.isCompact_band ha b

/-- A decaying scalar subsolution with forcing of order `f^(-e-1)` is
bounded above by a constant times `f^(-e)` on the exterior. -/
theorem PositiveSolitonChart.exterior_power_comparison (hs : PositiveSolitonChart g f)
    (u : C^∞⟮I₄, M; ℝ⟯) {e a S K : ℝ} (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hS : 0 ≤ S)
    (hf : ∀ t : ℝ, IsCompact {x : M | S ≤ f x ∧ f x ≤ t})
    (hlim : Tendsto u (comap (f : M → ℝ) atTop) (𝓝 0))
    (hu : ∀ x, S < f x → -K * (a + f x)^(-e - 1) ≤ weightedLaplacian g (-f) u x) :
    ∃ C > 0, ∀ x, S ≤ f x → u x ≤ C * (a + f x)^(-e) := by
  obtain ⟨b, hb, hΔ⟩ := hs.exists_power_barrier he ha
  obtain ⟨L, hL⟩ := (hf S).bddAbove_image u.contMDiff.continuous.continuousOn
  have ha₀ : 0 < a := by linarith
  let Z := max (2*K/e) (L / (a+S)^(-e))
  let C := max 0 Z + 1
  have hC₀ : 0 < C := by dsimp only [C]; linarith only [le_max_left (0 : ℝ) Z]
  have hC : K < C * (e / 2) := by
    have h : 2*K/e < C := by
      change 2*K/e < max 0 Z + 1
      have hz : 2*K/e ≤ Z := le_max_left _ _
      linarith only [hz, le_max_right 0 Z]
    linarith only [(div_lt_iff₀ he).mp h]
  have hbar : L ≤ C * (a + S)^(-e) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg ha₀ hS) _)).mp
    have hz : L/(a+S)^(-e) ≤ Z := le_max_right _ _
    change L/(a+S)^(-e) ≤ max 0 Z + 1
    linarith only [hz, le_max_right 0 Z]
  have hpos (x : M) : 0 < a + f x := add_pos_of_pos_of_nonneg ha₀ (hs.potential_nonneg x)
  have hc := exterior_le_barrier_of_compact_bands (S := S) (u := (u : M → ℝ))
    (b := fun x => C * b x)
    f.contMDiff.continuous u.contMDiff.continuous (continuous_const.mul b.contMDiff.continuous)
    hf hlim
    (fun x => by rw [hb]; exact mul_nonneg hC₀.le (Real.rpow_nonneg (hpos x).le _))
    (fun x hx => by rw [hb, hx]; exact (hL ⟨x, ⟨hx.ge, hx.le⟩, rfl⟩).trans hbar)
  refine ⟨C, hC₀, fun x hx => (hc ?_ x hx).trans_eq (by rw [hb])⟩
  intro x hx hm
  let z := u + (-C) • b
  have hm' : IsLocalMax (z : M → ℝ) x := by
    change IsLocalMax (fun y => u y + -C * b y) x
    simpa only [neg_mul, sub_eq_add_neg] using hm
  have hbad := weightedLaplacian_nonpos_of_localMax g (-f) z hm'
  dsimp only [z] at hbad
  rw [weightedLaplacian_add, weightedLaplacian_const_smul] at hbad
  let t := (a + f x)^(-e-1)
  have ht : 0 < t := Real.rpow_pos_of_pos (hpos x) _
  have h₁ : -K*t ≤ weightedLaplacian g (-f) u x := hu x hx
  have h₂ : C*(e/2*t) ≤ C*(-weightedLaplacian g (-f) b x) :=
    mul_le_mul_of_nonneg_left (hΔ x) hC₀.le
  nlinarith only [hbad, h₁, h₂, mul_lt_mul_of_pos_right hC ht]

end BryantBlueprint
