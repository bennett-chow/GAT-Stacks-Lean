/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatHeightComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-! # Comparison for the original transition probabilities in fixed coordinates -/
noncomputable section
open Set Filter MeasureTheory Metric Bamler Topology
open scoped Topology ENNReal
namespace BryantBlueprint.SphericalEnd

/-- The flattened quadratic distance exhaustion has compact sublevels on
any proper metric space, regardless of the presence of orbifold points. -/
theorem isCompact_flat_distance_sublevel {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (o : X) (R k : ℝ) :
    IsCompact {y : X | 1 + (max (dist o y - R) 0)^2 ≤ k} := by
  have hc : Continuous (fun y : X => 1 + (max (dist o y - R) 0)^2) := by fun_prop
  apply (isCompact_closedBall o (R + |k| + 1)).of_isClosed_subset
    (isClosed_le hc continuous_const)
  intro y hy
  change 1 + (max (dist o y - R) 0)^2 ≤ k at hy
  rw [mem_closedBall,dist_comm]
  have hz := le_max_left (dist o y - R) 0
  nlinarith only [hz,le_abs_self k,hy,sq_nonneg ((max (dist o y-R) 0)-1/2)]

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Set ℝ} {F : MetricFlow.{v} J}
    {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    {e : SliceCoordinates X F} {d : J → X → X → ℝ≥0∞}

/-- Time comparison for a positive stationary spatial supersolution. Only
the heat solution for compact test data is differentiated. The supersolution
and its spatial exhaustion can be unbounded. -/
theorem kernelEvolutionIn_le_exponential_of_contact
    (he : IsGeometricPresentation e d sm (fun _ => L)) (a b : J)
    (hab : a < b) (hJ : Icc (a : ℝ) b ⊆ J)
    (H χ : X → ℝ) (hH : Continuous H) (hn : ∀ x, 0 ≤ H x)
    (hχ : Continuous χ) (hχpos : ∀ x, 1 ≤ χ x)
    (hproper : ∀ R : ℝ, IsCompact {x | χ x ≤ R}) (α K : ℝ) (hK : 0 ≤ K)
    (hcontact : ∀ u : X → ℝ, sm u → ∀ x : X, ∀ k c : ℝ, 0 < k → 0 < c →
      IsLocalMax (fun y => u y - k * H y - c * χ y) x →
      L u x + α * k * H x ≤ c * K * χ x)
    {φ : X → ℝ} (hφ : sm φ) (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hp : ∀ x, 0 ≤ φ x) (hφH : ∀ x, φ x ≤ H x) :
    ∀ t ∈ Icc (a : ℝ) b, ∀ x, kernelEvolutionIn e a φ t x ≤
      Real.exp (-α * (t-a)) * H x := by
  let u := kernelEvolutionIn e a φ
  let k := fun r : ℝ => Real.exp (-α * (r-a))
  have hk (r : ℝ) : 0 < k r := Real.exp_pos _
  have hk' (r : ℝ) : HasDerivAt k (-α * k r) r := by
    convert (((hasDerivAt_id r).sub_const (a:ℝ)).const_mul (-α)).exp using 1 <;> simp [k,mul_comm]
  have hu := he.solves a b hab hJ φ hφ hs hp
  obtain ⟨B,hB⟩ := ((hs.isCompact_range hc).image continuous_abs).bddAbove
  have huB (t : ℝ) (ht : t ∈ Icc (a:ℝ) b) (x : X) : u t x ≤ B := by
    dsimp only [u,kernelEvolutionIn]
    have hr : t ∈ J ∧ (a : ℝ) ≤ t := ⟨hJ ht,ht.1⟩
    rw [dite_eq_left hr]
    apply (le_abs_self _).trans
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := F.kernel a ⟨t,hr.1⟩ hr.2 (e _ x)) (f := fun z => φ ((e a).symm z))
      (C := B) (Eventually.of_forall fun z => hB ⟨φ ((e a).symm z),⟨_,rfl⟩,rfl⟩)
  let w := fun r x => u r x - k r * H x
  have hkc : Continuous k := continuous_iff_continuousAt.mpr fun r => (hk' r).continuousAt
  let dw := fun r x => L (u r) x - (-α * k r) * H x
  have hw := parabolic_nonpos_of_proper_contact χ hχ hχpos hproper K hK w dw
    (hu.1.sub ((hkc.comp continuous_fst).mul (hH.comp continuous_snd)).continuousOn)
    ⟨B,fun r hr x => (sub_le_self _ (mul_nonneg (hk r).le (hn x))).trans (huB r hr x)⟩
    (fun r hr x => ((hu.2.2 r hr).2 x).sub (((hk' r).mul_const (H x)).hasDerivWithinAt))
    (by intro x; simpa [w,k,u,kernelEvolutionIn_initial] using sub_nonpos.mpr (hφH x))
    (by
      intro t ht x c hc' hm
      have h := hcontact (u t) (hu.2.2 t ht).1 x (k t) c (hk _) hc' hm
      dsimp only [dw]
      linarith only [h])
  exact fun t ht x => sub_nonpos.mp (hw t ht x)

end BryantBlueprint.SphericalEnd
