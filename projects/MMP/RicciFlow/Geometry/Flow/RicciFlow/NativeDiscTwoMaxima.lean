/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFirstNorm

/-! # Two successive maxima for the interior derivative estimate -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation

/-- Freeze Z at the first maximum before forming the second test.
Only positive contacts need an estimate. The bound is independent of b. -/
def nativeDiscTwoMaximaContract : Prop :=
  ∀ {X : Type*} [TopologicalSpace X]
    (K : Set X) (s b H C a c : ℝ) (U V Y : ℝ → X → ℝ),
    let W := Icc s b ×ˢ K
    let δ := a * c / 2
    IsCompact K → 0 < H → 0 ≤ C → 0 < a → 0 < c →
    ContinuousOn (Function.uncurry U) W → ContinuousOn (Function.uncurry V) W →
    (∀ t ∈ Icc s b, ∀ z ∈ K, 0 ≤ V t z ∧ a * V t z ≤ 1 / 2) →
    (∀ t ∈ Icc s b, ∀ z ∈ K, 0 < U t z →
      s < t ∧ K ∈ 𝓝 z ∧ U t z ≤ H * Y t z) →
    (∀ t ∈ Icc s b, ∀ z ∈ K, 0 < U t z → s < t →
      ∀ Z : ℝ, U t z ≤ Z →
      let F := fun r x => U r x + a * Z * V r x
      IsLocalMax (F t) z → IsMaxOn (fun r => F r z) (Icc s t) t →
      0 ≤ C * (1 + Y t z) + δ * U t z * Y t z + a * Z * (C - c * Y t z)) →
    ∀ t ∈ Icc s b, ∀ z ∈ K, U t z ≤ 2 * H + (2 * C + a * (2 * H) * C) / δ

private theorem absorb_maximum (H C a c Z U Y : ℝ)
    (hH : 0 < H) (hC : 0 ≤ C) (ha : 0 < a) (hc : 0 < c)
    (h₁ : Z ≤ 2 * U) (h₂ : U ≤ Z) (h₃ : U ≤ H * Y)
    (h : 0 ≤ C * (1 + Y) + a * c / 2 * U * Y + a * Z * (C - c * Y)) :
    Z ≤ 2 * H + (2 * C + a * (2 * H) * C) / (a * c / 2) := by
  by_cases hz : Z ≤ 2 * H
  · exact hz.trans (le_add_of_nonneg_right (by positivity))
  have hy : 1 ≤ Y := by
    apply le_of_mul_le_mul_left _ hH
    linarith only [h₁, h₃, hz]
  have hpos : 0 < Y := zero_lt_one.trans_le hy
  refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
  apply le_of_mul_le_mul_right _ hpos
  have h₄ : Z ≤ 2 * H * Y := by linarith only [h₁, h₃]
  linarith only [h, mul_le_mul_of_nonneg_left hy hC,
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ a * C by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a * c * Y by positivity)]

/-- Take the larger test only after the first maximum has been
fixed. Its positive maximum stays inside the spatial region. -/
theorem native_disc_two_maxima : nativeDiscTwoMaximaContract := by
  intro X _ K s b H C a c U V Y W δ hK hH hC ha hc hu hv hV hU hrate r hr x hx
  have hW : IsCompact W := isCompact_Icc.prod hK
  have hn : W.Nonempty := ⟨(r, x), hr, hx⟩
  obtain ⟨⟨t₀, z₀⟩, ⟨ht₀, hz₀⟩, h₀⟩ := hW.exists_isMaxOn hn hu
  let Z := U t₀ z₀
  have hub (t : ℝ) (ht : t ∈ Icc s b) (z : X) (hz : z ∈ K) : U t z ≤ Z :=
    h₀ (show (t, z) ∈ W from ⟨ht, hz⟩)
  refine (hub r hr x hx).trans ?_
  by_cases hZ : 0 < Z
  swap
  · exact (le_of_not_gt hZ).trans (by unfold δ; positivity)
  let F := fun t z => U t z + a * Z * V t z
  have hf : ContinuousOn (Function.uncurry F) W := hu.add (continuousOn_const.mul hv)
  obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, hmax⟩ := hW.exists_isMaxOn hn hf
  have hlow : Z ≤ F t z := by
    have h := (hV t₀ ht₀ z₀ hz₀).1
    exact (le_add_of_nonneg_right (show 0 ≤ a * Z * V t₀ z₀ by positivity)).trans
      (hmax (show (t₀, z₀) ∈ W from ⟨ht₀, hz₀⟩))
  have hhalf : Z ≤ 2 * U t z := by
    unfold F at hlow
    linarith only [hlow, mul_le_mul_of_nonneg_left (hV t ht z hz).2 hZ.le]
  have hp : 0 < U t z := by linarith only [hZ, hhalf]
  obtain ⟨hst, hnb, hcost⟩ := hU t ht z hz hp
  apply absorb_maximum H C a c Z (U t z) (Y t z) hH hC ha hc hhalf (hub t ht z hz) hcost
  apply hrate t ht z hz hp hst Z (hub t ht z hz)
  · exact Filter.mem_of_superset hnb fun y hy =>
      hmax (show (t, y) ∈ W from ⟨ht, hy⟩)
  · intro u hu'
    exact hmax (show (u, z) ∈ W from ⟨Icc_subset_Icc_right ht.2 hu', hz⟩)

end DifferentialGeometry.PDE.RicciFlow
end
