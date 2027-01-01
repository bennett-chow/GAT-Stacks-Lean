/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTraceCeiling

/-! # A delayed horizontal comparison and the physical density ceiling -/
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

/-- A delay turns the common trace estimate into one horizontal
metric comparison. Keep the independent physical density ceiling. -/
def nativeDiscDelayedTensorContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a s T r K U : ℝ) (Q : ℝ → M → ℝ) (B : Form E M 2)
    (h : SmoothRiemannianMetric II M) (W : M → ℝ),
    let g := S.family.metric
    a < s → 0 < r → 0 < K → (∀ x, 0 < W x) →
    (∀ t ∈ Ioo a T, ∀ x, (t - a) * (1 + Q t x) ≤ K) →
    (∀ t ∈ Ico s T, ∀ x,
      2 * Real.log (riemannianVolumeDensity h (g t) x / W x) ≤ U ∧
      ∀ u : TangentSpace II x, r * B x ![u, J x u] ≤ 4 * Q t x * (g t).inner x u u) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Ico s T, ∀ x,
      riemannianVolumeDensity h (g t) x ≤ C * W x ∧
      ∀ u : TangentSpace II x, c * B x ![u, J x u] ≤ (g t).inner x u u

/-- The trace constant is fixed before the time of evaluation.
The physical ratio is positive so exponentiation loses no information. -/
theorem native_disc_delayed_tensor {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscDelayedTensorContract S := by
  intro a s T r K U Q B h W g has hr hK hW hcap hdata
  let k := 4 * (K / (s - a))
  have hk : 0 < k := mul_pos (by norm_num) (div_pos hK (sub_pos.mpr has))
  refine ⟨r / k, Real.exp (U / 2), div_pos hr hk, Real.exp_pos _, ?_⟩
  intro t ht x
  obtain ⟨hD, hB⟩ := hdata t ht x
  constructor
  · have hpos := div_pos (riemannianVolumeDensity_pos h (g t) x) (hW x)
    apply (div_le_iff₀ (hW x)).mp
    exact (Real.log_le_iff_le_exp hpos).mp (by linarith only [hD])
  intro u
  have ht' : t ∈ Ioo a T := ⟨has.trans_le ht.1, ht.2⟩
  have hQ : 4 * Q t x ≤ k := by
    have h₁ := (le_div_iff₀' (sub_pos.mpr ht'.1)).mpr (hcap t ht' x)
    have h₂ := h₁.trans (div_le_div_of_nonneg_left hK.le (sub_pos.mpr has)
      (sub_le_sub_right ht.1 a))
    exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left zero_le_one) h₂)
      (by norm_num)
  have hn : 0 ≤ (g t).inner x u u := by
    by_cases hu : u = 0
    · simp [hu]
    exact ((g t).pos x u hu).le
  rw [div_mul_eq_mul_div, div_le_iff₀' hk]
  exact (hB u).trans (mul_le_mul_of_nonneg_right hQ hn)

end DifferentialGeometry.PDE.RicciFlow
end
