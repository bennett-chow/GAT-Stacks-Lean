/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFixedEllipticity
import OriginalRelativeDetSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Fixed-class ellipticity and oscillation -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation
variable [CompactSpace M] [ConnectedSpace M]

/-- Use the actual current density in h-units. The constants
are chosen before the potential and its attained minimum. -/
def nativeFixedMetricContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) →
    ∀ P A S : ℝ, 0 < P → 1 ≤ A → 0 ≤ S →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : C^∞⟮II, M; ℝ⟯) (m : ℝ),
      let Ω := θ + manifoldDdc JJ u u.contMDiff
      (∀ y, m ≤ u y) → (∃ y, u y = m) → IsReal11 Ω → (∀ y, PosAt Ω y) →
      (∀ y, volumeRatio Ω h y ≤ S) →
      (∀ (y : M) (v : TangentSpace II y),
        θ y ![v, JJ y v] ≤ A * Real.exp (P * (u y - m)) * Ω y ![v, JJ y v]) →
      (∀ y, u y - m ≤ C) ∧ ∀ (y : M) (v : TangentSpace II y),
        θ y ![v, JJ y v] ≤ C * Ω y ![v, JJ y v] ∧
        Ω y ![v, JJ y v] ≤ C * θ y ![v, JJ y v]

private theorem elliptic_scale (d : ℕ) {A P t V R : ℝ}
    (ha : 0 ≤ A) (hv : 0 ≤ V) (hr : V ≤ R) :
    (A * Real.exp (P * t)) ^ d * V ^ 2 ≤ A ^ d * R ^ 2 * Real.exp (d * P * t) := by
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc (d : ℝ) P t]
  calc
    _ ≤ A ^ d * Real.exp (d * (P * t)) * R ^ 2 := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℂ E] [CompactSpace M] [ConnectedSpace M] in
private theorem elliptic_nonneg {η : DifferentialForm II M 2} {y : M}
    (hp : PosAt η y) : SemiposAt η y := by
  intro v
  by_cases hv : v = 0
  · rw [hv]
    exact le_of_eq ((η y).map_coord_zero 0 rfl).symm
  exact (hp v hv).le

variable [Nontrivial E] [T2Space M]

/-- The full real exponent from the determinant gives an exponential
upper bound. Compact oscillation then removes both variable factors. -/
theorem native_fixed_ellipticity : nativeFixedMetricContract (E := E) (M := M) := by
  intro h θ hh hhp ht htp P A S hp ha hs
  obtain ⟨K, hk, hK⟩ := native_fixed_density h θ hh hhp ht htp
  let d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  let Q := (d : ℝ) * P
  let D := A ^ d * (K * S) ^ 2
  have ha0 : 0 ≤ A := le_trans zero_le_one ha
  have hq : 0 < Q := by unfold Q; positivity
  have hd0 : 0 ≤ D := by unfold D; positivity
  obtain ⟨W, hW⟩ := native_metric_oscillation θ Q D hq hd0
    (fun y => elliptic_nonneg (htp y))
  let C := max 1 (max W (max (A * Real.exp (P * W)) (D * Real.exp (Q * W))))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro u m Ω hm hmin ho hop hS hi
  have hu (y : M) (v : TangentSpace II y) : Ω y ![v, JJ y v] ≤
      D * Real.exp (Q * (u y - m)) * θ y ![v, JJ y v] := by
    have h₁ : 1 ≤ A * Real.exp (P * (u y - m)) :=
      one_le_mul_of_one_le_of_one_le ha
        (Real.one_le_exp_iff.mpr (mul_nonneg hp.le (sub_nonneg.mpr (hm y))))
    have h₂ := (hK Ω y ho (hop y)).trans (mul_le_mul_of_nonneg_left (hS y) hk)
    exact (native_inverse_bound Ω θ y _ ho ht (hop y) (htp y) h₁ (hi y) v).trans
      (mul_le_mul_of_nonneg_right
        (elliptic_scale d ha0 (volumeRatio_pos ho (hop y) ht (htp y)).le h₂)
        (elliptic_nonneg (htp y) v))
  have hw := hW u m hm hmin (fun y => elliptic_nonneg (hop y)) hu
  refine ⟨fun y => (hw y).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro y v
  have hb : max (A * Real.exp (P * W)) (D * Real.exp (Q * W)) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · apply (hi y v).trans
    apply mul_le_mul_of_nonneg_right _ (elliptic_nonneg (hop y) v)
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw y) hp.le)) ha0).trans
      ((le_max_left _ _).trans hb)
  · apply (hu y v).trans
    apply mul_le_mul_of_nonneg_right _ (elliptic_nonneg (htp y) v)
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw y) hq.le)) hd0).trans
      ((le_max_right _ _).trans hb)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fixed_ellipticity))

end DifferentialGeometry.PDE.RicciFlow
end
