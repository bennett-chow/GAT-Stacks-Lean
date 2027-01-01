/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirectionalMaximum
import OriginalFixedEllipticitySources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Ellipticity from the inverse ratio at contact -/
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

/-- The sole inverse estimate is the unweighted comparison at
a global contact. The minimum is determined from the potential. -/
def nativeContactMetricContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) →
    ∀ P A S : ℝ, 0 < P → 1 ≤ A → 0 ≤ S →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : C^∞⟮II, M; ℝ⟯),
      let Ω := θ + manifoldDdc JJ u u.contMDiff
      IsReal11 Ω → (∀ y, PosAt Ω y) →
      (∀ y, volumeRatio Ω h y ≤ S) →
      (∀ (y : M) (v : TangentSpace II y),
        nativeDirectionalContact θ Ω P u y v → θ y ![v, JJ y v] ≤ A * Ω y ![v, JJ y v]) →
      (∀ y z, u y - u z ≤ C) ∧ ∀ (y : M) (v : TangentSpace II y),
        θ y ![v, JJ y v] ≤ C * Ω y ![v, JJ y v] ∧
        Ω y ![v, JJ y v] ≤ C * θ y ![v, JJ y v]

private theorem dir_propagate {P A m x y r t : ℝ} (hp : 0 < P)
    (ha : 1 ≤ A) (hm : m ≤ x)
    (h : Real.exp (-P * y) * r ≤ Real.exp (-P * x) * t) (ht : t ≤ A) :
    r ≤ A * Real.exp (P * (y - m)) := by
  have hh : Real.exp (-P * x) ≤ Real.exp (-P * m) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hp.le))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-P * y))
  calc
    _ ≤ Real.exp (-P * x) * A :=
      h.trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    _ ≤ Real.exp (-P * m) * A := mul_le_mul_of_nonneg_right hh (zero_le_one.trans ha)
    _ = _ := by
      rw [mul_left_comm (Real.exp (-P * y)), ← Real.exp_add]
      rw [show -P * y + P * (y - m) = -P * m by ring, mul_comm]

variable [Nontrivial E] [T2Space M]

/-- The contact estimate has no exponential loss. The weight
only enters in passing to the global exponential comparison. -/
theorem native_contact_ellipticity : nativeContactMetricContract (E := E) (M := M) := by
  intro h θ hh hhp ht htp P A S hp ha hs
  obtain ⟨C, hc, hC⟩ := native_fixed_ellipticity h θ hh hhp ht htp P A S hp ha hs
  refine ⟨C, hc, ?_⟩
  intro u Ω ho hop hS hi
  obtain ⟨x, v, hv⟩ := native_directional_maximum θ Ω P u u.contMDiff.continuous hop
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    u.contMDiff.continuous.continuousOn
  have hm (y : M) : u b ≤ u y := hb (mem_univ y)
  have ht' := (div_le_iff₀ (hop x v hv.1)).mpr (hi x v hv)
  obtain ⟨hw, hh'⟩ := hC u (u b) hm ⟨b, rfl⟩ ho hop hS (by
    intro y w
    by_cases hz : w = 0
    · rw [hz]
      have he (η : DifferentialForm II M 2) : η y ![0, JJ y 0] = 0 :=
        (η y).map_coord_zero 0 rfl
      rw [he θ, he Ω, mul_zero]
    exact (div_le_iff₀ (hop y w hz)).mp (dir_propagate hp ha (hm x) (hv.2 y w hz) ht'))
  exact ⟨fun y z => (sub_le_sub_left (hm z) (u y)).trans (hw y), hh'⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_contact_ellipticity))

end DifferentialGeometry.PDE.RicciFlow
end
