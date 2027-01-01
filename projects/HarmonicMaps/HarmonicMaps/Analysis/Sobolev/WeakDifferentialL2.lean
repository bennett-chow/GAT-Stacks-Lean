/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The actual weak differential as an L2-valued linear map

Coordinate Sobolev witnesses give a continuous linear map into the actual L2
space on each source subset. Inner products and norms are the corresponding
integrals. The original-ball radial datum gives the exact affine residual.
Source: working2026-10-26-v80, Chapter7, `p:sobolev_gram_plane`.
-/

open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The L2-valued actual weakdirectional derivative on a source subset. -/
def weakDifferentialToL2 (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (S : Set E) (hS : S ⊆ Ω) : E →L[ℝ] Lp F 2 (volume.restrict S) :=
  let h (v : E) := (memLp_weakDifferential_apply hu v).mono_measure
    (Measure.restrict_mono hS le_rfl)
  let A : E →ₗ[ℝ] Lp F 2 (volume.restrict S) :=
    { toFun := fun v => (h v).toLp (fun y => weakDifferential hu y v)
      map_add' := by
        intro v w
        exact (MemLp.toLp_congr (h (v + w)) ((h v).add (h w))
          (Filter.Eventually.of_forall fun y => map_add (weakDifferential hu y) v w)).trans
            (MemLp.toLp_add (h v) (h w))
      map_smul' := by
        intro c v
        exact (MemLp.toLp_congr (h (c • v)) ((h v).const_smul c)
          (Filter.Eventually.of_forall fun y => map_smul (weakDifferential hu y) c v)).trans
            (MemLp.toLp_const_smul c (h v)) }
  A.toContinuousLinearMap

theorem weakDifferentialToL2_coeFn
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (S : Set E) (hS : S ⊆ Ω) (v : E) :
    weakDifferentialToL2 hu S hS v =ᵐ[volume.restrict S]
      (fun y => weakDifferential hu y v) := by
  exact ((memLp_weakDifferential_apply hu v).mono_measure
    (Measure.restrict_mono hS le_rfl)).coeFn_toLp

/-- The Gram form of the actual L2 map is directional weak energy. -/
theorem inner_weakDifferentialToL2
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (S : Set E) (hS : S ⊆ Ω) (v w : E) :
    ⟪weakDifferentialToL2 hu S hS v, weakDifferentialToL2 hu S hS w⟫ =
      ∫ y in S, ⟪weakDifferential hu y v, weakDifferential hu y w⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weakDifferentialToL2_coeFn hu S hS v,
    weakDifferentialToL2_coeFn hu S hS w] with y hv hw
  rw [hv, hw]

theorem norm_weakDifferentialToL2_sq
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (S : Set E) (hS : S ⊆ Ω) (v : E) :
    ‖weakDifferentialToL2 hu S hS v‖ ^ 2 =
      ∫ y in S, ‖weakDifferential hu y v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_weakDifferentialToL2]
  simp only [real_inner_self_eq_norm_sq]

/-- The actual radial datum on an admissible ball, before any plane is chosen. -/
def weakRadialL2Datum (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (a : E) (r : ℝ) (hball : ball a r ⊆ Ω) : Lp F 2 (volume.restrict (ball a r)) :=
  (memLp_weakDifferential_apply_linear_sub_on_ball hu a hball
    (ContinuousLinearMap.id ℝ E)).toLp (fun y => weakDifferential hu y (y - a))

theorem weakRadialL2Datum_coeFn
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (a : E) (r : ℝ) (hball : ball a r ⊆ Ω) :
    weakRadialL2Datum hu a r hball =ᵐ[volume.restrict (ball a r)]
      (fun y => weakDifferential hu y (y - a)) := by
  exact (memLp_weakDifferential_apply_linear_sub_on_ball hu a hball
    (ContinuousLinearMap.id ℝ E)).coeFn_toLp

/-- The affine residual is exactly the radial energy about the comparison
point, on the original ball. This identity requires no stationarity. -/
theorem norm_weakDifferentialToL2_sub_radial_sq
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (a : E) (r : ℝ) (hball : ball a r ⊆ Ω) (x : E) :
    ‖weakDifferentialToL2 hu (ball a r) hball (x - a) -
        weakRadialL2Datum hu a r hball‖ ^ 2 =
      ∫ y in ball a r, ‖weakDifferential hu y (x - y)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (weakDifferentialToL2 hu (ball a r) hball (x - a))
      (weakRadialL2Datum hu a r hball),
    weakDifferentialToL2_coeFn hu (ball a r) hball (x - a),
    weakRadialL2Datum_coeFn hu a r hball] with y hsub hv hb
  rw [hsub, Pi.sub_apply, hv, hb, ← map_sub, show x - a - (y - a) = x - y by abel,
    real_inner_self_eq_norm_sq]

end DeGiorgi
end
