/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import AxisChartMeasure
import DiskSmoothing
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAxisDensity

/-! # The smoothing envelope for the prescribed crossing equations -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential

open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "vol" => riemannianVolumeMeasure II G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold

local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

open Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

open private actual_axis_units from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAxisDensity
open private chart_measure from AxisChartMeasure
open FCapacityDistinctPrimeDensity (closedPolydisc localNorms)

/-- Use one common disk around the center for all components.
The radius squared is absorbed into each active positive unit. -/
theorem axis_smoothing (h : SmoothRiemannianMetric II G) (d : ℕ) (t : G → ι → ℝ)
    (a : ι → ℝ) (b : G → ℝ) (δ : ℕ → ℝ) : AxisSmoothing h d t a b δ := by
  classical
  unfold AxisSmoothing
  intro ν μ hd axes ha cb hb hδ lim
  obtain ⟨sm, charts⟩ := native_disc_marking_pointaxes t d hd axes
  have ct := fun i => (sm i).continuous
  apply disk_smoothing μ (d + 2) t a b δ ct ha cb hb hδ lim
  intro x
  obtain ⟨χ, hx, hzero, hc, hi, I, j, hj, germs⟩ := charts x
  obtain ⟨κ, u, R, hR, domain, cu, pu, eq⟩ :=
    actual_axis_units t ct d x χ hx hzero I j hj germs
  let r : (Fin (d + 2) → ℂ) ≃L[ℂ] (Fin (d + 2) → ℂ) :=
    (LinearEquiv.smulOfNeZero ℂ _ (R : ℂ) (Complex.ofReal_ne_zero.mpr hR.ne'))
      |>.toContinuousLinearEquiv
  let T := r.trans (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (d + 2) => ℂ)).symm
  let K := closedBall (0 : Fin (d + 2) → ℂ) 1
  have norm (z : Fin (d + 2) → ℂ) (k : Fin (d + 2)) : ‖r z k‖ = R * ‖z k‖ := by
    change ‖(R : ℂ) * z k‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have sub : MapsTo r K (closedPolydisc (d + 2) R) := by
    intro z hz k
    have hle : ‖z‖ ≤ 1 := by simpa only [K, mem_closedBall, dist_zero_right] using hz
    rw [norm]
    exact mul_le_of_le_one_right hR.le ((pi_norm_le_iff_of_nonneg zero_le_one).mp hle k)
  have hT : MapsTo T K χ.target := fun _ hz => domain (sub hz)
  obtain ⟨W, φ, N, ho, hm, meas, bound, cont, same⟩ := chart_measure h hd χ hc hi T hT x hx hzero
  let k := fun i => if hv : i ∈ I then κ ⟨i, hv⟩ else (0 : Fin (d + 2))
  have slot (i) (hv : i ∈ I) : k i = κ ⟨i, hv⟩ := dite_eq_left hv
  let w := fun i z => u i (r z) * R ^ 2
  refine ⟨W, φ, N, I, k, w, ho, hm, meas, bound, cont, ?_, ?_, ?_⟩
  · intro i hi l hl he
    rw [slot i hi, slot l hl] at he
    exact congrArg Subtype.val (κ.injective he)
  · intro i hmem
    refine ⟨((cu i).comp r.continuous.continuousOn sub).mul continuousOn_const, ?_⟩
    intro z hz
    refine ⟨mul_pos (pu i _ (sub hz)) (sq_pos_of_pos hR), ?_⟩
    rw [same hz]
    change t (χ.symm (WithLp.toLp 2 (r z))) i = u i (r z) * R ^ 2 * ‖z (k i)‖ ^ 2
    have val := eq _ (sub hz) i
    unfold localNorms at val
    rw [dite_eq_left hmem, Complex.normSq_eq_norm_sq, norm, mul_pow, ← mul_assoc] at val
    rw [slot i hmem]
    exact val
  · intro i hmem z hz
    have val := eq _ (sub hz) i
    unfold localNorms at val
    rw [dite_eq_right hmem] at val
    rw [same hz]
    exact (pu i _ (sub hz)).trans_eq val.symm

end MMPCheck.Projective
end
