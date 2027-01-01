/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import AxisSmoothingInputs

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

open MeasureTheory.Measure
open DifferentialGeometry.Geometry.Riemannian

private theorem area_eq (m : ℕ) :
    polydiskArea (Fin m) = (volume : Measure (Fin m → ℂ)).restrict (ball 0 1) := by
  rw [ball_pi _ one_pos, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rfl

/-- A bounded parametrization density on a closed unit disk yields
an integer local multiplicity, including the conversion of the two
Haar normalizations and the fixed volume scale. -/
theorem disk_measure {m : ℕ} (h : SmoothRiemannianMetric II G)
    (Ψ : PartialDiffeomorph II II E G 1) (e : (Fin m → ℂ) ≃L[ℂ] E)
    (hK : MapsTo e (closedBall 0 1) Ψ.source)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    ∃ (φ : (Fin m → ℂ) → G) (N : ℕ), Measurable φ ∧
      EqOn φ (Ψ ∘ e) (closedBall 0 1) ∧
      (B • vol h).restrict (Ψ '' (e '' ball 0 1)) ≤ N • (polydiskArea (Fin m)).map φ := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let K := closedBall (0 : Fin m → ℂ) 1
  let D := ball (0 : Fin m → ℂ) 1
  have compact : IsCompact K := isCompact_closedBall _ _
  have sub : e '' K ⊆ Ψ.source := hK.image_subset
  have cp := compact.image e.continuous
  obtain ⟨C, bound⟩ := cp.exists_bound_of_continuousOn ((paramDensity_contOn h Ψ).mono sub)
  let g := Ψ ∘ e
  let φ := K.piecewise g (fun _ => g 0)
  have cont : ContinuousOn g K := Ψ.contMDiffOn_toFun.continuousOn.comp e.continuousOn hK
  have meas : Measurable φ :=
    cont.measurable_piecewise continuousOn_const compact.measurableSet
  have same : EqOn φ g K := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have haar : (volume.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let R := addHaarScalarFactor (modelHaar (E := E)) (volume.map e)
  let L := B * ENNReal.ofReal C * (R : ℝ≥0∞)
  have hL : L ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hL
  refine ⟨φ, N, meas, same, Measure.le_iff.mpr ?_⟩
  intro A ha
  let S := φ ⁻¹' A ∩ D
  have ms : MeasurableSet S := (meas ha).inter measurableSet_ball
  have hS : S ⊆ K := inter_subset_right.trans ball_subset_closedBall
  have hsub : e '' S ⊆ Ψ.source := (image_mono hS).trans sub
  have inc : A ∩ Ψ '' (e '' D) ⊆ Ψ '' (e '' S) := by
    rintro _ ⟨hx, y, ⟨z, hz, rfl⟩, rfl⟩
    have hφ : φ z ∈ A := (same (ball_subset_closedBall hz)).symm ▸ hx
    exact ⟨_, ⟨z, ⟨hφ, hz⟩, rfl⟩, rfl⟩
  have he := e.toHomeomorph.measurableEmbedding
  have mb : MeasurableSet (e '' S) := he.measurableSet_image' ms
  have est : vol h (Ψ '' (e '' S)) ≤ ENNReal.ofReal C * modelHaar (e '' S) := by
    rw [riemannianVolumeMeasure_image_param_eq h Ψ mb hsub, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem mb] with z hz
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (bound z (image_mono hS hz)))
  have cmp : modelHaar (e '' S) = (R : ℝ≥0∞) * volume S := by
    rw [isAddLeftInvariant_eq_smul modelHaar (volume.map e), Measure.smul_apply,
      Measure.map_apply e.continuous.measurable mb, Set.preimage_image_eq _ e.injective]
    rfl
  rw [Measure.restrict_apply ha, Measure.smul_apply, smul_eq_mul, Measure.smul_apply,
    Measure.map_apply meas ha, area_eq, Measure.restrict_apply (meas ha), nsmul_eq_mul]
  refine (mul_le_mul_right ((measure_mono inc).trans est) B).trans ?_
  rw [cmp, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_left hN.le _

end MMPCheck.Projective
end
