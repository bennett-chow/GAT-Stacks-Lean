/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSeedValues
import SpatialDiskLevi

/-! # A Levi mean with the original disk, boundary law and scale -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℝ, ℂ)

variable [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


local notation "Sc" => C^∞⟮I, G; ℝ⟯

open MeasureTheory.RegularMassChart
variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The reference scale is itself a submean excess. Equality of the
smooth representatives on the closed unit disk preserves the entire
carrier and the pushed boundary measure even at critical points. -/
theorem spatial_seed_test [T2Space S] [BorelSpace S]
    {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (C : RegularMassChart Ω S n) (d : SpatialDiskSeed Ω P Y) (ν : Measure Circle)
    (t T : ℝ) : SpatialSeedTest C d ν t T := by
  intro hi prob inv pos
  obtain ⟨γ, cp, sm, hol, eq⟩ := spatial_smooth_disk d
  obtain ⟨F, val⟩ := spatial_seed_values d
  let γ₀ := (Subtype.val : Ω → G) ∘ γ
  let φ := C.inclusion ∘ γ
  have cv : Continuous φ := hi.comp cp
  have ez : γ 0 = d.γ 0 := eq 0 (by simp)
  have eb (i : Circle) : γ i = d.γ i := eq i (Circle.norm_coe i).le
  have bound (s : ℝ) :
      spatialExcess d ν s = (∫ i : Circle, F s (γ₀ i) ∂ν) - F s (γ₀ 0) := by
    unfold spatialExcess
    apply congrArg₂ (· - ·)
    · apply integral_congr_ae
      filter_upwards with i
      dsimp only [γ₀, Function.comp_apply]
      rw [eb i]
      exact (val s i (Circle.norm_coe i).le).1.symm
    dsimp only [γ₀, Function.comp_apply]
    rw [ez]
    exact (val s 0 (by simp)).1.symm
  have forms (s : ℝ) (z : ℂ) (hz : ‖z‖ < 1) (v : E) :
      localDdc (F s) (γ₀ z) v (J (γ₀ z) v) = (P + s • Y) (γ₀ z) ![v,J (γ₀ z) v] := by
    dsimp only [γ₀, Function.comp_apply]
    rw [eq z hz.le]
    exact (val s z hz.le).2 v
  have scale : 0 ≤ spatialExcess d ν T := by
    rw [bound,sub_nonneg]
    have hs : ContDiff ℝ ∞ (F T ∘ γ₀) :=
      contMDiff_iff_contDiff.mp ((F T).contMDiff.comp sm)
    have sign (z : ℂ) (hz : ‖z‖ < 1) : 0 ≤ Complex.diskLevi (F T ∘ γ₀) z := by
      let v := mfderiv IC I γ₀ z (1 : ℂ)
      have he := spatial_disk_levi γ₀ (F T) sm hol z hz
      have hp := pos (γ₀ z) v
      erw [← forms T z hz v, ← he] at hp
      exact nonneg_of_mul_nonneg_right hp zero_lt_two
    exact Complex.submean_of_diskLevi_nonneg hs sign ν
  let K := φ '' Metric.closedBall (0 : ℂ) 1
  have comp : IsCompact K := (isCompact_closedBall _ _).image cv
  have mem (z : ℂ) (hz : ‖z‖ ≤ 1) : φ z ∈ K :=
    ⟨z, by rwa [Metric.mem_closedBall,dist_zero_right],rfl⟩
  let e := fun i : Circle => φ i
  have edge : Continuous e := cv.comp continuous_subtype_val
  have meas : Measurable e := edge.measurable
  have supp : ∀ᵐ y ∂ν.map e, y ∈ K :=
    (ae_map_iff meas.aemeasurable comp.measurableSet).mpr
      (Eventually.of_forall fun i => mem i (Circle.norm_coe i).le)
  let d' : Real.LeviMean S := ⟨φ 0, K, mem 0 (by simp), comp, ν.map e,
    (Measure.isProbabilityMeasure_map_iff meas.aemeasurable).mpr prob, supp,
    spatialExcess d ν t, spatialExcess d ν T, scale⟩
  refine ⟨d', congrArg C.inclusion ez, ?_, ?_, rfl, rfl, ν, γ, F t, F T, prob, inv, sm,
    cp, hol, mem, ⟨rfl,rfl,bound t⟩, (bound T).le, fun z hz v => ⟨forms t z hz v, forms T z hz v⟩⟩
  · apply Set.EqOn.image_eq
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact congrArg C.inclusion (eq z hz)
  · exact congrArg (fun g => ν.map g) (funext fun i => congrArg C.inclusion (eb i))


end MMPCheck.Projective
end
