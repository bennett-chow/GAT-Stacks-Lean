/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLawInputs

/-! # The regular chart equation from a compact smooth step -/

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

variable [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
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


omit [CompactSpace G] in
private theorem open_klt (Ω : TopologicalSpace.Opens G) (x : Ω)
    (e : Module.Basis κ ℂ E) (h : SmoothRiemannianMetric I G) :
    kltCoefficient e (h.restrictOpen Ω) x = kltCoefficient e h x.val := by
  have eq : metricGram (h.restrictOpen Ω) x (complexRealBasis (E := E) e) =
      metricGram h x.val (complexRealBasis (E := E) e) := by
    ext i j
    exact SmoothRiemannianMetric.restrictOpen_inner _ _ _ _ _
  unfold kltCoefficient
  rw [eq]

omit [CompactSpace G] in
/-- Compute the speed in the chosen basis for any positive spatial
matrix paired with a genuine metric. -/
theorem spatial_speed (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (e : Ω → Module.Basis κ ℂ E)
    (h : SmoothRiemannianMetric I G) (W : Ω → ℝ) (g : SmoothRiemannianMetric I Ω)
    (u : Ω → ℝ) (x : Ω) (hp : 0 < W x) (pos : (C.spatialMatrix u x).PosDef)
    (pair : FrameQuadratic (e x) g x (C.spatialMatrix u x)) :
    C.volumeSpeed (spatialLog Ω e h W) u x =
      2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) g x / W x) := by
  let R := riemannianVolumeDensity (h.restrictOpen Ω) g x / W x
  let D := kltCoefficient (e x) h x.val / 2 ^ n * W x
  have hr : 0 < R := div_pos (riemannianVolumeDensity_pos _ _ _) hp
  have hd : 0 < D :=
    mul_pos (div_pos (klt_coefficient_pos _ _ _) (by positivity)) hp
  have eq := klt_log_speed (e x) (h.restrictOpen Ω) g x hp
  rw [open_klt, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hr,
    chart_top g x (e x) _ pos pair] at eq
  have top : (C.spatialMatrix u x).topCoefficient = D * R := by
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0)
    rw [← eq]
    dsimp only [D, R]
    field_simp
  change 2 * (Real.log (C.spatialMatrix u x).topCoefficient - Real.log D) = 2 * Real.log R
  rw [top, Real.log_mul hd.ne' hr.ne', add_sub_cancel_left]

omit [CompactSpace G] in
/-- Use the compact reference and one existing physical slice to
identify the logarithm in the regular chart. -/
theorem spatial_reference (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (e : Ω → Module.Basis κ ℂ E) (A : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (W : Ω → ℝ) (g : SmoothRiemannianMetric I Ω)
    (u d R : Ω → ℝ) :
    SpatialReference Ω C e A h W g u d R := by
  rintro chart hp hw hd hg smooth pos rate ⟨hu, form⟩ mass
  obtain ⟨_, du⟩ := centered_levi C A e chart u smooth
  funext x
  have pair : FrameQuadratic (e x) g x (C.spatialMatrix u x) := by
    intro v
    refine Eq.trans ?_ (du x v)
    rw [← form]
    exact ((canonicalFundamentalForm_apply g hg x v (J x v)).trans (hg x v v)).symm
  have speed := speed_of_measure (h.restrictOpen Ω) g W d hw hp hd mass x
  rw [rate x, ← spatial_speed Ω C e h W g u x (hp x) (pos x) pair] at speed
  unfold volumeSpeed at speed
  linarith only [speed]


end MMPCheck.Projective
end
