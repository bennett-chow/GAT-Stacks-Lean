/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialBoundInputs

/-! # A uniform potential bound for the unnormalized smoothing equation -/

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
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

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

local notation "Sc" => C^∞⟮I, G; ℝ⟯
variable {ι : Type*} [Fintype ι]

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ G] in
private theorem exp_density (t : ι → Sc) (a : ι → ℝ) (q : Sc) (δ : ℝ)
    (hd : 0 < δ) (ht : ∀ i y, 0 ≤ t i y) (u r : Sc) (l : ℝ) (x : G) :
    Real.exp (smoothExponent t a δ l q u r x) =
      Real.exp (l * (u x - r x)) * spatialDensity t a q δ x := by
  simp only [smoothExponent, spatialDensity, Real.exp_add, Real.exp_sum, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (add_pos_of_nonneg_of_pos (ht i x) hd), add_comm δ, mul_comm]

private theorem mass_ratio (h g : SmoothRiemannianMetric I G)
    (hh : CanonicalKahlerPotential.IsKahler h) (hg : CanonicalKahlerPotential.IsKahler g)
    (z : G → ℝ) (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (mass : kahlerVolume g = (kahlerVolume h).withDensity
      (fun x => ENNReal.ofReal (Real.exp (z x)))) (x : G) :
    volumeRatio (canonicalFundamentalForm g) (canonicalFundamentalForm h) x =
      Real.exp (z x) := by
  obtain ⟨hh₁, hh₂, _⟩ := native_disc_class_bounds h isCompact_univ hh
  obtain ⟨hg₁, hg₂, _⟩ := native_disc_class_bounds g isCompact_univ hg
  have speed := speed_of_measure h g (fun _ => 1) (fun y => 2 * z y)
    continuous_const (fun _ => one_pos) (continuous_const.mul hz.continuous) (by
      simpa only [adaptedVolume, kahlerVolume, mul_one,
        show ∀ y, 2 * z y / 2 = z y by intro y; ring]
        using mass)
  have gm := metricOfForm_of_hermitian hg.1
  have hm := metricOfForm_of_hermitian hh.1
  have eq : z x =
      Real.log (volumeRatio (canonicalFundamentalForm g) (canonicalFundamentalForm h) x) := by
    rw [← metricDensityRatio_eq_volumeRatio g h _ _ gm hm, ← metricDensityRatioPOUContract E G]
    simpa only [div_one] using mul_left_cancel₀ two_ne_zero (speed x)
  rw [eq, Real.exp_log (volumeRatio_pos hg₁ (hg₂ x) hh₁ (hh₂ x))]

/-- For a fixed positive implicit time step, use the original density
itself in the reference comparison. The normalization of the measure
in the crossing bound contributes no extra factor to the equation. -/
theorem spatial_bound [ConnectedSpace G] [Nontrivial E]
    (h : SmoothRiemannianMetric I G) (A : Form E G 2)
    (t : ι → Sc) (a : ι → ℝ) (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G)
    (q : Sc) (u r : ℕ → Sc) (l : ℝ) : SpatialBound h A t a δ g q u r l := by
  rintro hh ha sem patch ht hd lim data hl ⟨B, hb⟩ kg form mass
  have pos (j : ℕ) := (hd j).1
  have smooth (j : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (spatialDensity t a q (δ j)) := by
    have eq : spatialDensity t a q (δ j) =
        fun x => Real.exp (smoothExponent t a (δ j) 0 q (u j) (r j) x) := by
      funext x
      rw [exp_density t a q _ (pos j) ht, zero_mul, Real.exp_zero, one_mul]
    rw [eq]
    exact Real.contDiff_exp.contMDiff.comp
      (smooth_exponent_ddc t a (δ j) 0 q (u j) (r j) (pos j) ht).1
  let f : ℕ → Sc := fun j => ⟨_, smooth j⟩
  have fp (j x) : 0 < f j x := mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (ht i x) (pos j)) _)
  have step := spatial_resolution_bound h hh A ha sem.2 patch
    (δ := δ) (fun j => ⟨pos j, (hd j).2.le⟩) lim f u (v := fun j => r j)
    (ρ := 1) (h := 1 / (2 * l)) one_pos (by positivity) fp hb data
  have good (j x) := (native_disc_class_bounds (g j) isCompact_univ (kg j)).2.1 x
  dsimp only at step
  specialize step (fun j x => by rw [← form j]; exact good j x)
  have bd : ∃ U : ℝ, ∀ j x, |u j x| ≤ U := by
    apply step
    intro j x
    have sm := (smooth_exponent_ddc t a (δ j) l q (u j) (r j) (pos j) ht).1
    rw [← form j, one_mul, mass_ratio h (g j) hh (kg j) _ sm (mass j),
      exp_density t a q _ (pos j) ht]
    have rate : (u j x - r j x) / (2 * (1 / (2 * l))) = l * (u j x - r j x) := by
      field_simp
    rw [rate]
    rfl
  obtain ⟨U, size⟩ := bd
  exact ⟨max 0 U, le_max_left .., fun j x => (size j x).trans (le_max_right ..)⟩

end MMPCheck.Projective
end
