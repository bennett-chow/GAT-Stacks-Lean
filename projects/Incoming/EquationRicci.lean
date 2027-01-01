/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SmoothingEquationInputs

/-! # The unnormalized equation and the fixed reference curvature -/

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

variable {ι : Type*} [Fintype ι]

/-- Read the exponent with both physical measures in top-power units,
then apply the log volume ratio identity at the same slice. -/
theorem ricci_of_exponent (h g : SmoothRiemannianMetric I G)
    (hh : CanonicalKahlerPotential.IsKahler h) (hg : CanonicalKahlerPotential.IsKahler g)
    (z : G → ℝ) (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (mass : kahlerVolume g = (kahlerVolume h).withDensity
      (fun x => ENNReal.ofReal (Real.exp (z x)))) (x : G) (v : TangentSpace I x) :
    ricciTensorBilin g x v v = ricciFormAt h x v (J x v) - localDdc z x v (J x v) := by
  have speed := speed_of_measure h g (fun _ => 1) (fun y => 2 * z y)
    continuous_const (fun _ => one_pos) (continuous_const.mul hz.continuous) (by
      simpa only [adaptedVolume, kahlerVolume, mul_one,
        show ∀ y, 2 * z y / 2 = z y by intro y; ring]
        using mass)
  have gm := metricOfForm_of_hermitian hg.1
  have hm := metricOfForm_of_hermitian hh.1
  have ratio (y : G) : z y =
      Real.log (volumeRatio (canonicalFundamentalForm g) (canonicalFundamentalForm h) y) := by
    rw [← metricDensityRatio_eq_volumeRatio g h _ _ gm hm, ← metricDensityRatioPOUContract E G]
    simpa only [div_one] using mul_left_cancel₀ two_ne_zero (speed y)
  have law := ricciFormAt_sub_eq g h _ _ z hz gm hm hg.2 hh.2 ratio x v (J x v)
  have ric : ricciFormAt g x v (J x v) = ricciTensorBilin g x v v :=
    CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ g hg.1 hg.2 x v v
  rw [manifoldDdc_eq_localDdc, ric] at law
  linarith only [law]

omit [T2Space G] [CompactSpace G] [Fintype ι] in
private theorem ddc_sum (s : Finset ι) (p : ι → G → ℝ)
    (hp : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (p i)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => ∑ i ∈ s, p i x) ∧
    ∀ x (v w : TangentSpace I x), localDdc (fun y => ∑ i ∈ s, p i y) x v w =
      ∑ i ∈ s, localDdc (p i) x v w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contMDiff_const, localDdc_const 0⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hp i).add ih.1, fun x v w => ?_⟩
    rw [localDdc_add isOpen_univ (hp i).contMDiffOn ih.1.contMDiffOn (mem_univ x), ih.2]

omit [T2Space G] [CompactSpace G] in
/-- Differentiate only the positive regularized logarithms. No limiting
logarithm or division by a section on its zero set enters the formula. -/
theorem smooth_exponent_ddc (t : ι → C^∞⟮I, G; ℝ⟯) (a : ι → ℝ) (δ l : ℝ)
    (q u r : C^∞⟮I, G; ℝ⟯) (hd : 0 < δ) (ht : ∀ i x, 0 ≤ t i x) :
    ContMDiff I 𝓘(ℝ) ∞ (smoothExponent t a δ l q u r) ∧
    ∀ x (v w : TangentSpace I x), localDdc (smoothExponent t a δ l q u r) x v w =
      l * (localDdc u x v w - localDdc r x v w) + localDdc q x v w +
        ∑ i, a i * localDdc (fun y => Real.log (δ + t i y)) x v w := by
  let p := fun i y => a i * Real.log (δ + t i y)
  have logsm (i : ι) : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.log (δ + t i y)) :=
    fun x => (Real.contDiffAt_log.mpr (add_pos_of_pos_of_nonneg hd (ht i x)).ne').contMDiffAt.comp
      x ((contMDiff_const.add (t i).contMDiff) x)
  obtain ⟨sm, sum⟩ := ddc_sum Finset.univ p
    (fun i => contMDiff_const.mul (logsm i))
  have diff := u.contMDiff.sub r.contMDiff
  have main : ContMDiff I 𝓘(ℝ) ∞ (fun x => l * (u x - r x)) := contMDiff_const.mul diff
  have left : ContMDiff I 𝓘(ℝ) ∞ (fun x => l * (u x - r x) + q x) := main.add q.contMDiff
  refine ⟨left.add sm, fun x v w => ?_⟩
  change localDdc (fun y => l * (u y - r y) + q y + ∑ i, p i y) x v w = _
  rw [localDdc_add isOpen_univ left.contMDiffOn sm.contMDiffOn (mem_univ x),
    localDdc_add isOpen_univ main.contMDiffOn q.contMDiff.contMDiffOn (mem_univ x),
    localDdc_const_mul, localDdc_sub isOpen_univ u.contMDiff.contMDiffOn
      r.contMDiff.contMDiffOn (mem_univ x), sum]
  simp only [p, localDdc_const_mul]

end MMPCheck.Projective
end
