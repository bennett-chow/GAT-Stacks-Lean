/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import EquationRicci

/-! # The compact estimates from the unnormalized equation -/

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

omit [FiniteDimensional ℂ F] [T2Space B] in
/-- Obtain the signed Ricci identity on the whole compact resolution,
then take the absolute loss only in the scalar estimate. -/
theorem equation_estimate {d : ℕ}
    (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (h : SmoothRiemannianMetric I G) (A A₀ : Form E G 2)
    (t : ι → C^∞⟮I, G; ℝ⟯) (χ : ι → Form E G 2) (a : ι → ℝ) (δ : ℕ → ℝ)
    (g : ℕ → SmoothRiemannianMetric I G) (q : C^∞⟮I, G; ℝ⟯)
    (u r : ℕ → C^∞⟮I, G; ℝ⟯) (l c M : ℝ) (k : SmoothRiemannianMetric IF B) (f : G → B) :
    EquationEstimate b h A A₀ t χ a δ g q u r l c M k f := by
  intro D hm E₀
  have exactRic (j : ℕ) (x : G) (v : TangentSpace I x) :
      ricciTensorBilin (g j) x v v = -(l * (g j).inner x v v) +
        l * (A₀ x ![v,J x v] + δ j * canonicalFundamentalForm h x ![v,J x v] +
          localDdc (r j) x v (J x v)) - divisorTerm t χ a (δ j) x v := by
    obtain ⟨sm, law⟩ := smooth_exponent_ddc t a (δ j) l q (u j) (r j)
      (D.regular j).1 (fun i => (D.sectionLaw i).2.1)
    have he : (g j).inner x v v = canonicalFundamentalForm (g j) x ![v,J x v] := by
      rw [canonicalFundamentalForm_apply (g j) (D.kahler j).1, (D.kahler j).1]
    rw [ricci_of_exponent h (g j) D.ref (D.kahler j) _ sm (E₀.mass j), law, he,
      D.formula j, form_add_apply, form_add_apply, form_smul_apply, manifoldDdc_eq_localDdc]
    unfold divisorTerm
    simp only [mul_add, Finset.sum_add_distrib]
    linarith only [E₀.affine x v]
  refine ⟨exactRic, compact_estimate b h A t χ δ g u M k f D hm a l l c E₀.rate.le
    E₀.rate.le E₀.scale E₀.major ?_⟩
  intro j x v
  have np : 0 ≤ SchwarzPotential.pullbackValue k f x v :=
    metric_inner_self_nonneg k (f x) _
  have prev := (neg_le_neg (mul_le_of_le_one_left np (D.regular j).2.le)).trans (E₀.previous j x v)
  rw [exactRic]
  linarith only [mul_le_mul_of_nonneg_left prev E₀.rate.le]

end MMPCheck.Projective
end
