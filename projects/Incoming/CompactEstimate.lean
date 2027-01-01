/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import DivisorLoss

/-! # From a regularized discrepancy formula to the compact smoothing estimates -/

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


open FCapacityReferenceVolumeRicciProof

variable {ι : Type*} [Fintype ι]

open private form_pos from PhysicalHeight

omit [FiniteDimensional ℂ F] [T2Space B] in
/-- The actual smoothing step now has its Laplacian and scalar Ricci
bounds and the required integrated limit. Only form inequalities and
the signed Ricci lower bound are used for these three conclusions. -/
theorem compact_estimate {d : ℕ} (b : Module.Basis (Fin (2 * (d + 1))) ℝ E)
    (h : SmoothRiemannianMetric I G) (A : Form E G 2) (t : ι → C^∞⟮I, G; ℝ⟯)
    (χ : ι → Form E G 2) (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G)
    (u : ℕ → C^∞⟮I, G; ℝ⟯) (M : ℝ) (k : SmoothRiemannianMetric IF B) (f : G → B) :
    CompactEstimate b h A t χ δ g u M k f := by
  intro D hm a l m c _ _ _ bg ric
  obtain ⟨e, int, nn, abs, lim⟩ := divisor_loss D hm a
  refine ⟨e, fun j => ⟨D.kahler j, (u j).contMDiff, int j, nn j, D.bound j, ?_, ?_⟩, lim⟩
  · intro x
    let H := canonicalFundamentalForm h
    let α := A + δ j • H
    have pot : CanonicalKahlerPotential.Potential (g j) α (u j) :=
      ⟨manifoldDc J (u j) (u j).contMDiff, fun y v =>
        manifoldDc_apply_vec J (u j).contMDiff y v, D.formula j⟩
    have lap := CanonicalKahlerPotential.potential_laplacian (g j) α (u j) (D.kahler j) pot x
    obtain ⟨hh, hp⟩ := form_pos h D.ref
    have inv : SchwarzPotential.IsReal11 α := by
      intro y v w
      change A y ![J y v,J y w] + δ j * H y ![J y v,J y w] = A y ![v,w] + δ j * H y ![v,w]
      rw [D.background.2, show H y ![J y v,J y w] = H y ![v,w] from hh.2 y v w]
    have le : ∀ v, c * SchwarzPotential.pullbackValue k f x v ≤ α x ![v,J x v] := by
      intro v
      change _ ≤ A x ![v,J x v] + δ j * H x ![v,J x v]
      refine (bg x v).trans (le_add_of_nonneg_right (mul_nonneg (D.regular j).1.le ?_))
      by_cases hv : v = 0
      · subst v
        exact le_of_eq ((H x).map_coord_zero 0 rfl).symm
      exact (hp x v hv).le
    have ene := SchwarzPotential.energy_mul_le_complexTrace (g j) k f α inv c x le
    rw [(laplacian_levi_eq (g j) (u j).contMDiff x).trans lap]
    linarith only [ene]
  · intro x v
    refine le_trans ?_ (ric j x v)
    unfold SchwarzPotential.pullbackValue
    linarith only [(le_abs_self _).trans (abs j x v)]

end MMPCheck.Projective
end
