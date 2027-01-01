/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import EntryDependence

/-! # Tangential rank from the inverse row -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

open private field_properties from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartTensors

omit [CompactSpace G] [T2Space G] [FiniteDimensional ℂ E] in
/-- Noninjectivity of the projected complex derivative gives a
kernel in the second slot of the original twisted bilinear form. -/
theorem affine_branch_rank {n : ℕ} {A : Form E G 2} (sem : IsSemipositive11 A)
    (ψ : Model (n + 2) → G) (i : Fin (n + 2)) (y : Model (n + 1))
    (sm : ContMDiffAt 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ ψ (nativeDiscBranchAxis i y))
    (branch : nativeDiscAffineBranch A ψ i y) :
    (RankMass.complexGram (tangentBilinear
      (swappedField (nativeDiscChartField A ψ) i (tangentInclusion n y)))).rank ≤ n := by
  classical
  obtain ⟨R, K, _, _, _, _, _, _, _, _, l, m, x, z, e, ρ, H, unit, dim, hρ, eq, van, pair⟩ :=
    branch
  obtain ⟨L, hL, pull⟩ := native_disc_row_pullback A n m ψ i y ρ H sm hρ pair
  obtain ⟨k, a, b, ha, hb, entry, _⟩ := native_disc_local_ratios R x unit
  have hev : ∀ᶠ w in 𝓝 y, nativeDiscEntryIdeal R x ≤ RingHom.ker (e w) := by
    have hv (j : Fin k) (s : Fin l) : ∀ᶠ w in 𝓝 y, e w (b j s) = 0 := by
      apply van (a j) _ s _ (hb j s)
      rw [← ha]
      exact Ideal.subset_span (Set.mem_range_self _)
    filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (hv j))] with w hw
    exact (entry _).mpr hw
  have hD : HasStrictFDerivAt (fun w j => e w (z j)) L y :=
    hL.congr_of_eventuallyEq eq
  obtain ⟨v, hv, ker⟩ := native_disc_row_derivative R (n + 1) m e z y L hD (by
    intro t
    obtain ⟨P, hp, he⟩ := entry_dependence R x n unit dim t
    exact ⟨P, hp, hev.mono fun _ hw => hw he⟩)
  apply native_disc_row_gram n
  · intro u w
    let T := nativeDiscBranchAxis i
    let F := nativeDiscChartField A ψ (T y)
    change F (T (complexJ _ u)) (T (complexJ _ w)) = F (T u) (T w)
    have rot (z) : T (complexJ _ z) = complexJ _ (T z) := T.map_smul Complex.I z
    rw [rot, rot]
    exact (field_properties A sem ψ (T y) (sm.mdifferentiableAt (by simp))).2.2 _ _
  refine ⟨v, hv, fun w => ?_⟩
  exact (pull w v).trans (by rw [ker, map_zero])

end MMPCheck.Projective
end
