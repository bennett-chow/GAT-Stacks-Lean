/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialFixedInputs
import SmoothingSchwarz

/-! # Static Schwarz comparison with the signed shift -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open private static_peak static_transfer from RicciFlow.Geometry.Flow.RicciFlow.NativeStaticSchwarz
open DifferentialGeometry.Geometry.Riemannian
open Manifold

/-- The linear shift contributes a constant to the logarithmic
inequality. The trace coefficient can be chosen before g. -/
theorem spatial_shift_schwarz [T2Space G] [CompactSpace G] [Nonempty G]
    (h : Met) (l K : ℝ) : SpatialShiftSchwarz h l K := by
  intro kh hl hk
  obtain ⟨κ,hκ⟩ := exists_targetCurvatureBound h
  let P := 2 * (K + κ) + 1
  let n := (Module.finrank ℂ E : ℝ)
  have hκ0 := hκ.1
  have hp : 0 < P := by unfold P; positivity
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨P,2 * (1 + P * (n + l)),hp,by
    linarith only [mul_nonneg hp.le (add_nonneg hn hl)],?_⟩
  intro g u m kg hr hm hΔ
  obtain ⟨x,hx,hmax⟩ := static_peak g h P u
  have hs := smoothing_schwarz g h id kg kh contMDiff_id hκ0 hκ x hl hk (fun v => by
    simp only [id_eq,mfderiv_id,ContinuousLinearMap.id_apply]
    exact hr x v)
  have bound := hs.trans (hmax.trans (mul_le_mul_of_nonneg_left (hΔ x) hp.le))
  have hb : energy g h id x ≤ P * (n + l) := by
    have hpl := mul_le_mul_of_nonneg_right (show 1 ≤ P by unfold P; linarith) hl
    unfold P n at *
    linarith only [bound,hpl]
  intro y v
  have hw := static_transfer (CurvedMapEnergy.energy_nonneg g h id y)
    (CurvedMapEnergy.energy_nonneg g h id x) hp (hm x) hb (hx y)
  have he := SchwarzPotential.pullbackValue_le_energy g h id y v
  simp only [SchwarzPotential.pullbackValue,id_eq,mfderiv_id,
    ContinuousLinearMap.id_apply] at he
  exact he.trans (mul_le_mul_of_nonneg_right hw (metric_inner_self_nonneg g y v))


end MMPCheck.Projective
end
