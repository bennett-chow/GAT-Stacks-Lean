/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialVelocityInputs
import SpatialChartLaw

/-! # Uniform determinant bound in the fixed real frame -/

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

local notation "d" => Module.finrank ℝ E
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

open private chart_frames chart_gram_eq from OriginalBallAtlasSources
open private gram_positive from OriginalGramFrameSources
open private jet_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Bound the logarithm of the square root first. The factor
two in the exponent converts back to the real determinant. -/
theorem spatial_gram_floor (x : G) (b : Frame) (r l R C : ℝ) (m : ℕ) :
    SpatialGramFloor x b r l R C m := by
  unfold SpatialGramFloor
  intro c U sub h θ Ω u f data z hz
  obtain ⟨hh,ph,ht,cl,ho,po,eq,ratio,reg,_,_,cap⟩ := data
  obtain ⟨e,he⟩ := chart_frames x b
  have pos : (spatialGram x b Ω z).PosDef := by
    have p := gram_positive Ω ho _ (po (c.symm z)) (e z)
    rw [chart_gram_eq x b e he Ω z (sub hz)] at p
    exact p
  refine ⟨?_,pos⟩
  have law := (spatial_chart_law x b U h θ Ω u l f sub hh ph ht cl ho po eq ratio z hz).2.1
  have h₁ : |f z + spatialLogVolume x b h z| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (jet_zero reg).2.1 z hz
  have h₂ : |l * u (c.symm z)| ≤ ‖l‖ * C := by
    rw [abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (cap z hz) (abs_nonneg _)
  change Real.log (Real.sqrt (spatialGram x b Ω z).det) = _ at law
  rw [Real.log_sqrt pos.det_pos.le] at law
  exact (Real.le_log_iff_exp_le pos.det_pos).mp (by
    linarith only [law,(abs_le.mp h₁).1,(abs_le.mp h₂).1])


end MMPCheck.Projective
end
