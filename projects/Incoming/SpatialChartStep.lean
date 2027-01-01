/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialAtlasControlInputs
import SpatialLogStep

/-! # Transfer the logarithmic estimate to the given tangent spaces -/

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
open private gram_density gram_positive gram_update gram_rel from OriginalGramFrameSources
open private jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- The choice of frame only occurs pointwise after bounding
the coordinate matrices. Its derivatives never enter the estimate. -/
theorem spatial_chart_step (b : Frame) (k : ℕ) (L a : ℝ) :
    SpatialChartStep (G := G) b k L a := by
  intro ha
  obtain ⟨C,δ,hc,hd,step⟩ := spatial_log_step E (Module.finrank ℝ E) k L a ha
  refine ⟨C,δ,hc,hd,?_⟩
  intro x U op sub Ω V ho po hv hA hB floor p
  obtain ⟨e,he⟩ := chart_frames x b
  have same (η : Form₂) (y) (hy : y ∈ U) :
      gram (e y) (η (p y)) (J (p y)) = spatialGram x b η y :=
    chart_gram_eq x b e he η y (sub hy)
  obtain ⟨lower,rem⟩ := step U op _ _ hA hB floor
  constructor
  · intro y hy v
    have h := lower y hy ((e y).equivFun v)
    have line (η : Form₂) := dotProduct_gram_mulVec (V := E) (e y)
      (η (p y)) (J (p y)) ((e y).equivFun v)
    rw [← same Ω y hy, ← same V y hy, line Ω, line V, (e y).equivFun.symm_apply_apply v] at h
    exact h
  · intro s hs pos
    refine jet_congr op (rem s ⟨hs.1.le,hs.2⟩) ?_
    intro y hy
    have hu := (gram_positive (Ω + s • V) (isReal11_add ho (isReal11_smul s hv))
      (p y) (pos _) (e y)).det_pos
    have hl := (gram_positive Ω ho (p y) (po _) (e y)).det_pos
    dsimp only [Function.comp_apply]
    rw [gram_density Ω (Ω + s • V) (p y) (e y),Real.log_sqrt (div_pos hu hl).le,
      gram_update,gram_rel Ω V ho (p y) (po _) (e y),same Ω y hy,same V y hy]


end MMPCheck.Projective
end
