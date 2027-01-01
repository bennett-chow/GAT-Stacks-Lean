/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialChartInputs

/-! # The chart equation in the prescribed real basis -/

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

open private chart_frames chart_gram_eq from OriginalBallAtlasSources
open private gram_density gram_positive from OriginalGramFrameSources

private theorem log_volume_difference (x : G) (b : Frame) (h Ω : Form₂)
    (hh : IsReal11 h) (ph : ∀ y, PosAt h y) (ho : IsReal11 Ω) (po : ∀ y, PosAt Ω y)
    (z : E) (hz : z ∈ (chartAt E x).target) :
    Real.log (volumeRatio Ω h ((chartAt E x).symm z)) =
      spatialLogVolume x b Ω z - spatialLogVolume x b h z := by
  obtain ⟨e, he⟩ := chart_frames x b
  have hp := (gram_positive Ω ho _ (po ((chartAt E x).symm z)) (e z)).det_pos
  have hq := (gram_positive h hh _ (ph ((chartAt E x).symm z)) (e z)).det_pos
  rw [gram_density h Ω _ (e z), Real.sqrt_div hp.le,
    Real.log_div (Real.sqrt_pos.mpr hp).ne' (Real.sqrt_pos.mpr hq).ne',
    chart_gram_eq x b e he Ω z hz, chart_gram_eq x b e he h z hz]
  rfl

/-- The determinant ratio, diagonal Hessian law and chart symmetry
refer to the same actual positive form. -/
theorem spatial_chart_law (x : G) (b : Frame) (U : Set E) (h θ Ω : Form₂)
    (u : Sc) (l : ℝ) (f : E → ℝ) :
    SpatialChartLaw x b U h θ Ω u l f := by
  unfold SpatialChartLaw
  intro c sub hh ph ht cl ho po form ratio z hz
  have hz' := sub hz
  obtain ⟨reg, diag⟩ := native_chart_ddc x u z hz'
  have closed : DifferentialForm.exteriorDerivative Ω = 0 := by
    rw [form]
    unfold manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, cl, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  refine ⟨reg, ?_, (native_chart_swap Ω ho closed x).1.2.2.1 z hz',
    (native_chart_swap θ ht cl x).1.2.2.1 z hz', ?_⟩
  · have eq := log_volume_difference x b h Ω hh ph ho po z hz'
    rw [ratio z hz, Real.log_exp] at eq
    linarith only [eq]
  intro a
  rw [form]
  exact congrArg (fun r : ℝ => spatialTensor x θ z a a + r) (diag a)


end MMPCheck.Projective
end
