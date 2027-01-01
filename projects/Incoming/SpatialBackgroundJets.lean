/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialUniformJets

/-! # Reference density and the varying background in local coordinates -/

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
open IsManifold
open private chart_frames chart_gram_eq chart_matrix_smooth from OriginalBallAtlasSources
open private gram_positive from OriginalGramFrameSources

/-- The reference volume term is smooth in the fixed basis on the
whole chart, using strict positivity of the Gram determinant. -/
theorem spatial_reference_jet (x : G) (b : Frame) (h : Form₂) :
    SpatialReferenceJet x b h := by
  intro hh ph z hz
  let W := fun p => Matrix.of fun i j =>
    DifferentialForm.chartPullback (chartAt E x) h p ![b i, Complex.I • b j]
  obtain ⟨e, he⟩ := chart_frames x b
  have hp : 0 < (W z).det := by
    unfold W
    rw [← chart_gram_eq x b e he h z hz]
    exact (gram_positive h hh _ (ph _) (e z)).det_pos
  have hd : ContDiffAt ℝ ∞ (fun p => (W p).det) z :=
    Matrix.contDiff_det.contDiffAt.comp z (chart_matrix_smooth x b h z hz)
  exact (Real.contDiffAt_log.mpr (Real.sqrt_pos.mpr hp).ne').comp z (hd.sqrt hp.ne')

private theorem tensor_smooth (x : G) (A : Form₂) (z : E) (hz : z ∈ (chartAt E x).target) :
    ContDiffAt ℝ ∞ (spatialTensor x A) z := by
  have hr : chartAt E x ∈ IsManifold.maximalAtlas I ∞ G := IsManifold.chart_mem_maximalAtlas x
  have hs := contMDiffOn_symm_of_mem_maximalAtlas hr
  exact (chart_twist (E := E)).contDiff.contDiffAt.comp z
    ((DifferentialForm.contDiffOn_chartPullback _ hs A).contDiffAt
      ((chartAt E x).open_target.mem_nhds hz))

/-- The parameter dependence of the background is linear. -/
theorem spatial_background_jets (x : G) (U : Set E) (A h : Form₂) (δ : ℕ → ℝ) (k : ℕ) :
    SpatialBackgroundJets x U A h δ k := by
  intro op comp sub hd
  let P := fun z : ℝ × E => spatialTensor x A z.2 + z.1 • spatialTensor x h z.2
  refine spatial_uniform_jets U P _ k op comp ?_ (fun j y hy => tensor_smooth x _ y (sub hy)) ?_
  · intro t z hz
    exact ((tensor_smooth x A z (sub hz)).comp (t,z) contDiffAt_snd).add
      (contDiffAt_fst.smul ((tensor_smooth x h z (sub hz)).comp (t,z) contDiffAt_snd))
  refine Eventually.of_forall fun j => ⟨δ j, ⟨(hd j).1.le, (hd j).2.le⟩, ?_⟩
  intro z _
  ext a d
  rfl


end MMPCheck.Projective
end
