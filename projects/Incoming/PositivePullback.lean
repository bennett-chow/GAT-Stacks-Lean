/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted transport of positive solutions on the common open.
-/
import OpenAffine
import VolumePullback


noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace E S] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ S] [IsManifold 𝓘(ℂ, E) ∞ V]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

open DifferentialGeometry.Integral.Measure
variable [T2Space S] [T2Space V] [SigmaCompactSpace S] [SigmaCompactSpace V]

private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

set_option maxHeartbeats 800000 in
-- The density identity unfolds both bundled potentials and their time derivatives.
/-- Restrict the entire proper-time equation along a single holomorphic
map. No assertion at the singular time enters this calculation. -/
theorem positive_pullback (k : S → V) (hk : ContMDiff IC IC ∞ k)
    {L : ℝ} {A χ : DifferentialForm II V 2} {μ : Measure V}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {h : ℝ → SmoothRiemannianMetric II V}
    {g : ℝ → SmoothRiemannianMetric II S} (sol : PositiveSolution L A χ μ φ h)
    (hm : nativeDiscPointTransport k h g)
    (hv : ∀ t, MeasurableEmbedding k ∧
      MeasurePreserving k (riemannianVolumeMeasure II S (g t))
        (riemannianVolumeMeasure II V (h t))) :
    let ck := SchwarzPotential.contMDiff_real_of_complex hk
    let f := fun t => (⟨φ t ∘ k, (φ t).contMDiff.comp ck⟩ : C^∞⟮II, S; ℝ⟯)
    PositiveSolution L (pullback k ck A) (pullback k ck χ) (μ.comap k) f g := by
  intro ck f
  obtain ⟨hs, hl, hg, hw⟩ := sol
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm' : ContMDiff (𝓘(ℝ, ℝ).prod II) (𝓘(ℝ, ℝ).prod II) ∞
        (fun q : ℝ × S => (q.1, k q.2)) :=
      contMDiff_fst.prodMk (ck.comp contMDiff_snd)
    exact hs.comp hm'.contMDiffOn (fun _ hq => ⟨hq.1, mem_univ _⟩)
  · intro a c ha hac hc
    obtain ⟨K, hK⟩ := hl a c ha hac hc
    exact ⟨K, fun s h' v => hK s h' (k v)⟩
  · intro t ht
    exact open_affine k hk (hm t) (hg t ht).1 (hg t ht).2
  intro t ht
  exact volume_pullback (g t) (h t) k (hv t).1 (hv t).2 μ _ (hw t ht)

end MMPCheck
end
