/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.NormalGraphMass
import HarmonicMaps.MeasureTheory.SharpSphericalImage

/-!
# Sharp spherical mass of images of truncated normal graphs

Compose on the actual finite-dimensional parameter plane and restrict to
parameters whose graph points lie in the given set. The horizontal inverse
estimate retains the ambient ball radius; the sharp spherical image theorem
removes the raw Hausdorff unit-ball factor. No global extension, measurable
set, finite-mass premise or finite-dimensional ambient space is required.
Source: Chow--Jiang--Naber, working revision2026-10-26-v73, Chapter2,
`l:spherical:sharp_parameter_image`, and its normal-graph application.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {F : Type*} [MetricSpace F]
  [MeasurableSpace F] [BorelSpace F]

/-- Sharp spherical mass of a Lipschitz image of an arbitrary portion of a
normal graph lying in a positive-radius ball centered on that graph. Only
the parameter subspace is required to be finite-dimensional. -/
theorem sphericalHausdorffMeasure_image_le_of_normalGraph
    (P : Submodule ℝ E) [FiniteDimensional ℝ P] (q : E)
    {g : P → Pᗮ} {U : Set P} {K L : ℝ≥0} {f : E → F} {T : Set E}
    (hg : LipschitzOnWith K g U) (hf : LipschitzOnWith L f T)
    (v₀ : P) {s : ℝ} (hs : 0 < s)
    (hgraph : T ⊆ (fun v : P => q + (v : E) + (g v : E)) '' U)
    (hball : T ⊆ ball (q + (v₀ : E) + (g v₀ : E)) s) :
    (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) : Measure F) (f '' T) ≤
      ((L * (1 + K) : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
        ENNReal.ofReal s ^ Module.finrank ℝ P := by
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let G : P → E := fun v => q + (v : E) + (g v : E)
  let V : Set P := U ∩ G ⁻¹' T
  have hVT : MapsTo G V T := fun _ hv => hv.2
  have hVball : V ⊆ ball v₀ s := by
    intro v hv
    exact (normalGraph_parameter_dist_le P q g v v₀).trans_lt (hball hv.2)
  have himage : G '' V = T := by
    apply Subset.antisymm
    · rintro z ⟨v, hv, rfl⟩
      exact hv.2
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := hgraph hz
      exact ⟨v, ⟨hv, hz⟩, rfl⟩
  have hG : LipschitzOnWith (1 + K) G V :=
    (lipschitzOnWith_normalGraph P q hg).mono inter_subset_left
  have hH : LipschitzOnWith (L * (1 + K)) (f ∘ G) V := hf.comp hG hVT
  have htarget : (f ∘ G) '' V = f '' T := by
    rw [image_comp, himage]
  calc
    (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) : Measure F) (f '' T) =
        (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) : Measure F)
          ((f ∘ G) '' V) := by rw [htarget]
    _ ≤ ((L * (1 + K) : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
        (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) : Measure P) V :=
      hH.sphericalHausdorffMeasure_image_le
    _ ≤ ((L * (1 + K) : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
        (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) : Measure P)
          (ball v₀ s) := mul_le_mul_right (measure_mono hVball) _
    _ = ((L * (1 + K) : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
        ENNReal.ofReal s ^ Module.finrank ℝ P := by
      rw [Measure.sphericalHausdorffMeasure_ball v₀ hs]

end Submodule
end
