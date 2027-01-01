/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.SphericalImage
import HarmonicMaps.Geometry.JonesBetaScale
import HarmonicMaps.Geometry.NormalGraphDini

/-!
# Normal-graph estimates for the actual spherical measure

Proved spherical/raw domination transfers the actual mass, beta and Dini
estimates. The positive finite normalization coefficient remains explicit
in the beta estimates; no equality of the two measures is assumed.
Source: Chow--Jiang--Naber, v49 Chapter2 `d:content` and Chapter8
`e:annular:graph_mass`, `e:annular:graph_beta`, `e:annular:graph_Dini`.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance sphericalNormalGraphNormedSpace (P : Submodule ℝ E) :
    NormedSpace ℝ P := P.normedSpace

private theorem jonesBetaSq_restrict_spherical_le_raw
    (k : ℕ) (T : Set E) (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hct : c ≠ ∞)
    (x : E) (s : ℝ) :
    ((c • (Measure.sphericalHausdorffMeasure k : Measure E)).restrict T).jonesBetaSq
        k x s ≤
      c * ((Measure.hausdorffMeasure (k : ℝ) : Measure E).restrict T).jonesBetaSq
        k x s := by
  rw [Measure.restrict_smul, Measure.jonesBetaSq_smul _ c hc₀ hct]
  exact mul_le_mul_right
    (Measure.jonesBetaSq_mono_measure
      (Measure.restrict_mono_measure
        (Measure.sphericalHausdorffMeasure_le_hausdorffMeasure (X := E) k) T) k x s) c

/-- Local mass of the actual weighted spherical measure on an ambient
truncation of a Lipschitz normal graph. The coefficient can be zero or infinite;
no measurability of the truncating set is required. -/
theorem sphericalHausdorffMeasure_restrict_ball_normalGraph_le
    (P : Submodule ℝ E) (q : E) {g : P → Pᗮ} {U : Set P} {K : ℝ≥0}
    (hg : LipschitzOnWith K g U) (k : ℕ) (c : ℝ≥0∞) (v₀ : P) (s : ℝ)
    {T : Set E}
    (hT : T ∩ ball (q + (v₀ : E) + (g v₀ : E)) s ⊆
      (fun v : P => q + (v : E) + (g v : E)) '' U) :
    ((c • (Measure.sphericalHausdorffMeasure k : Measure E)).restrict T)
        (ball (q + (v₀ : E) + (g v₀ : E)) s) ≤
      c * (((1 + K : ℝ≥0) : ℝ≥0∞) ^ k *
        (Measure.hausdorffMeasure (k : ℝ) : Measure P) (ball v₀ s)) := by
  rw [Measure.restrict_apply measurableSet_ball, Set.inter_comm,
    Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_right
    (((Measure.sphericalHausdorffMeasure_le_hausdorffMeasure (X := E) k) _).trans
      (P.hausdorffMeasure_inter_ball_normalGraph_le q hg k v₀ s hT)) c

/-- The actual spherical-measure squared Jones number of a C² normal graph
obeys the raw graph bound times its positive finite normalization coefficient.
Only the part of the ambient set in the displayed ball must lie in the graph. -/
theorem jonesBetaSq_restrict_spherical_normalGraph_le
    (P : Submodule ℝ E) [FiniteDimensional ℝ P] (q : E)
    {g : P → Pᗮ} {U : Set P} {K M : ℝ≥0}
    (hg : ContDiffOn ℝ 2 g U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hK : ∀ v ∈ U, ‖fderiv ℝ g v‖ ≤ K)
    (hM : ∀ v ∈ U, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ M)
    (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hct : c ≠ ∞)
    {v₀ : P} (hv₀ : v₀ ∈ U) {s : ℝ} (hs : 0 < s) {T : Set E}
    (hT : T ∩ ball (q + (v₀ : E) + (g v₀ : E)) s ⊆
      (fun v : P => q + (v : E) + (g v : E)) '' U) :
    ((c • (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) :
        Measure E)).restrict T).jonesBetaSq
        (Module.finrank ℝ P) (q + (v₀ : E) + (g v₀ : E)) s ≤
      c * (((1 + K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
        (Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure P) (ball 0 1) *
          ENNReal.ofReal ((M : ℝ) ^ 2 * s ^ 2)) := by
  exact (jonesBetaSq_restrict_spherical_le_raw (Module.finrank ℝ P) T c hc₀ hct
    (q + (v₀ : E) + (g v₀ : E)) s).trans
      (mul_le_mul_right
        (P.jonesBetaSq_restrict_normalGraph_le q hg hU hUc hK hM hv₀ hs hT) c)

/-- The square-Dini estimate for the actual weighted spherical graph measure.
This is the existing raw graph Dini estimate transported by measure domination;
the coefficient and the integral of the quadratic radius factor are exact. -/
theorem lintegral_jonesBetaSq_restrict_spherical_normalGraph_le
    (P : Submodule ℝ E) [FiniteDimensional ℝ P] (q : E)
    {g : P → Pᗮ} {U : Set P} {K M : ℝ≥0}
    (hg : ContDiffOn ℝ 2 g U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hK : ∀ v ∈ U, ‖fderiv ℝ g v‖ ≤ K)
    (hM : ∀ v ∈ U, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ M)
    (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hct : c ≠ ∞)
    {v₀ : P} (hv₀ : v₀ ∈ U) {R : ℝ} (hR : 0 < R) {T : Set E}
    (hT : T ∩ ball (q + (v₀ : E) + (g v₀ : E)) R ⊆
      (fun v : P => q + (v : E) + (g v : E)) '' U) :
    (∫⁻ s in Ioo 0 R,
      ((c • (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) :
          Measure E)).restrict T).jonesBetaSq
          (Module.finrank ℝ P) (q + (v₀ : E) + (g v₀ : E)) s
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
      c * (((1 + K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
        (Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure P) (ball 0 1) *
          ENNReal.ofReal ((M : ℝ) ^ 2 * R ^ 2 / 2)) := by
  let μ : Measure E :=
    (Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure E).restrict T
  let x : E := q + (v₀ : E) + (g v₀ : E)
  calc
    (∫⁻ s in Ioo 0 R,
        ((c • (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) :
            Measure E)).restrict T).jonesBetaSq (Module.finrank ℝ P) x s
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
        ∫⁻ s in Ioo 0 R, c * μ.jonesBetaSq (Module.finrank ℝ P) x s
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) :=
      lintegral_mono fun s =>
        jonesBetaSq_restrict_spherical_le_raw (Module.finrank ℝ P) T c hc₀ hct x s
    _ = c * ∫⁻ s in Ioo 0 R, μ.jonesBetaSq (Module.finrank ℝ P) x s
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) :=
      lintegral_const_mul c (μ.measurable_jonesBetaSq_radius _ _)
    _ ≤ _ := mul_le_mul_right
      (P.lintegral_jonesBetaSq_restrict_normalGraph_le q hg hU hUc hK hM hv₀ hR hT) c

/-- Ordinary square-Dini integration for the same actual spherical graph
measure. Its finite quadratic bound and the true radial measurability theorem
justify conversion to real beta values; no infinite value is discarded. -/
theorem integral_jonesBetaSq_restrict_spherical_normalGraph_le
    (P : Submodule ℝ E) [FiniteDimensional ℝ P] (q : E)
    {g : P → Pᗮ} {U : Set P} {K M : ℝ≥0}
    (hg : ContDiffOn ℝ 2 g U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hK : ∀ v ∈ U, ‖fderiv ℝ g v‖ ≤ K)
    (hM : ∀ v ∈ U, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ M)
    (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hct : c ≠ ∞)
    {v₀ : P} (hv₀ : v₀ ∈ U) {R : ℝ} (hR : 0 < R) {T : Set E}
    (hT : T ∩ ball (q + (v₀ : E) + (g v₀ : E)) R ⊆
      (fun v : P => q + (v : E) + (g v : E)) '' U) :
    let F := fun s =>
      (((c • (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) :
          Measure E)).restrict T).jonesBetaSq
          (Module.finrank ℝ P) (q + (v₀ : E) + (g v₀ : E)) s).toReal
    let μ := volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)
    IntegrableOn F (Ioo 0 R) μ ∧ (∫ s in Ioo 0 R, F s ∂μ) ≤
      c.toReal * ((1 + (K : ℝ)) ^ Module.finrank ℝ P *
        ((Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure P)
          (ball 0 1)).toReal * (M : ℝ) ^ 2 * (R ^ 2 / 2)) := by
  let H : ℝ≥0∞ := (Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) :
    Measure P) (ball 0 1)
  have hH : H ≠ ∞ := (measure_ball_lt_top
    (μ := Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ))
    (x := (0 : P)) (r := 1)).ne
  let C : ℝ≥0∞ := c * (((1 + K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P * H *
    ENNReal.ofReal ((M : ℝ) ^ 2))
  have hC : C ≠ ∞ := ENNReal.mul_ne_top hct
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hH)
      ENNReal.ofReal_ne_top)
  let F : ℝ → ℝ≥0∞ := fun s =>
    ((c • (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) :
        Measure E)).restrict T).jonesBetaSq
        (Module.finrank ℝ P) (q + (v₀ : E) + (g v₀ : E)) s
  have hFm : Measurable F := Measure.measurable_jonesBetaSq_radius _ _ _
  have hF (s : ℝ) (hs : s ∈ Ioo 0 R) :
      F s ≤ (C.toNNReal : ℝ≥0∞) * ENNReal.ofReal (s ^ 2) := by
    rw [ENNReal.coe_toNNReal hC]
    have hTs := (inter_subset_inter_right T (ball_subset_ball hs.2.le)).trans hT
    have hb := P.jonesBetaSq_restrict_spherical_normalGraph_le q hg hU hUc hK hM
      c hc₀ hct hv₀ hs.1 hTs
    simpa only [F, C, H, ENNReal.ofReal_mul (sq_nonneg (M : ℝ)), mul_assoc] using hb
  have hh := integral_invDensity_le_of_quadratic_bound hR.le C.toNNReal F hFm hF
  rw [show (C.toNNReal : ℝ) = C.toReal from rfl] at hh
  simpa only [F, C, H, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_one,
    ENNReal.toReal_ofReal (sq_nonneg (M : ℝ)), mul_assoc] using hh

end Submodule

namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A full disk of a normal graph gives the sharp spherical mass lower bound
on any set containing that disk. No regularity of the graph is required here:
its horizontal inverse is the global nonexpanding affine projection. -/
theorem pow_le_sphericalHausdorffMeasure_of_normalGraph_subset
    (P : Submodule ℝ E) [FiniteDimensional ℝ P] [P.HasOrthogonalProjection]
    (q : E) (g : P → Pᗮ) {S : Set E} {r : ℝ} (hr : 0 < r)
    (hgraph : (fun v : P => q + (v : E) + (g v : E)) '' ball 0 r ⊆ S) :
    ENNReal.ofReal r ^ Module.finrank ℝ P ≤
      (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) : Measure E) S := by
  let f : E → P := fun y => P.orthogonalProjectionOnto (y - q)
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hh := P.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (y - q) (z - q)
    simpa only [f, NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_sub_cancel_right] using hh
  apply hf.pow_le_sphericalHausdorffMeasure_of_ball_subset_image (0 : P) hr
  intro v hv
  refine ⟨q + (v : E) + (g v : E), hgraph ⟨v, hv, rfl⟩, ?_⟩
  dsimp only [f]
  have heq : q + (v : E) + (g v : E) - q = (v : E) + (g v : E) := by abel
  rw [heq, map_add, P.orthogonalProjectionOnto_mem_subspace_eq_self,
    P.orthogonalProjectionOnto_apply_of_mem_orthogonal (g v).property, add_zero]

end Submodule
