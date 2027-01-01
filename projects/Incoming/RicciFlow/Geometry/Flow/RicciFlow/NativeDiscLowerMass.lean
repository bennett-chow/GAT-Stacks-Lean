/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscNormalizedVolume

/-! # Lower mass for a semipositive endpoint -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation
open scoped Matrix.Norms.Elementwise

/-- A positive patch gives a lower integral which persists
under every positive majorant in the order of real forms. -/
def nativeDiscLowerMassContract (h : DifferentialForm II M 2) : Prop :=
  IsCompact (univ : Set M) → IsReal11 h → (∀ y, PosAt h y) →
  ∀ μ : Measure M, IsFiniteMeasure μ → μ.IsOpenPosMeasure →
    ∀ A : Form E M 2, IsReal11 A → (∀ y, SemiposAt A y) →
    (∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt A y) →
    Integrable (volumeRatio A h) μ ∧ 0 < ∫ y, volumeRatio A h y ∂μ ∧
      ∀ B : Form E M 2, IsReal11 B → (∀ y, PosAt B y) → (∀ y, SemiposAt (B - A) y) →
        (∫ y, volumeRatio A h y ∂μ) ≤ ∫ y, volumeRatio B h y ∂μ

private lemma thick_ratio_continuous (h A : Form E M 2)
    (hh : IsReal11 h) (hp : ∀ x, PosAt h x) (ha : IsReal11 A) (hap : ∀ x, PosAt A x) :
    Continuous (volumeRatio A h) := by
  let q := metricOfPositiveReal11Form J h canonicalRealTangentJ_sq hh hp
  let g := metricOfPositiveReal11Form J A canonicalRealTangentJ_sq ha hap
  have he : riemannianVolumeDensity q g = volumeRatio A h :=
    funext (MixedTrace.gram_compatibility E M A h h ha hh hh hap hp).2.1
  exact he ▸ (riemannianVolumeDensity_contMDiff q g).continuous

omit [T2Space M] [SigmaCompactSpace M] in
private lemma thick_ratio_tendsto (h A : Form E M 2) (x : M) :
    Tendsto (fun j => volumeRatio (A + FCapacityDistinctPrimeDensity.Consumers.ε j • h) h x)
      atTop (𝓝 (volumeRatio A h x)) := by
  have hc : Continuous (fun t : ℝ => volumeRatio (A + t • h) h x) := by
    simp only [volumeRatio, twistedGram_add, twistedGram_smul]
    exact ((continuous_const.add (continuous_id.smul continuous_const)).matrix_det.div_const
      _).sqrt
  simpa only [zero_smul, add_zero, Function.comp_def] using
    (hc.tendsto 0).comp FCapacityDistinctPrimeDensity.Proof.consumer_epsilon_tendsto

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private lemma thick_pos (h A : Form E M 2) (x : M) (hp : PosAt h x)
    (ha : SemiposAt A x) (t : ℝ) (ht : 0 < t) : PosAt (A + t • h) x := by
  intro v hv
  rw [form_add_apply, form_smul_apply]
  exact add_pos_of_nonneg_of_pos (ha v) (mul_pos ht (hp v hv))

omit [T2Space M] [SigmaCompactSpace M] in
private lemma lower_ratio_order (h A B : Form E M 2)
    (hh : IsReal11 h) (hp : ∀ x, PosAt h x)
    (ha : IsReal11 A) (hap : ∀ x, SemiposAt A x)
    (hb : IsReal11 B) (hbp : ∀ x, PosAt B x) (hd : ∀ x, SemiposAt (B - A) x) (x : M) :
    volumeRatio A h x ≤ volumeRatio B h x := by
  apply le_of_tendsto_of_tendsto (thick_ratio_tendsto h A x) (thick_ratio_tendsto h B x)
  refine Eventually.of_forall fun j => ?_
  let t := FCapacityDistinctPrimeDensity.Consumers.ε j
  have ht : 0 < t := FCapacityDistinctPrimeDensity.Proof.consumer_epsilon_pos j
  have hbs : SemiposAt B x := by
    intro v
    by_cases h : v = 0
    · subst v
      exact le_of_eq ((B x).map_coord_zero 0 rfl).symm
    exact (hbp x v h).le
  refine (form_trace_volume E M (A + t • h) (B + t • h) h h x
    (isReal11_add ha (isReal11_smul t hh)) (isReal11_add hb (isReal11_smul t hh)) hh hh
    (thick_pos h A x (hp x) (hap x) t ht) (thick_pos h B x (hp x) hbs t ht) (hp x)).2.1 ?_
  rw [add_sub_add_right_eq_sub]
  exact hd x

/-- Measure the positive patch using the unthickened density.
Only the comparison is regularized, on both sides by the same amount. -/
theorem native_disc_lower_mass (h : Form E M 2) : nativeDiscLowerMassContract h := by
  intro hc hh hp μ hμ ho A ha hap hv
  let : CompactSpace M := ⟨hc⟩
  have hm : AEStronglyMeasurable (volumeRatio A h) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun j => volumeRatio (A + FCapacityDistinctPrimeDensity.Consumers.ε j • h) h)
      (fun j => ?_) (ae_of_all _ (thick_ratio_tendsto h A))
    exact (thick_ratio_continuous h _ hh hp (isReal11_add ha (isReal11_smul _ hh))
      (fun x => thick_pos h A x (hp x) (hap x) _
        (FCapacityDistinctPrimeDensity.Proof.consumer_epsilon_pos j))).aestronglyMeasurable
  have hi (B : Form E M 2) (hb : IsReal11 B) (hbp : ∀ x, PosAt B x) :
      Integrable (volumeRatio B h) μ :=
    (thick_ratio_continuous h B hh hp hb hbp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ volumeRatio A h := fun _ => Real.sqrt_nonneg _
  have hpos (x : M) : PosAt (A + h) x := by
    simpa only [one_smul] using thick_pos h A x (hp x) (hap x) 1 one_pos
  have hd (x : M) : SemiposAt (A + h - A) x := by
    rw [add_sub_cancel_left]
    intro v
    by_cases hz : v = 0
    · subst v
      exact le_of_eq ((h x).map_coord_zero 0 rfl).symm
    exact (hp x v hz).le
  have hiA : Integrable (volumeRatio A h) μ := by
    refine (hi _ (isReal11_add ha hh) hpos).mono' hm (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hn x)]
    exact lower_ratio_order h A _ hh hp ha hap (isReal11_add ha hh) hpos hd x
  refine ⟨hiA, (integral_pos_iff_support_of_nonneg hn hiA).mpr ?_, ?_⟩
  · obtain ⟨V, hV, hne, hu⟩ := hv
    exact (hV.measure_pos μ hne).trans_le (measure_mono fun x hx =>
      (volumeRatio_pos ha (hu x hx) hh (hp x)).ne')
  intro B hb hbp hle
  exact integral_mono hiA (hi B hb hbp) (lower_ratio_order h A B hh hp ha hap hb hbp hle)

end DifferentialGeometry.PDE.RicciFlow
end
