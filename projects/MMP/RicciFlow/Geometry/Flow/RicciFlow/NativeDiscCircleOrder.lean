/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectiveCircle

/-! # Pointwise order by affine disc tests -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Upgrade an almost-everywhere comparison to the center of
a patch by testing affine complex lines. The submean condition
is imposed on the lower function plus its local background. -/
def nativeDiscCircleOrderContract : Prop :=
  ∀ {N X : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace N X]
    [IsManifold 𝓘(ℂ, N) ∞ X] [MeasurableSpace X] [BorelSpace X]
    (h : SmoothRiemannianMetric 𝓘(ℝ, N) X) (e : OpenPartialHomeomorph X N)
    (D : Set N) (Q : N → ℝ) (F G : X → ℝ) (p : X),
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ, N) ∞ X → p ∈ e.source → IsOpen D →
    D ⊆ e.target → e p ∈ D → (∀ z ∈ D, ContinuousAt Q z) →
    UpperSemicontinuous F → (∃ B : ℝ, ∀ y, |F y| ≤ B) → UpperSemicontinuous G →
    (∀ᵐ y ∂riemannianVolumeMeasure 𝓘(ℝ, N) X h, F y ≤ G y) →
    (∀ v : N, (∀ z ∈ Metric.ball (0 : ℂ) 2, e p + z • v ∈ D) →
      let W := fun z : ℂ => F (e.symm (e p + z • v)) + Q (e p + z • v)
      W 0 ≤ Real.circleAverage W 0 1) →
    F p ≤ G p

open Metric

private lemma pull_null {N X : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [FiniteDimensional ℂ N] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace N X] [IsManifold 𝓘(ℂ, N) ∞ X] [MeasurableSpace X] [BorelSpace X]
    (h : SmoothRiemannianMetric 𝓘(ℝ, N) X) (e : OpenPartialHomeomorph X N)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, N) ∞ X)
    (S : Set X) (hs : MeasurableSet S) (hn : riemannianVolumeMeasure 𝓘(ℝ, N) X h S = 0) :
    ∃ B : Set N, MeasurableSet B ∧ modelHaar B = 0 ∧
      ∀ z ∈ e.target, e.symm z ∈ S → z ∈ B := by
  let f := fun z : e.target => e.symm (z : N)
  let B := (Subtype.val : e.target → N) '' (f ⁻¹' S)
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm
  have hb : MeasurableSet B :=
    (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.2
      (hf.measurable hs)
  refine ⟨B, hb, ?_, fun z hz h' => ⟨⟨z, hz⟩, h', rfl⟩⟩
  have hr := ComplexManifold.maximalAtlas_real he
  let Φ : PartialDiffeomorph 𝓘(ℝ, N) 𝓘(ℝ, N) N X 1 :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hr).of_le (by simp)
      contMDiffOn_invFun := (contMDiffOn_of_mem_maximalAtlas hr).of_le (by simp) }
  have hsrc : B ⊆ Φ.source := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hi : Φ '' B ⊆ S := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hx
  have hzero := measure_mono_null hi hn
  rw [riemannianVolumeMeasure_image_param_eq h Φ hb hsrc] at hzero
  have hd := ENNReal.measurable_ofReal.comp_aemeasurable
    (((paramDensity_contOn h Φ).mono hsrc).aemeasurable (μ := modelHaar) hb)
  by_contra hne
  obtain ⟨z, hz, hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    ((lintegral_eq_zero_iff' hd).mp hzero)
  exact (ENNReal.ofReal_pos.mpr (paramDensity_pos h Φ (hsrc hz))).ne' hz'

private lemma choose_circle {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [FiniteDimensional ℂ N]
    (B : Set N) (hb : MeasurableSet B) (hn : modelHaar B = 0)
    (x : N) (r : ℝ) (hr : 0 < r) :
    ∃ v ∈ ball (0 : N) r, ∀ᵐ s : ℝ ∂volume, x + circleMap 0 1 s • v ∉ B := by
  have hm : Continuous (fun p : ℝ × N => x + circleMap 0 1 p.1 • p.2) :=
    continuous_const.add (((continuous_circleMap 0 1).comp continuous_fst).smul continuous_snd)
  have ha : ∀ᵐ v ∂modelHaar, ∀ᵐ s : ℝ ∂volume, x + circleMap 0 1 s • v ∉ B := by
    apply (Measure.ae_ae_comm (μ := volume) (ν := modelHaar)
      (p := fun (s : ℝ) (v : N) =>
      x + circleMap 0 1 s • v ∉ B) (hm.measurable hb.compl)).mp
    refine ae_of_all _ fun s => ?_
    let a := circleMap 0 1 s
    have hne : a ≠ 0 := norm_pos_iff.mp (by simp [a])
    let g := fun y : N => a⁻¹ • (y - x)
    have hg : DifferentiableOn ℝ g B :=
      (differentiable_id.sub_const x).const_smul a⁻¹ |>.differentiableOn
    have hs := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero modelHaar hg hn
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with v hv hv'
    apply hv
    exact ⟨x + a • v, hv', by simp [g, inv_smul_smul₀ hne]⟩
  exact Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos modelHaar (0 : N) hr).ne' (ae_restrict_of_ae ha)

open private angles angle_average angle_mem angle_integrable
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTerminalCircle

private local instance : IsFiniteMeasure angles := Real.isFiniteMeasure_restrict_Ioc _ _

private lemma bound_average (W : ℂ → ℝ) (b : ℝ)
    (hi : Integrable (fun s => W (circleMap 0 1 s)) angles)
    (hb : ∀ᵐ s : ℝ ∂volume, W (circleMap 0 1 s) ≤ b) : Real.circleAverage W 0 1 ≤ b := by
  have h := angle_average (fun _ => b)
  rw [Real.circleAverage_const] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * Real.pi)
  rw [angle_average, h]
  exact integral_mono_ae hi (integrable_const b) (ae_restrict_of_ae hb)

/-- A failure at one point persists as a strict upper bound on
the majorant in a chart. A sufficiently short complex line can
be chosen with the volume exception angularly null. -/
theorem native_disc_circle_order : nativeDiscCircleOrderContract := by
  intro N X _ _ _ _ _ _ _ _ _ _ h e D Q F G p he hp ho hd hx hq hf hf' hg ha hw
  let S := {y | ¬ F y ≤ G y}
  have hs : MeasurableSet S := (measurableSet_le hf.measurable hg.measurable).compl
  obtain ⟨B, hb, hn, hB⟩ := pull_null h e he S hs (ae_iff.mp ha)
  by_contra! hlt
  have hu : UpperSemicontinuousAt (fun z => G (e.symm z) + Q z) (e p) :=
    (UpperSemicontinuousAt.comp (hg _) (e.continuousAt_symm (hd hx))).add
      (hq _ hx).upperSemicontinuousAt
  obtain ⟨b, hb₀, hb₁⟩ := exists_between (add_lt_add_left hlt (Q (e p)))
  have hnear : ∀ᶠ z in 𝓝 (e p), z ∈ D ∧ G (e.symm z) + Q z < b :=
    (ho.eventually_mem hx).and (hu b (by simpa only [e.left_inv hp] using hb₀))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨v, hv, hgood⟩ := choose_circle B hb hn (e p) (r / 2) (by positivity)
  let L := fun z : ℂ => e p + z • v
  have hl (z) (hz : z ∈ ball (0 : ℂ) 2) : L z ∈ D ∧ G (e.symm (L z)) + Q (L z) < b := by
    apply hr'
    rw [mem_ball, dist_eq_norm]
    simp only [L, add_sub_cancel_left, norm_smul]
    rw [mem_ball, dist_zero_right] at hv hz
    exact (mul_le_mul_of_nonneg_right hz.le (norm_nonneg v)).trans_lt (by linarith only [hv])
  let A := fun s => L (circleMap 0 1 s)
  have hc : Continuous A :=
    continuous_const.add ((continuous_circleMap 0 1).smul continuous_const)
  have hd' (s) : A s ∈ D := (hl _ (angle_mem 2 one_lt_two s)).1
  have he' : Continuous (fun s => e.symm (A s)) := continuous_iff_continuousAt.mpr
    fun s => (e.continuousAt_symm (hd (hd' s))).comp hc.continuousAt
  obtain ⟨C, hC⟩ := hf'
  have hi : Integrable (fun s => F (e.symm (A s))) angles :=
    (integrable_const C).mono' (hf.measurable.comp he'.measurable).aestronglyMeasurable
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hC _)
  have hj : Integrable (fun s => Q (A s)) angles := angle_integrable _
    (continuous_iff_continuousAt.mpr fun s => (hq _ (hd' s)).comp hc.continuousAt)
  let W := fun z => F (e.symm (L z)) + Q (L z)
  have hlo : W 0 ≤ Real.circleAverage W 0 1 := hw v fun z hz => (hl z hz).1
  have hhi : Real.circleAverage W 0 1 ≤ b := by
    refine bound_average W b (hi.add hj) ?_
    filter_upwards [hgood] with s hs
    have hle : F (e.symm (A s)) ≤ G (e.symm (A s)) :=
      not_not.mp (fun h' => hs (hB _ (hd (hd' s)) h'))
    exact (add_le_add_left hle _).trans (hl _ (angle_mem 2 one_lt_two s)).2.le
  exact hb₁.not_ge (by simpa only [W, L, zero_smul, add_zero, e.left_inv hp] using hlo.trans hhi)

end DifferentialGeometry.PDE.RicciFlow
end
