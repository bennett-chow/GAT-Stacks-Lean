/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingDomination

/-! # Complex isometric transport of marked charts -/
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

/-- Transport a marked chart and its active tests through one complex linear isometry.
The same inverse map is used for both the metric and the almost everywhere identities. -/
def nativeDiscMarkingEuclideanContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [ChartedSpace E W]
    [IsManifold 𝓘(ℝ, E) ∞ W] (h : SmoothRiemannianMetric 𝓘(ℝ, E) W)
    (e : E ≃ₗᵢ[ℂ] F) (y : E) (s A M : ℝ) (f : E → ℂ) (v : E → ℝ) (G : E → W),
    letI : MeasurableSpace E := borel E
    letI : MeasurableSpace F := borel F
    let B := Metric.ball y s
    let U := Metric.ball y (2 * s)
    let ρ := (modelHaar (E := E)).map e
    let S := {x : F | x ∈ Metric.ball (e y) s ∧ f (e.symm x) ≠ 0}
    0 < s → Measurable v → AnalyticOnNhd ℂ f (Metric.closedBall y s) →
    (∃ p ∈ B, f p ≠ 0) → (∀ᵐ z ∂(modelHaar (E := E)).restrict B, f z ≠ 0) →
    (∀ x ∈ U, 0 ≤ A - v x ∧ A - v x ≤ M) →
    (∀ x d : E, ∀ r : ℝ, 0 < r → (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ U) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r) →
    (∀ x ∈ B, f x ≠ 0 → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 G x ∧ ContDiffAt ℝ 2 v x ∧
      ∀ d : E, let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G x d
               h.inner (G x) Y Y = nativeDiscLevi v x d) →
    Measure.IsAddHaarMeasure ρ ∧ Measurable (v ∘ e.symm) ∧
    AnalyticOnNhd ℂ (f ∘ e.symm) (Metric.closedBall (e y) s) ∧
    (∃ p ∈ Metric.ball (e y) s, (f ∘ e.symm) p ≠ 0) ∧
    (∀ x ∈ Metric.ball (e y) (2 * s), 0 ≤ A - v (e.symm x) ∧ A - v (e.symm x) ≤ M) ∧
    (∀ x d : F, ∀ r : ℝ, 0 < r →
      (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ Metric.ball (e y) (2 * s)) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (e.symm (x + z • d)) - v (e.symm x)) 0 r) ∧
    (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) 1 (G ∘ e.symm) x ∧
      ContDiffAt ℝ 2 (v ∘ e.symm) x ∧
      ∀ d : F, let Y := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (G ∘ e.symm) x d
               h.inner (G (e.symm x)) Y Y = nativeDiscLevi (v ∘ e.symm) x d) ∧
    ∀ (K : Set E) (J : ℝ) (ν : Measure W) (w : W → ℝ) (χ : W → E),
      IsCompact K → K ⊆ B → Measurable χ →
      (∀ x, w x ≠ 0 → χ x ∈ K ∧ (f (χ x) ≠ 0 → G (χ x) = x)) →
      (ν.withDensity (fun x => ENNReal.ofReal (w x))).map χ ≤
        ENNReal.ofReal J • (modelHaar (E := E)).restrict K →
      (∀ D : Set E, MeasurableSet D → modelHaar D = 0 → ∀ᵐ x ∂ν, w x ≠ 0 → χ x ∉ D) →
      (∀ᵐ x ∂ν, w x ≠ 0 → e (χ x) ∈ S ∧ (G ∘ e.symm) (e (χ x)) = x) ∧
      (ν.withDensity (fun x => ENNReal.ofReal (w x))).map (e ∘ χ) ≤
        ENNReal.ofReal J • ρ.restrict (e '' K)

open Metric

/-- Change coordinates once for the chart potential, the regular locus,
the terminal metric and the weighted test measure. -/
theorem native_disc_marking_euclidean : nativeDiscMarkingEuclideanContract := by
  intro E _ _ _ F _ _ _ W _ _ _ _ h e y s A M f v G
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  intro B U ρ S hs hv hf hn hfull hbound hc hmetric
  have he := e.continuous.measurable
  have he' := e.symm.continuous.measurable
  have hd (z : F) : dist (e.symm z) y = dist z (e y) := by
    rw [← e.isometry.dist_eq, e.apply_symm_apply]
  have hb {z : F} {r : ℝ} (hz : z ∈ ball (e y) r) : e.symm z ∈ ball y r :=
    mem_ball.mpr ((hd z).trans_lt (mem_ball.mp hz))
  have het {z : E} (hz : z ∈ B) : e z ∈ ball (e y) s :=
    mem_ball.mpr ((e.isometry.dist_eq _ _).trans_lt (mem_ball.mp hz))
  have hlin : ContDiff ℂ 2 (⇑e.symm) := e.symm.toContinuousLinearEquiv.contDiff
  refine ⟨e.toContinuousLinearEquiv.isAddHaarMeasure_map _, hv.comp he', ?_, ?_,
    fun x hx => hbound _ (hb hx), ?_, ?_, ?_⟩
  · intro x hx
    have hx' := mem_closedBall.mpr ((hd x).trans_le (mem_closedBall.mp hx))
    exact (hf _ hx').comp (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt x)
  · obtain ⟨z, hz, hz'⟩ := hn
    exact ⟨e z, het hz, by simpa only [Function.comp_apply, e.symm_apply_apply] using hz'⟩
  · intro x d r hr hr'
    have hi (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : e.symm x + z • e.symm d ∈ U := by
      simpa only [map_add, map_smul] using hb (hr' z hz)
    simpa only [map_add, map_smul] using hc _ _ r hr hi
  · intro x hx
    obtain ⟨h₁, h₂, h₃⟩ := hmetric _ (hb hx.1) hx.2
    obtain ⟨h₄, h₅⟩ := native_disc_pullback e.symm v x hlin.contDiffAt h₂
    have hg : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) 1 e.symm x :=
      contMDiffAt_iff_contDiffAt.mpr ((hlin.restrict_scalars ℝ).of_le (by decide)).contDiffAt
    refine ⟨h₁.comp x hg, h₄, fun d => ?_⟩
    have hcomp := mfderiv_comp x (h₁.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,
      (hlin.differentiable (by decide) x).fderiv_restrictScalars ℝ] at hcomp
    dsimp only
    rw [hcomp, h₅]
    exact h₃ _
  · intro K J ν w χ hK hkb hχ hloc hdom hnull
    constructor
    · have ht := (ae_restrict_iff' measurableSet_ball).mp hfull
      obtain ⟨D, hD, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ht)
      filter_upwards [hnull D hm hz] with x hx hx'
      obtain ⟨h₁, h₂⟩ := hloc x hx'
      have hne : f (χ x) ≠ 0 := fun heq =>
        hx hx' (hD (fun h => h (hkb h₁) heq))
      refine ⟨⟨het (hkb h₁), ?_⟩, ?_⟩
      · rwa [e.symm_apply_apply]
      · simpa only [Function.comp_apply, e.symm_apply_apply] using h₂ hne
    · have hm : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      rw [← Measure.map_map he hχ]
      refine (Measure.map_mono hdom he).trans_eq ?_
      unfold ρ
      rw [Measure.map_smul, hm.restrict_map, Set.preimage_image_eq _ e.injective]
      exact he.aemeasurable

end DifferentialGeometry.PDE.RicciFlow
end
