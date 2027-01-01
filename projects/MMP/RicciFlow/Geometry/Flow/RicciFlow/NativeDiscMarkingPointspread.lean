/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurve

/-! # The completed dual gap and the two physical first moments -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

/-- Concentration at the marked physical point, with the actual moving distance.
The lag tends to zero after the measure at each point has been constructed. -/
def nativeDiscPointSpread {Y N : Type*} [MeasurableSpace Y]
    (q : Y → N) (d : ℝ → Y → Y → ℝ) (ν : ℝ → N → Measure Y) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] T, ∀ x : Y, (∫ z, d s z x ∂ν s (q x)) ≤ ε

/-- The dual tests live on the completion. The controlling moments use the
original measures. No regularity or common density cap on the measures. -/
def nativeDiscMarkingPointspreadContract : Prop :=
  (∀ {U : Type*} [PseudoMetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (μ ν : Measure U) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x y : U),
    |nativeDiscCompletedGap μ ν - dist x y| ≤
      (∫ z, dist z x ∂μ) + ∫ z, dist z y ∂ν) ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {N : Type*} [TopologicalSpace N] [T2Space N] (e : Y ≃ₜ N)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (ν : ℝ → N → Measure Y) (T : ℝ),
    let d := fun t x y => (riemannianEDistOf (g t) x y).toReal
    (∀ᶠ s in 𝓝[<] T, ∀ a, IsProbabilityMeasure (ν s a)) →
    nativeDiscPointSpread e d ν T →
    TendstoUniformly (fun s (p : Y × Y) => d s p.1 p.2)
      (fun p => (riemannianEDistOf h p.1 p.2).toReal) (𝓝[<] T) →
    let G := fun s y z =>
      let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
      nativeDiscCompletedGap (ν s y) (ν s z)
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    nativeDiscMarkedLimit (fun y : Y => (y : Completion Y)) e T G

private lemma spread_gap {U : Type*} [PseudoMetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] (μ ν : Measure U)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x y : U) :
    |nativeDiscCompletedGap μ ν - dist x y| ≤
      (∫ z, dist z x ∂μ) + ∫ z, dist z y ∂ν := by
  let C := Completion U
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  let j : U → C := fun z => z
  have hj : Isometry j := Completion.coe_isometry
  let A := fun (p : Measure U) (f : C → ℝ) => ∫ z, f z ∂p.map j
  let M := fun (p : Measure U) (a : U) => ∫ z, dist z a ∂p
  have he (p : Measure U) [IsProbabilityMeasure p] (a : U) (f : C → ℝ)
      (hf : LipschitzWith 1 f) : dist (A p f) (f (j a)) ≤ M p a := by
    have hi : Integrable (fun z => f (j z)) p := (hf.continuous.comp hj.continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hd : Continuous (fun z => dist z a) := continuous_id.dist continuous_const
    have hb : ∫ z, f (j z) - f (j a) ∂p = A p f - f (j a) := by
      unfold A
      rw [integral_map hj.continuous.measurable.aemeasurable hf.continuous.aestronglyMeasurable,
        integral_sub hi (integrable_const _), integral_const]
      simp
    rw [Real.dist_eq, ← hb, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (hi.sub (integrable_const (f (j a)))).norm
      (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_)
    intro z
    change ‖f (j z) - f (j a)‖ ≤ dist z a
    rw [← dist_eq_norm]
    simpa only [NNReal.coe_one, one_mul, hj.dist_eq] using hf.dist_le_mul (j z) (j a)
  let S := {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧ |A μ f - A ν f| = r}
  have hb (r : ℝ) (hr : r ∈ S) : r ≤ dist x y + (M μ x + M ν y) := by
    obtain ⟨f, hf, rfl⟩ := hr
    have hdist : dist (f (j x)) (f (j y)) ≤ dist x y := by
      simpa only [NNReal.coe_one, one_mul, hj.dist_eq] using hf.dist_le_mul (j x) (j y)
    rw [← Real.dist_eq]
    have hν := he ν y f hf
    rw [dist_comm] at hν
    linarith only [he μ x f hf, hν, hdist, dist_triangle (A μ f) (f (j x)) (A ν f),
      dist_triangle (f (j x)) (f (j y)) (A ν f)]
  let f : C → ℝ := fun z => dist z (j y)
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_dist_sub_le v w (j y)
  have hm : dist (A μ f) (A ν f) ∈ S := ⟨f, hf, (Real.dist_eq _ _).symm⟩
  have hlow := le_csSup (show BddAbove S from ⟨_, fun r hr => hb r hr⟩) hm
  have heq : dist (f (j x)) (f (j y)) = dist x y := by
    simp [f, hj.dist_eq, abs_of_nonneg dist_nonneg]
  have hμ := he μ x f hf
  rw [dist_comm] at hμ
  change |sSup S - dist x y| ≤ M μ x + M ν y
  rw [abs_le]
  constructor
  · linarith only [heq, hlow, hμ, he ν y f hf, dist_triangle (f (j x)) (A μ f) (f (j y)),
      dist_triangle (A μ f) (A ν f) (f (j y))]
  · exact sub_le_iff_le_add'.mpr (csSup_le ⟨_, hm⟩ fun r hr => hb r hr)

private lemma spread_mark {Y N : Type*} [PseudoMetricSpace Y] [T2Space Y] [CompactSpace Y]
    [TopologicalSpace N] (e : Y ≃ₜ N) (G : ℝ → N → N → ℝ) (T : ℝ)
    (h : TendstoUniformly (fun s (p : Y × Y) => G s (e p.1) (e p.2))
      (fun p => dist p.1 p.2) (𝓝[<] T)) :
    nativeDiscMarkedLimit (fun y : Y => (y : Completion Y)) e T G := by
  let j : Y → Completion Y := fun y => y
  have hj : Isometry j := Completion.coe_isometry
  have hd : DenseRange j := Completion.denseRange_coe
  have hs : Function.Surjective j := by
    intro z
    have hz := hd z
    rwa [(isCompact_range hj.continuous).isClosed.closure_eq] at hz
  let i : Y ≃ᵢ Completion Y :=
    ⟨Equiv.ofBijective j ⟨Completion.coe_injective Y, hs⟩, hj⟩
  let m := i.symm.toHomeomorph.trans e
  have hm (y : Y) : m (j y) = e y := by
    change e (i.symm (i y)) = e y
    rw [i.symm_apply_apply]
  refine ⟨m, hm, ?_, ?_⟩
  · intro p hp he
    funext z
    obtain ⟨y, rfl⟩ := hs z
    exact (he y).trans (hm y).symm
  intro D
  have ht : TendstoUniformly (fun s (p : N × N) => G s p.1 p.2)
      (fun p => D p.1 p.2) (𝓝[<] T) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with t ht
    rintro ⟨y, z⟩
    change dist (dist (i (e.symm y)) (i (e.symm z))) (G t y z) < ε
    rw [i.dist_eq]
    simpa only [e.apply_symm_apply] using ht (e.symm y, e.symm z)
  refine ⟨ht, ?_⟩
  intro δ_in
  exact ⟨funext fun y => funext fun z => (ht.tendsto_at (y, z)).limUnder_eq.symm,
    fun Δ hΔ => funext fun y => funext fun z =>
      tendsto_nhds_unique (ht.tendsto_at (y, z)) (hΔ y z)⟩

/-- The same lag works at every pair, including for tests varying with the
measures. Identify the completion only after the uniform comparison. -/
theorem native_disc_marking_pointspread : nativeDiscMarkingPointspreadContract := by
  refine ⟨fun μ ν _ _ x y => spread_gap μ ν x y, ?_⟩
  intro F _ _ _ Y _ _ _ _ _ _ _ _ N _ _ e g h ν T d hp hs hd G
  have hgap (s : ℝ) (hprob : ∀ a, IsProbabilityMeasure (ν s a)) (x y : Y) :
      |G s (e x) (e y) - d s x y| ≤
        (∫ z, d s z x ∂ν s (e x)) + ∫ z, d s z y ∂ν s (e y) := by
    let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
    exact spread_gap (ν s (e x)) (ν s (e y)) x y
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  apply spread_mark e G T
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have h4 : 0 < ε / 4 := by positivity
  filter_upwards [hp, hs _ h4, Metric.tendstoUniformly_iff.mp hd _ h4] with t ht h₁ h₂
  rintro ⟨x, y⟩
  have h₃ := (hgap t ht x y).trans (add_le_add (h₁ x) (h₁ y))
  rw [← Real.dist_eq, dist_comm] at h₃
  exact (dist_triangle _ (d t x y) _).trans_lt
    ((add_lt_add_of_lt_of_le (h₂ (x, y)) h₃).trans_le (by linarith))

end DifferentialGeometry.PDE.RicciFlow
end
