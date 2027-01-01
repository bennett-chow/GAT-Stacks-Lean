/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalInverseMassContractionSources
import RicciFlow.Analysis.Sobolev.InverseMassGeneratorForcing
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorSpacetimeEquation

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace MovingForcingConsumers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open private canonicalContractionApplication from OriginalInverseMassContractionSources

/-- Actual generator forcing for canonical cutoff realizations, uniformly in the source. -/
private def canonicalGeneratorForcingApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∀ (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT)
      (X : compactlySupportedSmoothTangentSections (I := I) (M := V.val))
      (Γ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val)),
      (∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) qV x (X.val x)) →
      (∀ t x, (A t).val x = -vectorReconstructionAt x
        (Geometry.Connection.rawTensorConnLap (g t) 1 0
          (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x) +
        ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x) →
      movingVectorFirstOrderForcingContract.{0, _, _, _} qV g Γ A
        F.metricBound F.connectionBound ∧
      ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ), HasCompactSupport χ →
        tsupport χ ⊆ (V.val : Set M) →
        ∃ (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, |χ x| ≤ B) (M₀ : ℝ), 0 ≤ M₀ ∧
          (∀ Z : Test, ∃ Y : timeL2 (TensorH1Compl qV 1 0) T,
            ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
              fun r => vectorL2Mul qV (fun x : V.val => χ x)
                (hχ.comp contMDiff_subtype_val) B hB (fun x => hb x)
                  (hc.choose V Z (pt r))) ∧ ‖Y‖ ^ 2 ≤ M₀) ∧
          ∃ N : ℝ, 0 ≤ N ∧ ∀ Y : timeL2 (TensorH1Compl qV 1 0) T, ‖Y‖ ^ 2 ≤ M₀ →
            MemLp (fun r => vectorMetricFamilyFirstOrderForcing qV g Γ A
              F.metricBound F.connectionBound (pr r) (Y r)) 2 (timeMeasure T) ∧
            ∃! G : Lp ℝ 2 ((timeMeasure T).prod (riemannianVolumeMeasure I V.val qV)),
              (∀ᵐ r ∂timeMeasure T,
                ((fun x => G (r, x)) =ᵐ[riemannianVolumeMeasure I V.val qV]
                  vectorMetricFamilyFirstOrderForcing qV g Γ A
                    F.metricBound F.connectionBound (pr r) (Y r)) ∧
                ((fun x => G (r, x)) =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))]
                  (compact_vector_first_order_forcing (g (pr r)) (Γ (pr r))
                    (A (pr r))).choose_spec.2.choose
                      (vectorH1MetricEquiv qV (g (pr r))
                        (F.metricBound (pr r) (pr r).property)
                        (F.connectionBound (pr r) (pr r).property) (Y r)))) ∧
              (∫ p, G p ^ 2 ∂(timeMeasure T).prod (riemannianVolumeMeasure I V.val qV)) ≤ N

set_option maxHeartbeats 1200000 in
-- Retained completed default whnf exhaustion in the original canonical application.
private theorem generator_forcing_on_canonical_row {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) :
    canonicalGeneratorForcingApplication S k hT ht := by
  unfold canonicalGeneratorForcingApplication
  intro q O _σO Test hc pt pr V qV g F X Γ A hΓ hA
  have hJD : Icc (c - T) c ⊆ D.regular := by
    intro t ht
    have hm : c - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using hreg (c - t) hm
  have hforce := inverse_mass_generator_forcing.{0, _, _, _} qV g D
    (isSolutionOn_restrictOpen S hS V.val).smoothMetric X Γ A hΓ hA
    (Icc (c - T) c) isCompact_Icc hJD _ _ F.metricBound F.connectionBound
  refine ⟨hforce, ?_⟩
  intro χ hχ hχc hχs
  have hlocal := (hw V).choose_spec.choose_spec.2 χ hχ hχc hχs
  let B := hlocal.choose
  have hB := hlocal.choose_spec.choose
  have hb := hlocal.choose_spec.choose_spec.choose
  let M₀ := hlocal.choose_spec.choose_spec.choose_spec.choose
  have hM₀ := hlocal.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hY := hlocal.choose_spec.choose_spec.choose_spec.choose_spec.2
  obtain ⟨L, _hL, _hLb, htime⟩ := hforce.2.2
  have hm : Measurable pr :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).subtype_mk
      _).measurable
  refine ⟨B, hB, hb, M₀, hM₀, ?_, L ^ 2 * M₀, mul_nonneg (sq_nonneg _) hM₀, ?_⟩
  · intro Z
    exact ⟨(hY Z).choose, (hY Z).choose_spec.1.1, (hY Z).choose_spec.1.2.1⟩
  · intro Y hYn
    obtain ⟨hRY, G, hG, _⟩ := htime (timeMeasure T) pr hm Y (Lp.memLp Y)
    have hi : (∫ r, ‖Y r‖ ^ 2 ∂timeMeasure T) = ‖Y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    refine ⟨hRY, G, ⟨hG.2.1, ?_⟩, ?_⟩
    · exact hG.2.2.2.trans (by rw [hi]; exact mul_le_mul_of_nonneg_left hYn (sq_nonneg _))
    · intro G' hG'
      let : SigmaFinite (riemannianVolumeMeasure I V.val qV) :=
        riemannianVolumeMeasure_sigmaFinite qV
      apply Lp.ext_curry
      filter_upwards [hG'.1, hG.2.1] with r hr hrG
      exact hr.1.trans hrG.1.symm

theorem original_unit_sources_inverse_mass_generator_forcing {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)) →
    (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1 →
    ∃ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      ∃ hw : nativeCanonicalVectorWeakEquationContract S k hT ht,
        nativeCanonicalVectorSpacetimeEquationContract S k hT ht hw ∧
        canonicalContractionApplication S k hT ht ∧
        canonicalGeneratorForcingApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_inverse_mass_contraction S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc⟩ := hp
  exact ⟨ht, hw, he, hc, generator_forcing_on_canonical_row S hS k hT hreg ht hw⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_inverse_mass_generator_forcing))
end MovingForcingConsumers
