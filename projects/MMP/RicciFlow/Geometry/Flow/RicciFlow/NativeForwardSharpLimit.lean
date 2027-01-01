/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpBudget
import RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness
import RicciFlow.Analysis.Sobolev.NativeSourceOpenExtension
import RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination
import RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

/-! # Weak terminal limits tested by the original measurable fields -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- A single weak subsequence before testing and the exact local-to-global pairing. -/
def nativeForwardSharpLimitContract (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (O : ℕ → TopologicalSpace.Opens M) : Prop :=
  let : ∀ n, SigmaCompactSpace (O n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (O n).isOpen)
  let ν := riemannianVolumeMeasure I M q
  let qn := fun n => q.restrictOpen (O n)
  let μ := fun n => riemannianVolumeMeasure I (O n) (qn n)
  let J := fun n => (exists_unique_native_vector_open_extension q (O n)).choose
  let φ := fun n (x : O n) => Real.sqrt (k (x : M))
  (∃ w : Lp ℝ 2 ν, w =ᵐ[ν] (fun x => Real.sqrt (k x))) ∧
  ∀ w : Lp ℝ 2 ν, (w =ᵐ[ν] (fun x => Real.sqrt (k x))) →
    ∃ b : ∀ n, Lp ℝ 2 (μ n), (∀ n, b n =ᵐ[μ n] fun x : O n => k (x : M)) ∧
    ∀ (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
      (hφ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (φ n)) (ha : ∀ n x, |φ n x| ≤ B n)
      (v : ∀ n, TensorL2 1 0 (qn n)) (C : ℝ),
      let f := fun n => J n (vectorL2Mul (qn n) (φ n) (hφ n) (B n) (hB n) (ha n) (v n))
      (∀ᶠ n in atTop, ‖f n‖ ^ 2 ≤ C) →
      ∃ Y : TensorL2 1 0 q, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ‖Y‖ ^ 2 ≤ C ∧
        (∀ L : TensorL2 1 0 q →L[ℝ] ℝ, Tendsto (fun n => L (f (σ n))) atTop (𝓝 (L Y))) ∧
        ∀ (Z : ∀ x : M, TangentSpace I x)
          (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
            (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
          (hu : ∀ᵐ x ∂ν, q.inner x (Z x) (Z x) ≤ 1),
          let W := (exists_unique_native_weighted_source_map q Z hZ hu).choose
          let a := fun n => (exists_unique_native_source_open_extension q (O n)
            Z hZ hu).choose_spec.1.2.choose (b n)
          (∀ n, ⟪W w, f n⟫_ℝ = ⟪a n, v n⟫_ℝ) ∧
          ∀ p, Tendsto (fun n => ⟪a n, v n⟫_ℝ) atTop (𝓝 p) → ⟪W w, Y⟫_ℝ = p

open private hilbert_weak_subsequence from
  RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness in
private lemma extract_weak {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (f : ℕ → V) (C : ℝ) (h : ∀ᶠ n in atTop, ‖f n‖ ^ 2 ≤ C) :
    ∃ y : V, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ‖y‖ ^ 2 ≤ C ∧
      ∀ L : V →L[ℝ] ℝ, Tendsto (fun n => L (f (σ n))) atTop (𝓝 (L y)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hc := (sq_nonneg _).trans (hN N le_rfl)
  let R : ℝ≥0 := ⟨Real.sqrt C, Real.sqrt_nonneg _⟩
  have hr : (R : ℝ) ^ 2 = C := Real.sq_sqrt hc
  have hb (n : ℕ) : ‖f (n + N)‖ ≤ (R : ℝ) :=
    Real.le_sqrt_of_sq_le (hN _ (Nat.le_add_left _ _))
  obtain ⟨y, σ, hm, hy, hl⟩ := hilbert_weak_subsequence (fun n => f (n + N)) R hb
  exact ⟨y, fun n => σ n + N, fun _ _ hij => Nat.add_lt_add_right (hm hij) _,
    (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans_eq hr, hl⟩

omit [I.Boundaryless] in
private lemma sqrt_weight (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < k x) (hi : Integrable k (riemannianVolumeMeasure I M q)) :
    let ν := riemannianVolumeMeasure I M q
    ∃ w : Lp ℝ 2 ν, w =ᵐ[ν] (fun x => Real.sqrt (k x)) := by
  intro ν
  have hm : MemLp (fun x => Real.sqrt (k x)) 2 ν := by
    apply (memLp_two_iff_integrable_sq k.contMDiff.continuous.sqrt.aestronglyMeasurable).2
    simpa only [Real.sq_sqrt (hp _).le] using hi
  exact ⟨hm.toLp _, hm.coeFn_toLp⟩

open private ae_open from RicciFlow.Analysis.Sobolev.NativeSourceOpenExtension in
private lemma source_pair_core (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < k x)
    (w : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hw : w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k x)))
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (b : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
    (hb : b =ᵐ[riemannianVolumeMeasure I U (q.restrictOpen U)] fun x : U => k (x : M))
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1) :
    let W := (exists_unique_native_weighted_source_map q Z hZ hu).choose
    let a := (exists_unique_native_source_open_extension q U Z hZ hu).choose_spec.1.2.choose b
    let J := (exists_unique_native_vector_open_extension q U).choose
    let φ := fun x : U => Real.sqrt (k (x : M))
    ∀ (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
      (X : compactlySupportedSmoothTangentSections (I := I) (M := U)),
      ⟪W w, J (compactVectorToL2 (q.restrictOpen U) (compactTangentMul φ hφ X))⟫_ℝ =
        ⟪a, compactVectorToL2 (q.restrictOpen U) X⟫_ℝ := by
  classical
  intro W a J φ hφ X
  have hW := (exists_unique_native_weighted_source_map q Z hZ hu).choose_spec.1.1
  have ha := (exists_unique_native_source_open_extension q U Z hZ
    hu).choose_spec.1.2.choose_spec.1.1.1 b X
  obtain ⟨Y, hY, hJY⟩ := (exists_unique_native_vector_open_extension q U).choose_spec.1.1
    (compactTangentMul φ hφ X)
  let F := fun x => w x * q.inner x (Z x) (Y.val x)
  have hi : Integrable F ((riemannianVolumeMeasure I M q).restrict U) := (hW w Y).1.restrict
  have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M q, x ∉ U → F x = 0 := by
    filter_upwards [] with x hx
    simp only [F, hY x, extendOpenTangentField, dite_eq_right hx, map_zero, mul_zero]
  refine (congrArg (fun y => ⟪W w, y⟫_ℝ) hJY).trans ((hW w Y).2.trans (Eq.trans ?_ ha.2.symm))
  change (∫ x, F x ∂riemannianVolumeMeasure I M q) = _
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen q U]
  rw [← map_riemannianVolumeMeasure_restrictOpen q U] at hi
  rw [integral_map continuous_subtype_val.measurable.aemeasurable hi.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_open q U _ hw, hb] with x hx hbx
  dsimp only [F]
  rw [hx, hbx, hY (x : M), extendOpenTangentField_apply, mfderiv_subtype_val_apply]
  let z : TangentSpace I x := Z (x : M)
  let A := (q.restrictOpen U).inner x z
  change φ x * A (φ x • X.val x) = k x * A (X.val x)
  rw [map_smul, smul_eq_mul, ← mul_assoc, ← sq]
  rw [show φ x ^ 2 = k x from Real.sq_sqrt (hp x).le]

open private precompact_scalar_l2 from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination in
/-- The weak limit pairs with the ambient square-root source by the original local limits. -/
theorem native_forward_sharp_limit (q : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < k x) (hi : Integrable k (riemannianVolumeMeasure I M q))
    (O : ℕ → TopologicalSpace.Opens M) (hO : ∀ n, IsCompact (closure (O n : Set M))) :
    nativeForwardSharpLimitContract q k O := by
  unfold nativeForwardSharpLimitContract
  intro i ν qn μ J φ
  refine ⟨sqrt_weight q k hp hi, ?_⟩
  intro w hw
  have aux (n : ℕ) := precompact_scalar_l2 q k (hO n) (O n) subset_closure
  choose b hb using aux
  refine ⟨b, hb, ?_⟩
  intro B hB hφ ha v C f h
  obtain ⟨Y, σ, hm, hy, hl⟩ := extract_weak f C h
  refine ⟨Y, σ, hm, hy, hl, ?_⟩
  intro Z hZ hu W a
  have he (n : ℕ) : ⟪W w, f n⟫_ℝ = ⟪a n, v n⟫_ℝ := by
    let Dg := vectorL2Mul (qn n) (φ n) (hφ n) (B n) (hB n) (ha n)
    change ⟪W w, J n (Dg (v n))⟫_ℝ = _
    refine (denseRange_compactTangentTensorL2 (qn n)).induction_on (v n)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro X
    change ⟪W w, J n (Dg (compactVectorToL2 (qn n) X))⟫_ℝ = _
    rw [show Dg (compactVectorToL2 (qn n) X) = _ from
      vectorL2Mul_core (qn n) (φ n) (hφ n) (B n) (hB n) (ha n) X]
    exact source_pair_core q k hp w hw (O n) (b n) (hb n) Z hZ hu (hφ n) X
  refine ⟨he, ?_⟩
  intro p hlim
  have ht : Tendsto (fun n => ⟪W w, f n⟫_ℝ) atTop (𝓝 p) :=
    hlim.congr' (Eventually.of_forall fun n => (he n).symm)
  exact tendsto_nhds_unique (hl (innerSL ℝ (W w))) (ht.comp hm.tendsto_atTop)

end DifferentialGeometry.PDE.RicciFlow
end
