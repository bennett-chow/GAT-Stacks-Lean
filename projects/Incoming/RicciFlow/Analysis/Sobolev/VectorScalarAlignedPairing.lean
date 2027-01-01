/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorScalarVolumeRealization
import RicciFlow.Analysis.Sobolev.VectorCovectorMetricDuality

/-! # Scalar-curvature-weighted alignment on the original vector completion -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩
section Helpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)
open ScalarComparison in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_flat (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricSharp g x (g.inner x v).toLinearMap = v := by
  apply (metricFlatMap g x).injective
  exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) v)

open ScalarComparison in
private theorem flat_norm_ae (g : SmoothRiemannianMetric I M)
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g) (X : Core (I := I) (M := M))
    (α : compactForms (I := I) (M := M) 1)
    (hα : asCovector α.val = metricFlat g X.val)
    (hF : F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    physicalNorm g (F (compactTangentTensorEquiv g X)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (X.val x) (X.val x))) := by
  rw [hF, physicalNorm_oneL2]
  apply (coreNormL2_ae g α).trans
  filter_upwards with x
  change Real.sqrt (covectorPair g x (asCovector α.val x) (asCovector α.val x)) = _
  rw [hα]
  change Real.sqrt (g.inner x (X.val x) (metricSharp g x (g.inner x (X.val x)).toLinearMap)) = _
  rw [sharp_flat]


open ScalarComparison in
private lemma physical_duality (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → ScalarL2 g) (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g)
    (hF : ∀ X : Core (I := I) (M := M),
      ∃ α : compactForms (I := I) (M := M) 1,
        asCovector α.val = metricFlat g X.val ∧
        F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    ∀ u, N u = physicalNorm g (F u) := by
  have he : N = (physicalNorm g) ∘ F := by
    apply (denseRange_compactTangentTensorL2 g).equalizer hN.continuous
      ((physicalNorm_lipschitz g).continuous.comp F.continuous)
    funext X
    obtain ⟨α, hα, hc⟩ := hF X
    have hn := hNc (compactTangentTensorEquiv g X)
    simp only [compactTangentTensorEquiv_apply] at hn
    erw [reconstructVectorField_vectorCoreToTensor] at hn
    exact Lp.ext (hn.trans (flat_norm_ae g F X α hα hc).symm)
  exact fun u => congrFun he u


omit [I.Boundaryless] in
private lemma weighted_product (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K)
    (a b : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => metricScalarAt g x * (a x * b x))
      (riemannianVolumeMeasure I M g) := by
  have hi : Integrable (fun x => a x * b x) (riemannianVolumeMeasure I M g) :=
    (Lp.memLp a).integrable_mul (Lp.memLp b)
  exact hi.bdd_mul (metricScalar_smooth g).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hS x)

end Helpers

/-- Integrated native alignment determines the literal scalar-curvature-weighted cross form. -/
theorem vectorL2ScalarForm_aligned_pairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (u w : TensorL2 1 0 g) (b : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hNb : N w = b) (halign : ⟪u, w⟫_ℝ = ⟪N u, b⟫_ℝ) :
    Integrable (fun x => metricScalarAt g x * (N u x * b x))
      (riemannianVolumeMeasure I M g) ∧
    vectorL2ScalarForm g hS u w =
      ∫ x, metricScalarAt g x * (N u x * b x) ∂riemannianVolumeMeasure I M g := by
  have hi := weighted_product g hS (N u) b
  refine ⟨hi, ?_⟩
  obtain ⟨F, _F₁, hFcore, _hcomm, _hgrad⟩ := exists_vector_covector_metric_duality g
  have hF (X : Core (I := I) (M := M)) :
      ∃ α : compactForms (I := I) (M := M) 1,
        asCovector α.val = metricFlat g X.val ∧
        F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α := by
    obtain ⟨α, hα, h₀, _⟩ := hFcore X
    exact ⟨α, hα, h₀⟩
  have hdual := physical_duality g N hN hcore F hF
  cases isEmpty_or_nonempty M with
  | inl he =>
      let := he
      have hw0 : F w = 0 := by
        apply norm_eq_zero.mp
        rw [← physicalNorm_norm g (F w)]
        have hz : physicalNorm g (F w) = 0 :=
          Lp.ext (Eventually.of_forall fun x => isEmptyElim x)
        rw [hz, norm_zero]
      have hw : w = 0 := F.injective (by simpa only [map_zero] using hw0)
      rw [hw, map_zero]
      exact (integral_eq_zero_of_ae (Eventually.of_forall fun x => isEmptyElim x)).symm
  | inr he =>
      let := he
      obtain ⟨c, hc⟩ := exists_frame_centers (I := I) (M := M)
      let A := covectorCoordinates g c hc
      let μ := riemannianVolumeMeasure I M g
      have hn (v : TensorL2 1 0 g) : ∀ᵐ x ∂μ, ‖A (F v) x‖ = N v x := by
        rw [hdual]
        exact covectorCoordinates_physicalNorm g c hc (F v)
      have hwb : ∀ᵐ x ∂μ, ‖A (F w) x‖ = b x := by rw [← hNb]; exact hn w
      let d := fun x => N u x * b x - ⟪A (F u) x, A (F w) x⟫_ℝ
      have hip : Integrable (fun x => N u x * b x) μ :=
        (Lp.memLp (N u)).integrable_mul (Lp.memLp b)
      have hid : Integrable d μ := hip.sub (L2.integrable_inner (𝕜 := ℝ) (A (F u)) (A (F w)))
      have hd : 0 ≤ᵐ[μ] d := by
        filter_upwards [hn u, hwb] with x hux hwx
        have h := real_inner_le_norm (A (F u) x) (A (F w) x)
        rw [hux, hwx] at h
        exact sub_nonneg.mpr h
      have hz : (∫ x, d x ∂μ) = 0 := by
        rw [show (∫ x, d x ∂μ) = (∫ x, N u x * b x ∂μ) -
          ∫ x, ⟪A (F u) x, A (F w) x⟫_ℝ ∂μ from
          integral_sub hip (L2.integrable_inner (𝕜 := ℝ) (A (F u)) (A (F w)))]
        have hs : (∫ x, N u x * b x ∂μ) = ⟪N u, b⟫_ℝ := by
          rw [L2.inner_def]
          simp only [Real.inner_apply, mul_comm, μ]
        rw [hs, ← L2.inner_def, covectorCoordinates_inner g c hc, F.inner_map_map,
          halign, sub_self]
      have heq := (integral_eq_zero_iff_of_nonneg_ae hd hid).mp hz
      have hsum : ∀ᵐ x ∂μ, (N (u + w) x) ^ 2 =
          (N u x) ^ 2 + 2 * (N u x * b x) + (N w x) ^ 2 := by
        have hcoeff : A (F (u + w)) = A (F u) + A (F w) := by rw [map_add, map_add]
        have hcoe := Lp.coeFn_add (A (F u)) (A (F w))
        rw [← hcoeff] at hcoe
        filter_upwards [heq, hn u, hn w, hn (u + w), hcoe] with x hx hu hw huw ha
        change N u x * b x - ⟪A (F u) x, A (F w) x⟫_ℝ = 0 at hx
        have hadd := norm_add_sq_real (A (F u) x) (A (F w) x)
        rw [← Pi.add_apply, ← ha, huw, hu, hw] at hadd
        nlinarith only [hx, hadd]
      have hdiag (v : TensorL2 1 0 g) :=
        vectorL2ScalarForm_eq_integral_physical_norm g hS N hN hcore v
      have hint : (∫ x, metricScalarAt g x * (N (u + w) x) ^ 2 ∂μ) =
          (∫ x, metricScalarAt g x * (N u x) ^ 2 ∂μ) +
          2 * (∫ x, metricScalarAt g x * (N u x * b x) ∂μ) +
          ∫ x, metricScalarAt g x * (N w x) ^ 2 ∂μ := by
        have he : (fun x => metricScalarAt g x * (N (u + w) x) ^ 2) =ᵐ[μ]
            (fun x => (metricScalarAt g x * (N u x) ^ 2 +
              2 * (metricScalarAt g x * (N u x * b x))) +
              metricScalarAt g x * (N w x) ^ 2) := by
          filter_upwards [hsum] with x hx
          rw [hx]
          ring
        have hs := integral_add ((hdiag u).1.add (hi.const_mul 2)) (hdiag w).1
        simp only [Pi.add_apply] at hs
        rw [integral_congr_ae he, hs,
          integral_add (hdiag u).1 (hi.const_mul 2), integral_const_mul]
      rw [← (hdiag (u + w)).2, ← (hdiag u).2, ← (hdiag w).2] at hint
      simp only [map_add, add_apply] at hint
      rw [vectorL2ScalarForm_symm g hS w u] at hint
      linarith only [hint]

/-- The original weighted vector/scalar cross terms cancel to the positive-excess square. -/
theorem vectorL2ScalarForm_positive_excess_cancellation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (u w : TensorL2 1 0 g) (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hNb : N w = Lp.posPart (N u - k))
    (halign : ⟪u, w⟫_ℝ = ⟪N u, Lp.posPart (N u - k)⟫_ℝ) :
    Integrable (fun x => metricScalarAt g x * (k x * Lp.posPart (N u - k) x))
      (riemannianVolumeMeasure I M g) ∧
    vectorL2ScalarForm g hS u w -
      (∫ x, metricScalarAt g x * (k x * Lp.posPart (N u - k) x)
        ∂riemannianVolumeMeasure I M g) = vectorL2ScalarForm g hS w w := by
  let b := Lp.posPart (N u - k)
  have hk := weighted_product g hS k b
  obtain ⟨hi, he⟩ := vectorL2ScalarForm_aligned_pairing g hS N hN hcore u w b hNb halign
  obtain ⟨hw, hew⟩ := vectorL2ScalarForm_eq_integral_physical_norm g hS N hN hcore w
  refine ⟨hk, ?_⟩
  rw [he, hew, ← integral_sub hi hk]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart (N u - k), Lp.coeFn_sub (N u) k] with x hp hs
  have hb : b x = max (N u x - k x) 0 := by simpa only [b, hs, Pi.sub_apply] using hp
  rw [hNb]
  change metricScalarAt g x * (N u x * b x) - metricScalarAt g x * (k x * b x) =
    metricScalarAt g x * (b x) ^ 2
  rw [hb]
  rcases le_total (N u x - k x) 0 with h | h
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left h]
    ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
