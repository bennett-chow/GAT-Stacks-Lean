/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorSupportedH1Localization
import RicciFlow.Analysis.Sobolev.VectorH1WeightContinuity
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

/-! # Continuous local native H1 weights and Bochner action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Compactly supported time weights have one continuous native local H1 family
and a unique Bochner L2 action with the same actual spatial values. -/
def nativeLocalizedVectorWeightTimeContract
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (φ : ℝ × M → ℝ) {T : ℝ} (hT : 0 < T) : Prop :=
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let q := g.restrictOpen U
  let pt := projIcc 0 T hT.le
  let R := (exists_unique_native_vector_open_L2_restriction g U).choose
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (fun x => φ (t, x)),
    ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |φ (t, x)| ≤ A,
    ∃ hb : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (g.inner x (gradFun g (fun y => φ (t, y)) x)
        (gradFun g (fun y => φ (t, y)) x)) ≤ B,
    let W := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul g (fun x => φ (t, x)) (hs t) A B hA hB (ha t) (hb t)
    let N := Real.sqrt (2 * (A ^ 2 + B ^ 2))
    ∃! L : C(Icc (0 : ℝ) T, TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl q 1 0),
      (∀ t a, vectorOpenH1Isometry g U (L t a) = W t a) ∧
      (∀ t a, TensorH1ComplToTensorL2 q 1 0 (L t a) =
        R (vectorL2Mul g (fun x => φ (t, x)) (hs t) A hA (ha t)
          (TensorH1ComplToTensorL2 g 1 0 a))) ∧
      (∀ t a, ‖L t a‖ = ‖W t a‖) ∧ (∀ t, ‖L t‖ ≤ N) ∧
      ∀ Y : timeL2 (TensorH1Compl g 1 0) T,
        ∃! Z : timeL2 (TensorH1Compl q 1 0) T,
          (Z =ᵐ[timeMeasure T] fun r => L (pt r) (Y r)) ∧ ‖Z‖ ≤ N * ‖Y‖

/-- Common compact support produces the actual continuous local H1 and Bochner action. -/
theorem exists_native_localized_vector_weight_time
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {J : Set ℝ} (hJ : IsOpen J) (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ (U : Set M))
    (hsupp : ∀ t ∈ J, tsupport (fun x => φ (t, x)) ⊆ K)
    {T : ℝ} (hT : 0 < T) (hTJ : Icc (0 : ℝ) T ⊆ J) :
    nativeLocalizedVectorWeightTimeContract g U φ hT := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  obtain ⟨A, B, hA, hB, hs, ha, hb, hW, hWbound, _hcore, _hforget⟩ :=
    exists_vectorH1Weight_continuous g hJ hφ hK hsupp hTJ
  let W := fun t : Icc (0 : ℝ) T =>
    vectorH1Mul g (fun x => φ (t, x)) (hs t) A B hA hB (ha t) (hb t)
  let N := Real.sqrt (2 * (A ^ 2 + B ^ 2))
  let E₁ := vectorOpenH1Isometry g U
  let R₁ := E₁.toContinuousLinearMap.adjoint
  have hleft (u : TensorH1Compl (g.restrictOpen U) 1 0) : R₁ (E₁ u) = u := by
    apply ext_inner_right ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact E₁.inner_map_map u z
  let L : C(Icc (0 : ℝ) T, TensorH1Compl g 1 0 →L[ℝ]
      TensorH1Compl (g.restrictOpen U) 1 0) :=
    ⟨fun t => R₁.comp (W t), hW.const_clm_comp R₁⟩
  have hsp (t : Icc (0 : ℝ) T) : tsupport (fun x => φ (t, x)) ⊆ (U : Set M) :=
    (hsupp t (hTJ t.property)).trans hKU
  let loc := fun t : Icc (0 : ℝ) T =>
    (exists_unique_vectorH1_cutoff_localization g U (fun x => φ (t, x))
      (hs t) A B hA hB (ha t) (hb t) (hsp t)).choose
  have heq (t : Icc (0 : ℝ) T) : L t = loc t := by
    apply ContinuousLinearMap.ext
    intro a
    have he := (exists_unique_vectorH1_cutoff_localization g U (fun x => φ (t, x))
      (hs t) A B hA hB (ha t) (hb t) (hsp t)).choose_spec.1.1 a
    change E₁ (loc t a) = W t a at he
    change R₁ (W t a) = loc t a
    rw [← he, hleft]
  have hExt (t : Icc (0 : ℝ) T) (a : TensorH1Compl g 1 0) : E₁ (L t a) = W t a := by
    rw [heq]
    exact (exists_unique_vectorH1_cutoff_localization g U (fun x => φ (t, x))
      (hs t) A B hA hB (ha t) (hb t) (hsp t)).choose_spec.1.1 a
  have hNorm (t : Icc (0 : ℝ) T) (a : TensorH1Compl g 1 0) : ‖L t a‖ = ‖W t a‖ :=
    (E₁.norm_map _).symm.trans (congrArg norm (hExt t a))
  have hBound (t : Icc (0 : ℝ) T) : ‖L t‖ ≤ N := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro a
    rw [hNorm]
    exact (W t).le_of_opNorm_le (hWbound t) a
  unfold nativeLocalizedVectorWeightTimeContract
  refine ⟨A, B, hA, hB, hs, ha, hb, L, ⟨hExt, ?_, hNorm, hBound, ?_⟩, ?_⟩
  · intro t a
    rw [heq]
    exact (exists_unique_vectorH1_cutoff_localization g U (fun x => φ (t, x))
      (hs t) A B hA hB (ha t) (hb t) (hsp t)).choose_spec.1.2.1 a
  · intro Y
    let pt := projIcc 0 T hT.le
    let f := fun r => L (pt r) (Y r)
    have hm : AEStronglyMeasurable f (timeMeasure T) := by
      apply TimeSobolev.AEStronglyMeasurable.clm_apply_of_apply_aestronglyMeasurable
        (fun r => L (pt r)) _ Y (Lp.aestronglyMeasurable Y)
      intro a
      have hc : Continuous (fun r => L (pt r) a) := by
        have hp : Continuous pt := continuous_projIcc (h := hT.le)
        exact (ContinuousLinearMap.apply ℝ _ a).continuous.comp (L.continuous.comp hp)
      exact hc.aestronglyMeasurable
    have hbnd (r : ℝ) : ‖f r‖ ≤ N * ‖Y r‖ := (L (pt r)).le_of_opNorm_le (hBound _) _
    have hmem : MemLp f 2 (timeMeasure T) :=
      (Lp.memLp Y).of_le_mul hm (Eventually.of_forall hbnd)
    refine ⟨hmem.toLp f, ⟨hmem.coeFn_toLp, ?_⟩, ?_⟩
    · apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hmem.coeFn_toLp] with r hr
      rw [hr]
      exact hbnd r
    · intro Z hZ
      exact Lp.ext (hZ.1.trans hmem.coeFn_toLp.symm)
  · intro L' hL'
    apply ContinuousMap.ext
    intro t
    apply ContinuousLinearMap.ext
    intro a
    exact E₁.injective ((hL'.1 t a).trans (hExt t a).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
