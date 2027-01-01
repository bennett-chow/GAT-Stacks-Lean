/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorWeightedPairing
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm
import RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource
import RicciFlow.Geometry.Operator.CovectorL2Radial
import RicciFlow.Analysis.Sobolev.VectorCovectorMetricDuality
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators

/-! # Pointwise domination of actual native weighted vector sources -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_flat (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricSharp g x (g.inner x v).toLinearMap = v := by
  apply (metricFlatMap g x).injective
  exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) v)

private theorem flat_norm_ae (g : SmoothRiemannianMetric I M)
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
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

omit [I.Boundaryless] in
private lemma norm_core (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    N (compactTangentTensorEquiv g V) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (V.val x) (V.val x))) := by
  have he := congrArg Subtype.val ((compactTangentTensorEquiv g).symm_apply_apply V)
  change reconstructVectorField g (compactTangentTensorEquiv g V) = V.val at he
  simpa only [he] using hc (compactTangentTensorEquiv g V)

omit [I.Boundaryless] in
private lemma source_dual_bound (g : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (K : Lp ℝ 2 (riemannianVolumeMeasure I M g)) (hK : K =ᵐ[riemannianVolumeMeasure I M g] k)
    (Z : ∀ x : M, TangentSpace I x)
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1)
    (u : TensorL2 1 0 g)
    (hu : ∀ V : compactlySupportedSmoothTangentSections (I := I) (M := M),
      Integrable (fun x => k x * g.inner x (Z x) (V.val x))
        (riemannianVolumeMeasure I M g) ∧
      ⟪u, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
        ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) :
    ∀ v, ⟪u, v⟫_ℝ ≤ ⟪K, N v⟫_ℝ := by
  intro v
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_le (by fun_prop) (continuous_const.inner hN.continuous)) ?_
  intro V
  rw [(hu V).2, L2.inner_def]
  apply integral_mono_ae (hu V).1 (L2.integrable_inner (𝕜 := ℝ) K _)
  filter_upwards [hK, norm_core g N hc V, hunit] with x hkx hn hz
  rw [hkx, hn]
  have hz' : Real.sqrt (g.inner x (Z x) (Z x)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hz
  have hb := (le_abs_self (g.inner x (Z x) (V.val x))).trans
    (abs_inner_le_sqrt_mul_sqrt g x (Z x) (V.val x))
  have hh := mul_le_mul_of_nonneg_right hz' (Real.sqrt_nonneg
    (g.inner x (V.val x) (V.val x)))
  simpa only [Real.inner_apply, mul_comm, one_mul] using
    mul_le_mul_of_nonneg_left (hb.trans hh) (hpos x).le

private lemma radial_dual_domination (g : SmoothRiemannianMetric I M)
    (u : CovectorL2 g) (K : ScalarL2 g)
    (hK : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ K x)
    (hb : ∀ v : CovectorL2 g, ⟪u, v⟫_ℝ ≤ ⟪K, physicalNorm g v⟫_ℝ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, physicalNorm g u x ≤ K x := by
  let n := physicalNorm g u
  let b := Lp.posPart (n - K)
  have hp : ∀ᵐ x ∂riemannianVolumeMeasure I M g, b x = max (n x - K x) 0 := by
    filter_upwards [Lp.coeFn_posPart (n - K), Lp.coeFn_sub n K] with x hx hy
    exact hx.trans (congrArg (fun t : ℝ => max t 0) hy)
  have hbn : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b x ∧ b x ≤ n x := by
    filter_upwards [hp, hK, physicalNorm_nonneg g u] with x hx hk hn
    rw [hx]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ hk) hn⟩
  obtain ⟨W, ⟨_hW, hW⟩, _⟩ := exists_unique_continuous_aligned_map g
  let p := (⟨(u, b), hbn⟩ : {p : CovectorL2 g × ScalarL2 g //
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ p.2 x ∧ p.2 x ≤ physicalNorm g p.1 x})
  have ha := (hW p).1
  have hle := hb (W p)
  rw [ha.1, ha.2] at hle
  have hs : ⟪n - K, b⟫_ℝ = ⟪b, b⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp, Lp.coeFn_sub n K] with x hx hy
    rw [hy, hx]
    simp only [Real.inner_apply, Pi.sub_apply]
    rcases le_total (n x - K x) 0 with h | h
    · simp only [max_eq_right h, mul_zero]
    · rw [max_eq_left h]
  have hz : b = 0 := by
    apply real_inner_self_nonpos.mp
    rw [← hs, inner_sub_left]
    exact sub_nonpos.mpr hle
  filter_upwards [hp, Lp.coeFn_zero (E := ℝ) (p := (2 : ENNReal))
    (μ := riemannianVolumeMeasure I M g)] with x hx hzero
  rw [hz, hzero] at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx.symm)

private lemma source_domination (g : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (hk : Integrable k (riemannianVolumeMeasure I M g))
    (A : ℝ) (ha : ∀ x, |k x| ≤ A)
    (Z : ∀ x : M, TangentSpace I x)
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1)
    (u : TensorL2 1 0 g)
    (hu : ∀ V : compactlySupportedSmoothTangentSections (I := I) (M := M),
      Integrable (fun x => k x * g.inner x (Z x) (V.val x))
        (riemannianVolumeMeasure I M g) ∧
      ⟪u, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
        ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, N u x ≤ k x := by
  have hk2 : MemLp k 2 (riemannianVolumeMeasure I M g) := by
    apply (memLp_two_iff_integrable_sq k.contMDiff.continuous.aestronglyMeasurable).mpr
    simpa only [sq] using hk.bdd_mul k.contMDiff.continuous.aestronglyMeasurable
      (ae_of_all _ ha)
  let K := hk2.toLp k
  obtain ⟨F, _F1, hF, _, _⟩ := exists_vector_covector_metric_duality g
  have he : N = (physicalNorm g) ∘ F := by
    apply (denseRange_compactTangentTensorL2 g).equalizer hN.continuous
      ((physicalNorm_lipschitz g).continuous.comp F.continuous)
    funext V
    obtain ⟨α, hα, hflat, _⟩ := hF V
    exact Lp.ext ((norm_core g N hc V).trans (flat_norm_ae g F V α hα hflat).symm)
  have hdual := source_dual_bound g k hpos K hk2.coeFn_toLp Z hunit u hu N hN hc
  have hd := radial_dual_domination g (F u) K (by
    filter_upwards [hk2.coeFn_toLp] with x hx
    rw [hx]
    exact (hpos x).le) (by
      intro v
      have hh := hdual (F.symm v)
      rw [← F.inner_map_map u (F.symm v), he] at hh
      simpa only [Function.comp_apply, F.apply_symm_apply] using hh)
  rw [he]
  filter_upwards [hd, hk2.coeFn_toLp] with x hx hkx
  exact hx.trans_eq hkx

theorem exists_unique_dominated_native_weighted_vector_source
    (g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < k x)
    (hk : Integrable k (riemannianVolumeMeasure I M g))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |k x| ≤ A) (hb : ∀ x, |(k x)⁻¹| ≤ B)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    ∃! u : TensorL2 1 0 g,
      (∀ V : compactlySupportedSmoothTangentSections (I := I) (M := M),
        Integrable (fun x => k x * g.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M g) ∧
        ⟪u, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
          ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g) ∧
      let L := vectorL2Mul g (fun x => (k x)⁻¹)
        (k.contMDiff.inv₀ (fun x => (hpos x).ne')) B hB hb
      0 ≤ ⟪L u, u⟫_ℝ ∧
        ⟪L u, u⟫_ℝ ≤ ∫ x, k x ∂riemannianVolumeMeasure I M g ∧
        ∀ N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g),
          LipschitzWith 1 N →
          (∀ S : SmoothCcTensor g 1 0,
            N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
              (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
                (reconstructVectorField g S x)))) →
          ∀ᵐ x ∂riemannianVolumeMeasure I M g, N u x ≤ k x := by
  obtain ⟨u, ⟨hu, hE⟩, huniq⟩ := exists_unique_native_weighted_vector_source
    g k hpos hk A B hA hB ha hb Z hZ hunit
  refine ⟨u, ⟨hu, hE.1, hE.2, ?_⟩, ?_⟩
  · intro N hN hc
    exact source_domination g k hpos hk A ha Z hunit u hu N hN hc
  · intro v hv
    exact huniq v ⟨hv.1, hv.2.1, hv.2.2.1⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
