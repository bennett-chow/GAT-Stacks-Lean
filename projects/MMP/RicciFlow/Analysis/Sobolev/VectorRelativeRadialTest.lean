/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorRelativeLength
import RicciFlow.Analysis.Sobolev.ScalarRelativeOrderIdeal
import RicciFlow.Analysis.Sobolev.VectorPhysicalNormMultiplier
import RicciFlow.Analysis.Sobolev.VectorCovectorMetricDuality
import RicciFlow.Geometry.Operator.CovectorL2Radial
import RicciFlow.Analysis.Sobolev.VectorH1CovariantGraph
import Mathlib.Analysis.Normed.Module.WeakDual

/-! # Relative admission of the actual native radial vector tests -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem hilbert_weak_subsequence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (s : ℕ → V) (R : ℝ≥0) (hs : ∀ n, ‖s n‖ ≤ (R : ℝ)) :
    ∃ (a : V) (φ : ℕ → ℕ), StrictMono φ ∧ ‖a‖ ≤ (R : ℝ) ∧
      ∀ l : V →L[ℝ] ℝ, Tendsto (fun n => l (s (φ n))) atTop (𝓝 (l a)) := by
  let K := (Submodule.span ℝ (Set.range s)).topologicalClosure
  have hsep : TopologicalSpace.IsSeparable (K : Set V) := by
    simpa only [K, Submodule.topologicalClosure_coe] using
      (Set.countable_range s).isSeparable.span (R := ℝ) |>.closure
  let : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  let t : ℕ → K := fun n => ⟨s n,
    (Submodule.span ℝ (Set.range s)).le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self n))⟩
  let z : ℕ → WeakDual ℝ K := fun n =>
    (InnerProductSpace.toDual ℝ K (t n)).toWeakDual
  have hz : ∀ n, z n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ K) (R : ℝ) := by
    intro n
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    change ‖InnerProductSpace.toDual ℝ K (t n)‖ ≤ (R : ℝ)
    rw [(InnerProductSpace.toDual ℝ K).norm_map]
    exact hs n
  obtain ⟨w, hw, φ, hφ, hwlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ K (0 : StrongDual ℝ K) (R : ℝ)) hz
  let b : K := (InnerProductSpace.toDual ℝ K).symm w.toStrongDual
  let a : V := b
  refine ⟨a, φ, hφ, ?_, ?_⟩
  · have hw' : ‖w.toStrongDual‖ ≤ (R : ℝ) := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hw
    simpa only [a, b, Submodule.norm_coe, (InnerProductSpace.toDual ℝ K).symm.norm_map]
      using hw'
  · intro l
    let q : StrongDual ℝ K := l.comp K.subtypeL
    let v : K := (InnerProductSpace.toDual ℝ K).symm q
    have heq (n : ℕ) : z n v = l (s n) := by
      calc
        z n v = ⟪t n, v⟫_ℝ := rfl
        _ = ⟪v, t n⟫_ℝ := real_inner_comm _ _
        _ = q (t n) := InnerProductSpace.toDual_symm_apply
        _ = l (s n) := rfl
    have hval : w v = l a := by
      calc
        w v = ⟪b, v⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
        _ = ⟪v, b⟫_ℝ := real_inner_comm _ _
        _ = q b := InnerProductSpace.toDual_symm_apply
        _ = l a := rfl
    simpa only [Function.comp_def, heq, hval] using
      ((WeakDual.eval_continuous v).tendsto w).comp hwlim

private lemma compact_cutoff (U : TopologicalSpace.Opens M) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨f, r, _, _, _, _, _, _, hL, hKL, hLU, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_compact_regular_superlevel_between
      (I := I) hK U.isOpen hKU
  obtain ⟨χ, hχ, _, hχs, hχK⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n := ⊤) I isOpen_interior hK.isClosed hKL
  have hs : tsupport χ ⊆ {x | r ≤ f x} := by
    rw [tsupport, hχs]
    exact closure_minimal interior_subset hL.isClosed
  exact ⟨χ, hχ, hL.of_isClosed_subset (isClosed_tsupport χ) hs,
    hs.trans hLU, fun x hx => (hχK x).mp hx⟩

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
private lemma multiplier_sub_one (g : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |χ x| ≤ A)
    (hd : ∀ x, |χ x - 1| ≤ A + 1) :
    vectorL2Mul g (fun x => χ x - 1) (hχ.sub contMDiff_const) (A + 1)
      (by positivity) hd = vectorL2Mul g χ hχ A hA ha - ContinuousLinearMap.id ℝ _ := by
  symm
  apply vectorL2Mul_unique
  intro X
  have he : compactTangentMul (fun x => χ x - 1) (hχ.sub contMDiff_const) X =
      compactTangentMul χ hχ X - X := by
    ext x
    exact sub_smul (χ x) 1 (X.val x) |>.trans (by rw [one_smul]; rfl)
  change vectorL2Mul g χ hχ A hA ha (compactTangentTensorEquiv g X) -
    (compactTangentTensorEquiv g X : TensorL2 1 0 g) = _
  rw [vectorL2Mul_core, he, map_sub]
  exact (map_sub (UniformSpace.Completion.toComplL :
    SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 0 g) _ _).symm

private lemma compact_length_relative (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (N : TensorL2 1 0 g → ScalarComparison.ScalarL2 g) (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (hnorm : ∀ v, ‖N v‖ = ‖v‖) (w : TensorH1Compl g 1 0)
    (hw : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ K → N (TensorH1ComplToTensorL2 g 1 0 w) x = 0) :
    w ∈ vectorRelativeFormDomain g (U : Set M) := by
  obtain ⟨χ, hχ, hχc, hχU, hχK⟩ := compact_cutoff (I := I) U hK hKU
  obtain ⟨A, B, hA, hB, ha, hb⟩ := exists_vectorMultiplier_bounds_of_compactSupport g χ hχ hχc
  have hd (x : M) : |χ x - 1| ≤ A + 1 := by
    simpa only [abs_one] using (abs_sub (χ x) 1).trans (add_le_add (ha x) le_rfl)
  let T := vectorH1Mul g χ hχ A B hA hB ha hb
  have hfix : T w = w := by
    apply vectorH1ToTensorL2_injective g
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hnorm]
    have hj := congrArg (fun F : TensorH1Compl g 1 0 →L[ℝ] TensorL2 1 0 g => F w)
      (vectorH1Mul_toL2 g χ hχ A B hA hB ha hb)
    change TensorH1ComplToTensorL2 g 1 0 (T w) =
      vectorL2Mul g χ hχ A hA ha (TensorH1ComplToTensorL2 g 1 0 w) at hj
    rw [hj]
    have hdia := congrArg (fun F : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g =>
      F (TensorH1ComplToTensorL2 g 1 0 w)) (multiplier_sub_one g χ hχ A hA ha hd)
    change vectorL2Mul g (fun x => χ x - 1) (hχ.sub contMDiff_const) (A + 1) _ hd
      (TensorH1ComplToTensorL2 g 1 0 w) = _ at hdia
    simp only [sub_apply, ContinuousLinearMap.id_apply] at hdia
    rw [← hdia]
    have hz : N (vectorL2Mul g (fun x => χ x - 1) (hχ.sub contMDiff_const)
        (A + 1) (by positivity) hd (TensorH1ComplToTensorL2 g 1 0 w)) = 0 := by
      apply Lp.ext
      filter_upwards [VectorPhysicalNorm.physical_vector_norm_mul g N hN hcore
        (fun x => χ x - 1) (hχ.sub contMDiff_const) (A + 1) (by positivity) hd
        (TensorH1ComplToTensorL2 g 1 0 w), hw, Lp.coeFn_zero (E := ℝ)
        (p := 2) (μ := riemannianVolumeMeasure I M g)] with x hx hwx hzero
      rw [hx, hzero, Pi.zero_apply]
      by_cases h : x ∈ K
      · rw [hχK x h, sub_self, abs_zero, zero_mul]
      · rw [hwx h, mul_zero]
    rw [hz, norm_zero]
  rw [← hfix]
  obtain ⟨X, hX, hXlim⟩ := vectorH1Mul_exists_supported_core g χ hχ A B hA hB ha hb w
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hXlim
  filter_upwards with n
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨X n, (hX n).trans hχU, rfl⟩

private lemma vector_weak_closed (g : SmoothRiemannianMetric I M) (U : Set M)
    (s : ℕ → TensorH1Compl g 1 0) (a : TensorH1Compl g 1 0)
    (hs : ∀ n, s n ∈ vectorRelativeFormDomain g U)
    (hw : ∀ l : TensorH1Compl g 1 0 →L[ℝ] ℝ,
      Tendsto (fun n => l (s n)) atTop (𝓝 (l a))) :
    a ∈ vectorRelativeFormDomain g U := by
  let P := vectorRelativeFormDomain g U
  let : CompleteSpace P :=
    (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  change a ∈ P
  rw [← P.orthogonal_orthogonal]
  apply (Pᗮ.mem_orthogonal a).mpr
  intro z hz
  have he (n : ℕ) : ⟪z, s n⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hs n) hz
  have ht := hw (innerSL ℝ z)
  simp only [innerSL_apply_apply, he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma clipped_error {a b c : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    |min a (max c 0) - b| ≤ |c - b| := by
  by_cases hc : 0 ≤ c
  · rw [max_eq_left hc]
    by_cases hac : a ≤ c
    · rw [min_eq_left hac, abs_of_nonneg (sub_nonneg.mpr hba),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right (le_of_not_ge hac)]
  · rw [max_eq_right (le_of_not_ge hc), min_eq_right (hb.trans hba),
      zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]
    linarith

private lemma clipped_bound (g : SmoothRiemannianMetric I M)
    (l c : TensorH1Compl g 0 0) :
    ‖scalarH1Min g l (scalarH1PosPart g c)‖ ≤ ‖l‖ + ‖c‖ := by
  have he := scalarH1Lattice_norm g l (scalarH1PosPart g c)
  have hc := scalarH1Parts_norm g c
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  nlinarith [sq_nonneg ‖scalarH1Max g l (scalarH1PosPart g c)‖,
    sq_nonneg ‖scalarH1NegPart g c‖, mul_nonneg (norm_nonneg l) (norm_nonneg c)]

/-- Existing native radial tests preserve the original relative vector domain. -/
theorem vectorRelativeFormDomain_radial_test (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : TensorH1Compl g 1 0)
    (W : TensorH1Compl g 0 0 → TensorH1Compl g 1 0) (A B : ℝ≥0) :
    LipschitzWith 1 N →
    (∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) →
    (∀ b, ‖W b‖ ^ 2 ≤ (A : ℝ) + (B : ℝ) * ‖b‖ ^ 2) →
    (∀ b, (∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g b x ∧
        scalarH1ToL2 g b x ≤ N (TensorH1ComplToTensorL2 g 1 0 a) x) →
      N (TensorH1ComplToTensorL2 g 1 0 (W b)) = scalarH1ToL2 g b ∧
      ⟪TensorH1ComplToTensorL2 g 1 0 a, TensorH1ComplToTensorL2 g 1 0 (W b)⟫_ℝ =
        ⟪N (TensorH1ComplToTensorL2 g 1 0 a), scalarH1ToL2 g b⟫_ℝ) →
    ∀ b : TensorH1Compl g 0 0,
      b ∈ scalarRelativeFormDomain g (U : Set M) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        0 ≤ scalarH1ToL2 g b x ∧
          scalarH1ToL2 g b x ≤ N (TensorH1ComplToTensorL2 g 1 0 a) x) →
      W b ∈ vectorRelativeFormDomain g (U : Set M) := by
  intro hN hcore hWbound hW b hb had
  classical
  obtain ⟨F, _, hFcore, _, _⟩ := exists_vector_covector_metric_duality g
  have hF := physical_duality g N hN hcore F (fun X => by
    obtain ⟨α, hα, h0, _⟩ := hFcore X
    exact ⟨α, hα, h0⟩)
  have hnorm (v : TensorL2 1 0 g) : ‖N v‖ = ‖v‖ := by
    rw [hF, ScalarComparison.physicalNorm_norm, F.norm_map]
  obtain ⟨l, hl, _⟩ := exists_unique_vector_length_h1 g N hN hcore a
  have hl0 : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g l x := by
    rw [hl.1, hF]
    exact ScalarComparison.physicalNorm_nonneg g _
  rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe] at hb
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hb
  choose f hf hfc hU he using hs
  let S := fun n => (⟨SmoothCcTensor.ofScalar g (f n) (hf n) (hfc n)⟩ :
    SmoothCcTensorH1 g 0 0)
  let c := fun n => smoothToTensorH1Compl g 0 0 (S n)
  have hclim : Tendsto c atTop (𝓝 b) := by
    convert hlim using 1
    exact funext (fun n => (he n).symm)
  let p := fun n => scalarH1Min g l (scalarH1PosPart g (c n))
  have hp (n : ℕ) : (fun x => scalarH1ToL2 g (p n) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => min (scalarH1ToL2 g l x) (max (scalarH1ToL2 g (c n) x) 0)) := by
    filter_upwards [scalarH1Min_scalar g l (scalarH1PosPart g (c n)),
      scalarH1PosPart_scalar g (c n)] with x hx hy
    exact hx.trans (congrArg (min (scalarH1ToL2 g l x)) hy)
  have hpad (n : ℕ) : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g (p n) x ∧
        scalarH1ToL2 g (p n) x ≤ N (TensorH1ComplToTensorL2 g 1 0 a) x := by
    filter_upwards [hp n, hl0] with x hx hz
    rw [hx, ← hl.1]
    exact ⟨le_min hz (le_max_right _ _), min_le_left _ _⟩
  have hpL2 : Tendsto (fun n => scalarH1ToL2 g (p n)) atTop (𝓝 (scalarH1ToL2 g b)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hc := tendsto_iff_norm_sub_tendsto_zero.mp
      (((scalarH1ToL2 g).continuous.tendsto b).comp hclim)
    simp only [Function.comp_apply] at hc
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hc
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hp n, had, Lp.coeFn_sub (scalarH1ToL2 g (p n)) (scalarH1ToL2 g b),
      Lp.coeFn_sub (scalarH1ToL2 g (c n)) (scalarH1ToL2 g b)] with x hx ha hleft hright
    rw [hleft, hright, Pi.sub_apply, Pi.sub_apply, hx, hl.1, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact clipped_error ha.1 ha.2
  have hwrel (n : ℕ) : W (p n) ∈ vectorRelativeFormDomain g (U : Set M) := by
    apply compact_length_relative g U (hfc n) (hU n) N hN hcore hnorm
    have hcn : (fun x => scalarH1ToL2 g (c n) x) =ᵐ[riemannianVolumeMeasure I M g] f n := by
      rw [scalarH1ToL2_smoothToTensorH1Compl]
      simpa only [S, SmoothCcTensor.scalar0_ofScalar] using
        (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2).coeFn_toLp
    rw [(hW (p n) (hpad n)).1]
    filter_upwards [hp n, hcn, hl0] with x hx hc hz
    intro hnot
    rw [hx, hc, image_eq_zero_of_notMem_tsupport hnot, max_self, min_eq_right hz]
  obtain ⟨R, hR0, hR⟩ := (Metric.isBounded_range_of_tendsto c hclim).exists_pos_norm_le
  let Q : ℝ := (A : ℝ) + (B : ℝ) * (‖l‖ + R) ^ 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hwbound (n : ℕ) : ‖W (p n)‖ ≤ Real.sqrt Q := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hQ]
    exact (hWbound (p n)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((clipped_bound g l (c n)).trans (add_le_add le_rfl
          (hR _ (mem_range_self n)))) 2) B.property))
  have hstrong : Tendsto (fun n => TensorH1ComplToTensorL2 g 1 0 (W (p n))) atTop
      (𝓝 (TensorH1ComplToTensorL2 g 1 0 (W b))) := by
    have ht := ScalarComparison.aligned_strong_tendsto g
      (u := fun _ : ℕ => F (TensorH1ComplToTensorL2 g 1 0 a))
      (w := fun n => F (TensorH1ComplToTensorL2 g 1 0 (W (p n))))
      (w₀ := F (TensorH1ComplToTensorL2 g 1 0 (W b)))
      tendsto_const_nhds hpL2
      (fun n => by simpa only [← hF] using hpad n)
      (by simpa only [← hF] using had)
      (fun n => by
        simpa only [ScalarComparison.Aligned, ← hF, F.inner_map_map] using hW (p n) (hpad n))
      (by simpa only [ScalarComparison.Aligned, ← hF, F.inner_map_map] using hW b had)
    simpa only [Function.comp_def, F.symm_apply_apply] using
      (F.symm.continuous.tendsto (F (TensorH1ComplToTensorL2 g 1 0 (W b)))).comp ht
  obtain ⟨w, φ, hφ, _, hwweak⟩ := hilbert_weak_subsequence (fun n => W (p n))
    ⟨Real.sqrt Q, Real.sqrt_nonneg _⟩ hwbound
  have hew : w = W b := by
    apply vectorH1ToTensorL2_injective g
    apply ext_inner_left ℝ
    intro z
    have hw := hwweak ((innerSL ℝ z).comp (TensorH1ComplToTensorL2 g 1 0))
    have ht := ((innerSL ℝ z).continuous.tendsto _).comp (hstrong.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique hw ht
  subst w
  exact vector_weak_closed g U (fun n => W (p (φ n))) (W b)
    (fun n => hwrel (φ n)) hwweak

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
