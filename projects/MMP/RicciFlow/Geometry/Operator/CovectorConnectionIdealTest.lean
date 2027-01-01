/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ScalarCovectorFormComparison
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian

/-! # Sharp native connection ideal tests -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Manifold Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Sobolev
namespace DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
private theorem comparison_hilbert_weak_subsequence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (s : ℕ → V) (R : NNReal) (hs : ∀ n, ‖s n‖ ≤ (R : ℝ)) :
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
    rw [Set.mem_preimage, @mem_closedBall_zero_iff (StrongDual ℝ K) _]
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

universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
private lemma h1_norm_split (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (a : TensorH1Compl g r s) :
    ‖a‖ ^ 2 = ‖TensorH1ComplToTensorL2 g r s a‖ ^ 2 + ‖tensorCovGradL2Compl g r s a‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq (continuous_norm.pow 2)
      (((TensorH1ComplToTensorL2 g r s).continuous.norm.pow 2).add
        ((tensorCovGradL2Compl g r s).continuous.norm.pow 2))) ?_
  intro S
  rw [← smoothToTensorH1Compl_apply,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
    smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
    SmoothCcTensorH1.norm_sq_eq_inner_self, SmoothCcTensor.norm_sq_eq_inner_self,
    SmoothCcTensor.norm_sq_eq_inner_self, tensorH1Inner_def]
  congr 1
  rw [tensorL2Inner]
  apply integral_congr_ae
  filter_upwards with x
  exact tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad g r s S.toCcTensor S.toCcTensor x


private def connectionForm (g : SmoothRiemannianMetric I M) :
    HodgeDomain g →L[ℝ] HodgeDomain g →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp
    ((tensorCovGradL2Compl g 0 1).comp (hodgeToConnectionH1 g))
    ((tensorCovGradL2Compl g 0 1).comp (hodgeToConnectionH1 g))

private lemma connectionForm_coordinates (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u w : HodgeDomain g) :
    connectionForm g u w = ⟪covariantCoordinates g c hc u,
      covariantCoordinates g c hc w⟫_ℝ := by
  have hd (a : HodgeDomain g) : connectionForm g a a =
      ⟪covariantCoordinates g c hc a, covariantCoordinates g c hc a⟫_ℝ := by
    refine (baseCore_spec g).2.2.1.2.1.induction_on a
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro α
    change ⟪tensorCovGradL2Compl g 0 1
      (hodgeToConnectionH1 g (coreInclusion (baseCore g) α)),
      tensorCovGradL2Compl g 0 1
      (hodgeToConnectionH1 g (coreInclusion (baseCore g) α))⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq]
    rw [hodgeToConnectionH1_core g κ hκ hRic,
      covariantCoordinates_core g κ hκ hRic, real_inner_self_eq_norm_sq,
      coreDerivativeLp_norm_sq]
    have h := h1_norm_split g 0 1 (connectionLift g α)
    rw [connectionLift_norm_sq] at h
    have hm : TensorH1ComplToTensorL2 g 0 1 (connectionLift g α) =
        oneL2 (baseCore g) α :=
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 1 _
    rw [hm] at h
    linarith only [h]
  have hh := hd (u + w)
  change ⟪tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g (u + w)),
      tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g (u + w))⟫_ℝ = _ at hh
  simp only [map_add, inner_add_left, inner_add_right] at hh
  rw [real_inner_comm (tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g w)),
    real_inner_comm (covariantCoordinates g c hc w)] at hh
  change ⟪tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g u),
    tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g w)⟫_ℝ = _
  have hu := hd u
  have hw := hd w
  change ⟪tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g u),
    tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g u)⟫_ℝ = _ at hu
  change ⟪tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g w),
    tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g w)⟫_ℝ = _ at hw
  have hs := real_inner_comm (tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g u))
    (tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g w))
  have ht := real_inner_comm (covariantCoordinates g c hc u) (covariantCoordinates g c hc w)
  linarith only [hh, hu, hw, hs, ht]

private lemma radial_row_pair {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v d : V) (r a s : ℝ)
    (hr : 0 < r) (hv : ‖v‖ ≤ r) (ha : 0 ≤ a) :
    (⟪d, v⟫_ℝ / r) * s ≤
      ⟪d, (a / r) • d + (s / r) • v - ((a / r ^ 3) * ⟪d, v⟫_ℝ) • v⟫_ℝ := by
  have hcs := real_inner_mul_inner_self_le d v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg ‖d‖)
  have hp : 0 ≤ (a / r ^ 3) * (r ^ 2 * ‖d‖ ^ 2 - ⟪d, v⟫_ℝ ^ 2) :=
    mul_nonneg (div_nonneg ha (pow_nonneg hr.le 3)) (by nlinarith only [hcs, hn])
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have he : (a / r) * ‖d‖ ^ 2 + (s / r) * ⟪d, v⟫_ℝ -
      (a / r ^ 3 * ⟪d, v⟫_ℝ) * ⟪d, v⟫_ℝ - (⟪d, v⟫_ℝ / r) * s =
      (a / r ^ 3) * (r ^ 2 * ‖d‖ ^ 2 - ⟪d, v⟫_ℝ ^ 2) := by
    field_simp
    ring
  linarith only [hp, he]

omit [SigmaCompactSpace M] in
private lemma regularized_gradient_coordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (ε : ℝ) (hε : 0 < ε)
    (x : M) (i : Fin (Module.finrank ℝ E)) :
    g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
        (gradFun g (coreRegularization g α ε hε).val x) =
      ⟪connectionRow i (coreDerivativeCoordinates g c hc α.val x),
        fiberCoordinates g c hc x (asCovector α.val x)⟫_ℝ /
        Real.sqrt (normSq g α.val x + ε ^ 2) := by
  change g.inner x _ (gradFun g (regularizedNorm g α.val ε) x) = _
  rw [CovectorWeakNorm.grad_regularizedNorm g α.val hε, map_smul, smul_eq_mul,
    inner_gradFun_right]
  have hd := covectorPair_mvfderiv g α.val α.val x
    (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
  change mvfderiv I (normSq g α.val) x _ = _ at hd
  change (2 * Real.sqrt (normSq g α.val x + ε ^ 2))⁻¹ *
    mvfderiv I (normSq g α.val) x (smoothOrthoFrame g (c (frameIndex c hc x)) i x) = _
  rw [hd, covectorPair_symm g x (asCovector α.val x)]
  have he : connectionRow i (coreDerivativeCoordinates g c hc α.val x) =
      fiberCoordinates g c hc x ((cotangentCov (LeviCivita g)).toFun (asCovector α.val) x
        (smoothOrthoFrame g (c (frameIndex c hc x)) i x)) := rfl
  rw [he, fiberCoordinates_inner]
  simp only [mul_inv_rev]
  ring

omit [BoundarylessManifold I M] in
private lemma scalarLift_gradient (g : SmoothRiemannianMetric I M)
    (f : compactScalars (I := I) (M := M)) :
    scalarGlobalGradient g (scalarLift g f) =ᵐ[riemannianVolumeMeasure I M g]
      gradFun g f.val := by
  have h := scalarGlobalGradient_apply_core g
    (⟨SmoothCcTensor.ofScalar g f.val f.val.contMDiff f.property⟩ : SmoothCcTensorH1 g 0 0)
  have he : TensorRSField.scalar0 (SmoothCcTensor.ofScalar g f.val
      f.val.contMDiff f.property).toSection = f.val :=
    SmoothCcTensor.scalar0_ofScalar g f.val f.val.contMDiff f.property
  rw [he] at h
  exact h

omit [FiniteDimensional ℝ E] in
private lemma inner_rows (D T : ConnectionCoordinates (E := E)) :
    ⟪D, T⟫_ℝ = ∑ i : Fin (Module.finrank ℝ E),
      ⟪connectionRow i D, connectionRow i T⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, connectionRow]

private lemma core_regularized_connection_energy (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g) (ε : ℝ) (hε : 0 < ε)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ scalarH1ToL2 g b x) :
    scalarMinimalEnergy g (scalarLift g (coreRegularization g α ε hε)) b ≤
      connectionForm g (coreInclusion (baseCore g) α) (radialTest g α b ε hε) := by
  rw [(scalarMinimalEnergy_eq_integral_globalGradient g _ b).2,
    connectionForm_coordinates g κ hκ hRic c hc,
    covariantCoordinates_core g κ hκ hRic, L2.inner_def]
  apply integral_mono_ae (scalarMinimalEnergy_eq_integral_globalGradient g _ b).1
    (L2.integrable_inner (𝕜 := ℝ) _ _)
  filter_upwards [hb, scalarLift_gradient g (coreRegularization g α ε hε),
    radialTest_derivative_coordinates g κ hκ hRic c hc α b ε hε,
    (coreDerivativeCoordinates_memLp g c hc α).coeFn_toLp] with x hbx hgrad hrad hcore
  change coreDerivativeLp g c hc α x = coreDerivativeCoordinates g c hc α.val x at hcore
  rw [hgrad, hcore, inner_rows]
  have hp : g.inner x (gradFun g (coreRegularization g α ε hε).val x)
      (scalarGlobalGradient g b x) = ∑ i : Fin (Module.finrank ℝ E),
      (g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
        (gradFun g (coreRegularization g α ε hε).val x)) *
      (g.inner x (smoothOrthoFrame g (c (frameIndex c hc x)) i x)
        (scalarGlobalGradient g b x)) := by
    rw [g_inner_eq_orthonormal_parseval_sum g x _ _
      (fun i => smoothOrthoFrame g (c (frameIndex c hc x)) i x)
      (selected_frame_orthonormal g c hc x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [g.symm x (gradFun g (coreRegularization g α ε hε).val x)]
  rw [hp]
  apply Finset.sum_le_sum
  intro i _
  rw [regularized_gradient_coordinates, hrad i]
  apply radial_row_pair
  · exact Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (normSq_nonneg g α.val x) (sq_pos_of_pos hε))
  · rw [coreCoordinates_norm]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  · exact hbx

private lemma core_connection_ideal (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ coreNorm g α.val x) :
    ∃ w : HodgeDomain g,
      Aligned g (physicalNorm g) (oneL2 (baseCore g) α) (realize (baseCore g) w)
        (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (coreNormH1 g α) b ≤
        connectionForm g (coreInclusion (baseCore g) α) w := by
  obtain ⟨w, σ, hσ, hw, hweak⟩ := core_radial_member g κ hκ hRic c hc α b hb
  change ∀ l : HodgeDomain g →L[ℝ] ℝ,
    Tendsto (fun n => l (radialTest g α b (((σ n + 1 : ℕ) : ℝ)⁻¹)
      (by positivity))) atTop (𝓝 (l w)) at hweak
  refine ⟨w, hw, ?_⟩
  have hf := (coreNormH1_tendsto g α).comp hσ.tendsto_atTop
  have hleft := (((scalarMinimalEnergy g).flip b).continuous.continuousAt.tendsto).comp hf
  have hright := hweak ((connectionForm g) (coreInclusion (baseCore g) α))
  have hi (n : ℕ) := core_regularized_connection_energy g κ hκ hRic c hc α b
    (((σ n + 1 : ℕ) : ℝ)⁻¹) (by positivity) (hb.mono fun _ hx => hx.1)
  exact le_of_tendsto_of_tendsto' hleft hright hi


private lemma core_connection_bounded (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (α : compactForms (I := I) (M := M) 1) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ coreNorm g α.val x) :
    ∃ w : HodgeDomain g,
      Aligned g (physicalNorm g) (oneL2 (baseCore g) α) (realize (baseCore g) w)
        (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (coreNormH1 g α) b ≤
        connectionForm g (coreInclusion (baseCore g) α) w ∧
      covectorCoordinates g c hc (realize (baseCore g) w) =
        radialLp (coreCoordinateLp g c hc α) (scalarH1ToL2 g b) 0 ∧
      ‖w‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) *
        (3 * ‖b‖ ^ 2 + 8 * (1 + κ) * ‖coreInclusion (baseCore g) α‖ ^ 2) := by
  obtain ⟨w, hw, _, hcoord, hnorm⟩ := core_ideal_test_bounded g κ hκ hRic c hc α b hb
  obtain ⟨w', hw', hE⟩ := core_connection_ideal g κ hκ hRic c hc α b hb
  have hbound : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ physicalNorm g (oneL2 (baseCore g) α) x := by
    rw [physicalNorm_oneL2]
    filter_upwards [hb, coreNormL2_ae g α] with x hx hn
    simpa only [hn] using hx
  have heq : w' = w := (baseCore_spec g).2.2.1.2.2.1
    (aligned_unique g _ _ _ _ hbound hw' hw)
  subst w'
  exact ⟨w, hw, hE, hcoord, hnorm⟩

private theorem bilinear_strong_weak_tendsto
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] Y →L[ℝ] ℝ) {x : ℕ → X} {x₀ : X} {y : ℕ → Y} {y₀ : Y}
    (hx : Tendsto x atTop (𝓝 x₀)) (R : ℝ) (hy : ∀ n, ‖y n‖ ≤ R)
    (hw : ∀ l : Y →L[ℝ] ℝ, Tendsto (fun n => l (y n)) atTop (𝓝 (l y₀))) :
    Tendsto (fun n => B (x n) (y n)) atTop (𝓝 (B x₀ y₀)) := by
  have hsmall : Tendsto (fun n => B (x n - x₀) (y n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_)
      (by simpa only [sub_self, norm_zero, mul_zero, zero_mul] using
        (((hx.sub_const x₀).norm.const_mul ‖B‖).mul_const R))
    exact ((B (x n - x₀)).le_opNorm (y n)).trans
      (mul_le_mul (B.le_opNorm (x n - x₀)) (hy n) (norm_nonneg (y n))
        (mul_nonneg (norm_nonneg B) (norm_nonneg (x n - x₀))))
  have h := hsmall.add (hw (B x₀))
  simpa only [map_sub, sub_apply, sub_add_cancel, zero_add] using h

private theorem exists_connection_ideal (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u : HodgeDomain g) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x) :
    ∃ w : HodgeDomain g,
      Aligned g (physicalNorm g) (realize (baseCore g) u) (realize (baseCore g) w)
        (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (formNorm g κ hκ hRic u) b ≤
        connectionForm g u w := by
  classical
  obtain ⟨α, hα⟩ := hodgeDomain_core_sequence g u
  let s := fun n => coreNormH1 g (α n)
  let a := formNorm g κ hκ hRic u
  let bs := fun n => scalarH1Min g b (s n)
  have hs : Tendsto s atTop (𝓝 a) := formNorm_core_sequence_tendsto g κ hκ hRic c hc u α hα
  have hba : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      scalarH1ToL2 g b x ≤ scalarH1ToL2 g a x := by
    rw [(formNorm_spec g κ hκ hRic u).1]
    exact hb.mono fun _ hx => hx.2
  obtain ⟨⟨Rb, hRb⟩, hbs⟩ := scalar_order_truncation_sequence g s a b hs hba
  have hbcore (n : ℕ) : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g (bs n) x ∧
        scalarH1ToL2 g (bs n) x ≤ coreNorm g (α n).val x := by
    filter_upwards [scalarH1Min_scalar g b (s n), hb, coreNormH1_scalar_ae g (α n)]
      with x hm hx hn
    change scalarH1ToL2 g (bs n) x = min (scalarH1ToL2 g b x) (scalarH1ToL2 g (s n) x) at hm
    change scalarH1ToL2 g (s n) x = coreNorm g (α n).val x at hn
    rw [hm, hn]
    exact ⟨le_min hx.1 (Real.sqrt_nonneg _), min_le_right _ _⟩
  choose ws hwa hwE hwcoord hwnorm using
    (fun n => core_connection_bounded g κ hκ hRic c hc (α n) (bs n) (hbcore n))
  obtain ⟨C, hC, hCα⟩ := (Metric.isBounded_range_of_tendsto _ hα).exists_pos_norm_le
  let K := ((Module.finrank ℝ E : ℝ) + 2) * (3 * (Rb : ℝ) ^ 2 + 8 * (1 + κ) * C ^ 2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let Rw : NNReal := ⟨Real.sqrt K, Real.sqrt_nonneg _⟩
  have hRw (n : ℕ) : ‖ws n‖ ≤ (Rw : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg K)).mp
    rw [Real.sq_sqrt hK]
    apply (hwnorm n).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) + 2)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hRb n) 2) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hCα _ (mem_range_self n)) 2) (by positivity))
  obtain ⟨b', σ, hσ, hb', _, hweakb, _, _, _⟩ :=
    scalarH1_weak_subsequence_of_tendsto_L2 g bs (scalarH1ToL2 g b) Rb hRb hbs
  have heqb : b' = b := scalarH1ToL2_injective g hb'
  subst b'
  obtain ⟨w, τ, hτ, _, hweakw⟩ := comparison_hilbert_weak_subsequence
    (fun n => ws (σ n)) Rw (fun n => hRw (σ n))
  let ρ := fun n => σ (τ n)
  have hρ : Tendsto ρ atTop atTop := hσ.tendsto_atTop.comp hτ.tendsto_atTop
  have hweakb' (l : ScalarDomain g →L[ℝ] ℝ) :
      Tendsto (fun n => l (bs (ρ n))) atTop (𝓝 (l b)) :=
    (hweakb l).comp hτ.tendsto_atTop
  have hr : Tendsto (fun n => oneL2 (baseCore g) (α n)) atTop
      (𝓝 (realize (baseCore g) u)) := by
    have h := (realize (baseCore g)).continuous.continuousAt.tendsto.comp hα
    exact h.congr' (Eventually.of_forall fun n =>
      ((baseCore_spec g).2.2.1.2.2.2.2.2.1 (α n)).1)
  have hv : Tendsto (fun n => coreCoordinateLp g c hc (α n)) atTop
      (𝓝 (covectorCoordinates g c hc (realize (baseCore g) u))) := by
    simpa only [Function.comp_def, covectorCoordinates_core] using
      (covectorCoordinates g c hc).continuous.continuousAt.tendsto.comp hr
  have hz : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      covectorCoordinates g c hc (realize (baseCore g) u) x = 0 → scalarH1ToL2 g b x = 0 := by
    filter_upwards [hb, covectorCoordinates_physicalNorm g c hc (realize (baseCore g) u)]
      with x hx hn
    intro hz
    rw [hz, norm_zero] at hn
    exact le_antisymm (hx.2.trans (le_of_eq hn.symm)) hx.1
  have hradial := radialLp_joint_tendsto hv hbs hz
  have hwcoords : covectorCoordinates g c hc (realize (baseCore g) w) =
      radialLp (covectorCoordinates g c hc (realize (baseCore g) u)) (scalarH1ToL2 g b) 0 := by
    apply ext_inner_left ℝ
    intro z
    have hwlim := hweakw ((innerSL ℝ z).comp
      ((covectorCoordinates g c hc).comp (realize (baseCore g))))
    have hrlim := (innerSL ℝ z).continuous.continuousAt.tendsto.comp (hradial.comp hρ)
    have he : Tendsto (fun n => ⟪z, covectorCoordinates g c hc
        (realize (baseCore g) (ws (ρ n)))⟫_ℝ) atTop
        (𝓝 ⟪z, radialLp (covectorCoordinates g c hc (realize (baseCore g) u))
          (scalarH1ToL2 g b) 0⟫_ℝ) := by
      simpa only [hwcoord, Function.comp_def, innerSL_apply_apply] using hrlim
    exact tendsto_nhds_unique hwlim he
  refine ⟨w, aligned_of_radial_coordinates g c hc _ _ _ hb hwcoords, ?_⟩
  have hleft := bilinear_strong_weak_tendsto (scalarMinimalEnergy g) (hs.comp hρ)
    (Rb : ℝ) (fun n => hRb (ρ n)) hweakb'
  have hright := bilinear_strong_weak_tendsto (connectionForm g) (hα.comp hρ)
    (Rw : ℝ) (fun n => hRw (ρ n)) hweakw
  exact le_of_tendsto_of_tendsto' hleft hright (fun n => hwE (ρ n))

/-- The aligned native test has the sharp unshifted covariant-energy inequality. -/
theorem connection_ideal_test (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (u : HodgeDomain g) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧
        scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x) :
    ∃! w : HodgeDomain g,
      Aligned g (physicalNorm g) (realize (baseCore g) u)
        (realize (baseCore g) w) (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (formNorm g κ hκ hRic u) b ≤
        ⟪tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g u),
          tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g w)⟫_ℝ := by
  classical
  cases isEmpty_or_nonempty M with
  | inl he =>
      let := he
      have hsb (a : ScalarDomain g) : a = 0 := by
        apply scalarH1ToL2_injective g
        apply Lp.ext
        exact Eventually.of_forall fun x => isEmptyElim x
      have hN (v : CovectorL2 g) : physicalNorm g v = 0 := by
        apply Lp.ext
        exact Eventually.of_forall fun x => isEmptyElim x
      have hu (v : CovectorL2 g) : v = 0 := by
        apply norm_eq_zero.mp
        rw [← physicalNorm_norm g v, hN, norm_zero]
      have hH (v : HodgeDomain g) : v = 0 := by
        apply (baseCore_spec g).2.2.1.2.2.1
        exact (hu (realize (baseCore g) v)).trans ((realize (baseCore g)).map_zero).symm
      have hub := hH u
      have hbb := hsb b
      subst u
      subst b
      have hν : formNorm g κ hκ hRic 0 = 0 := hsb _
      refine ⟨0, ?_, fun w _ => hH w⟩
      have hr0 : realize (baseCore g) (0 : HodgeDomain g) = 0 :=
        (realize (baseCore g)).map_zero
      have hs0 : scalarH1ToL2 g (0 : ScalarDomain g) = 0 := (scalarH1ToL2 g).map_zero
      have he0 : connectionForm g (0 : HodgeDomain g) 0 = 0 :=
        ((connectionForm g) 0).map_zero
      have hsE : scalarMinimalEnergy g (0 : ScalarDomain g) 0 = 0 :=
        ((scalarMinimalEnergy g) 0).map_zero
      change Aligned g (physicalNorm g) (realize (baseCore g) 0)
        (realize (baseCore g) 0) (scalarH1ToL2 g 0) ∧
        scalarMinimalEnergy g (formNorm g κ hκ hRic 0) 0 ≤ connectionForm g 0 0
      simp only [Aligned, hr0, hs0, hν, he0, hsE, physicalNorm_zero,
        inner_zero_right, le_refl, and_self]
  | inr he =>
      let := he
      obtain ⟨c, hc⟩ := exists_frame_centers (I := I) (M := M)
      obtain ⟨w, hw, hE⟩ := exists_connection_ideal g κ hκ hRic c hc u b hb
      exact ⟨w, ⟨hw, hE⟩, fun w' hw' => ideal_test_unique g u w' w b hb hw'.1 hw⟩


end DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
end
