/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorConnectionIdealTest
import RicciFlow.Analysis.Sobolev.VectorCovectorMetricDuality
import RicciFlow.Analysis.Sobolev.VectorH1CountableCore
import RicciFlow.Analysis.Sobolev.ScalarH1CountableCore
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpOrder

/-! # Measurable native radial test families -/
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

private theorem metric_t2 (V : Type*) [MetricSpace V] : T2Space V := inferInstance

universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem aligned_bound_nonempty (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u target : HodgeDomain g) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x)
    (htarget : Aligned g (physicalNorm g) (realize (baseCore g) u)
      (realize (baseCore g) target) (scalarH1ToL2 g b)) :
    ‖target‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) *
      (3 * ‖b‖ ^ 2 + 11 * (1 + κ) * ‖u‖ ^ 2) := by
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
  choose ws hwa _hwE hwcoord hwnorm using
    (fun n => core_ideal_test_bounded g κ hκ hRic c hc (α n) (bs n) (hbcore n))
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
  obtain ⟨w, σ, hσ, _, hweakw⟩ := comparison_hilbert_weak_subsequence ws Rw hRw
  have hρ : Tendsto σ atTop atTop := hσ.tendsto_atTop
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
        (realize (baseCore g) (ws (σ n)))⟫_ℝ) atTop
        (𝓝 ⟪z, radialLp (covectorCoordinates g c hc (realize (baseCore g) u))
          (scalarH1ToL2 g b) 0⟫_ℝ) := by
      simpa only [hwcoord, Function.comp_def, innerSL_apply_apply] using hrlim
    exact tendsto_nhds_unique hwlim he
  have hwa : Aligned g (physicalNorm g) (realize (baseCore g) u)
      (realize (baseCore g) w) (scalarH1ToL2 g b) :=
    aligned_of_radial_coordinates g c hc _ _ _ hb hwcoords
  have heq : w = target := ideal_test_unique g u w target b hb hwa htarget
  subst w
  have hn (n : ℕ) : ‖ws n‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) *
      (3 * ‖b‖ ^ 2 + 11 * (1 + κ) * ‖coreInclusion (baseCore g) (α n)‖ ^ 2) := by
    apply (hwnorm n).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) + 2)
    have hl := scalarH1Lattice_norm g b (s n)
    have hf := (formNorm_spec g κ hκ hRic (coreInclusion (baseCore g) (α n))).2.2
    rw [formNorm_core] at hf
    change ‖s n‖ ^ 2 ≤ (1 + κ) * ‖coreInclusion (baseCore g) (α n)‖ ^ 2 at hf
    change ‖scalarH1Max g b (s n)‖ ^ 2 + ‖bs n‖ ^ 2 = ‖b‖ ^ 2 + ‖s n‖ ^ 2 at hl
    nlinarith [sq_nonneg ‖scalarH1Max g b (s n)‖]
  have hi (n : ℕ) : 2 * ⟪target, ws (σ n)⟫_ℝ - ‖target‖ ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) + 2) *
        (3 * ‖b‖ ^ 2 + 11 * (1 + κ) * ‖coreInclusion (baseCore g) (α (σ n))‖ ^ 2) := by
    have h := norm_sub_sq_real target (ws (σ n))
    nlinarith [sq_nonneg ‖target - ws (σ n)‖, hn (σ n)]
  have hleft := ((hweakw (innerSL ℝ target)).const_mul 2).sub_const (‖target‖ ^ 2)
  have hright := ((((hα.comp hρ).norm.pow 2).const_mul (11 * (1 + κ))).const_add
    (3 * ‖b‖ ^ 2)).const_mul ((Module.finrank ℝ E : ℝ) + 2)
  have hfinal := le_of_tendsto_of_tendsto' hleft hright hi
  simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, two_mul, add_sub_cancel_right]
    using hfinal


private theorem aligned_bound (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ)
    (u w : HodgeDomain g) (b : ScalarDomain g)
    (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x)
    (hw : Aligned g (physicalNorm g) (realize (baseCore g) u)
      (realize (baseCore g) w) (scalarH1ToL2 g b)) :
    ‖w‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) *
      (3 * ‖b‖ ^ 2 + 11 * (1 + κ) * ‖u‖ ^ 2) := by
  cases isEmpty_or_nonempty M with
  | inl he =>
    let := he
    have hN : physicalNorm g (realize (baseCore g) w) = 0 := by
      apply Lp.ext
      exact Eventually.of_forall fun x => isEmptyElim x
    have hw0 : w = 0 := by
      apply (baseCore_spec g).2.2.1.2.2.1
      rw [(realize (baseCore g)).map_zero]
      apply norm_eq_zero.mp
      rw [← physicalNorm_norm g, hN, norm_zero]
    rw [hw0, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  | inr he =>
    let := he
    obtain ⟨c, hc⟩ := exists_frame_centers (I := I) (M := M)
    exact aligned_bound_nonempty g κ hκ hRic c hc u w b hb hw

private theorem native_separable (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) :
    TopologicalSpace.SeparableSpace (HodgeDomain g) := by
  obtain ⟨_, F, _⟩ := exists_vector_covector_metric_duality g
  let f := (connectionH1ToHodge g).comp F.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : Function.Surjective f := by
    intro u
    refine ⟨F.symm (hodgeToConnectionH1 g u), ?_⟩
    change connectionH1ToHodge g (F (F.symm (hodgeToConnectionH1 g u))) = u
    rw [F.apply_symm_apply, connectionH1ToHodge_leftInverse g κ hκ hRic]
  exact hf.denseRange.separableSpace f.continuous

private def allowed (g : SmoothRiemannianMetric I M) (p : HodgeDomain g × ScalarDomain g) : Prop :=
  0 ≤ scalarH1ToL2 g p.2 ∧ scalarH1ToL2 g p.2 ≤ physicalNorm g (realize (baseCore g) p.1)

private lemma allowed_iff (g : SmoothRiemannianMetric I M)
    (u : HodgeDomain g) (b : ScalarDomain g) :
    allowed g (u, b) ↔ ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
      0 ≤ scalarH1ToL2 g b x ∧ scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x := by
  rw [allowed, ← Lp.coeFn_nonneg, ← Lp.coeFn_le]
  exact eventually_and.symm

private lemma allowed_closed (g : SmoothRiemannianMetric I M) :
    IsClosed {p : HodgeDomain g × ScalarDomain g | allowed g p} := by
  exact (isClosed_le (α := ScalarL2 g) continuous_const
    ((scalarH1ToL2 g).continuous.comp continuous_snd)).inter
    (isClosed_le (α := ScalarL2 g) ((scalarH1ToL2 g).continuous.comp continuous_snd)
      ((physicalNorm_lipschitz g).continuous.comp
        ((realize (baseCore g)).continuous.comp continuous_fst)))

private theorem measurable_selection (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) :
    ∃ W : HodgeDomain g × ScalarDomain g → HodgeDomain g,
      @Measurable _ _ (borel _) (borel _) W ∧
      (∀ p, ¬ allowed g p → W p = 0) ∧
      ∀ p, allowed g p → Aligned g (physicalNorm g) (realize (baseCore g) p.1)
        (realize (baseCore g) (W p)) (scalarH1ToL2 g p.2) := by
  classical
  let := native_separable g κ hκ hRic
  let : T2Space (HodgeDomain g) := metric_t2 _
  let : T2Space (ScalarDomain g) := inferInstance
  let : MeasurableSpace (HodgeDomain g) := borel _
  let : BorelSpace (HodgeDomain g) := ⟨rfl⟩
  let : MeasurableSpace (ScalarDomain g) := borel _
  let : BorelSpace (ScalarDomain g) := ⟨rfl⟩
  let G : Set ((HodgeDomain g × ScalarDomain g) × HodgeDomain g) :=
    {p | allowed g p.1 ∧ Aligned g (physicalNorm g) (realize (baseCore g) p.1.1)
      (realize (baseCore g) p.2) (scalarH1ToL2 g p.1.2)}
  have hc : IsClosed G := by
    apply ((allowed_closed g).preimage continuous_fst).inter
    exact (isClosed_eq
      ((physicalNorm_lipschitz g).continuous.comp ((realize (baseCore g)).continuous.comp
        continuous_snd))
      ((scalarH1ToL2 g).continuous.comp (continuous_snd.comp continuous_fst))).inter
      (isClosed_eq
        (((realize (baseCore g)).continuous.comp (continuous_fst.comp continuous_fst)).inner
          ((realize (baseCore g)).continuous.comp continuous_snd))
        (((physicalNorm_lipschitz g).continuous.comp ((realize (baseCore g)).continuous.comp
          (continuous_fst.comp continuous_fst))).inner
          ((scalarH1ToL2 g).continuous.comp (continuous_snd.comp continuous_fst))))
  let : CompleteSpace G := hc.isComplete.completeSpace_coe
  let f : G → HodgeDomain g × ScalarDomain g := fun p => p.val.1
  have hf : MeasurableEmbedding f := by
    apply (continuous_fst.comp continuous_subtype_val).measurableEmbedding
    intro p q hpq
    change p.val.1 = q.val.1 at hpq
    apply Subtype.ext
    apply Prod.ext hpq
    have hq := q.property.2
    rw [← hpq] at hq
    exact ideal_test_unique g _ _ _ _ ((allowed_iff g _ _).mp p.property.1) p.property.2 hq
  have hzero : ((0, 0), 0) ∈ G := by
    change allowed g (0, 0) ∧ Aligned g (physicalNorm g) (realize (baseCore g) 0)
      (realize (baseCore g) 0) (scalarH1ToL2 g 0)
    simp only [allowed, (realize (baseCore g)).map_zero, (scalarH1ToL2 g).map_zero,
      physicalNorm_zero, le_refl, Aligned, inner_zero_right,
      and_self]
  let : Nonempty G := ⟨⟨_, hzero⟩⟩
  let W : HodgeDomain g × ScalarDomain g → HodgeDomain g := fun p =>
    if allowed g p then (hf.invFun p).val.2 else 0
  have hm : Measurable W := by
    exact Measurable.ite (allowed_closed g).measurableSet
      (measurable_snd.comp (measurable_subtype_coe.comp hf.measurable_invFun)) measurable_const
  refine ⟨W, ?_, fun p hp => ite_eq_right hp, ?_⟩
  · exact hm.mono prod_le_borel_prod le_rfl
  intro p hp
  obtain ⟨w, hw, _⟩ := connection_ideal_test g κ hκ hRic p.1 p.2
    ((allowed_iff g _ _).mp hp)
  let q : G := ⟨(p, w), hp, hw.1⟩
  have hinv : hf.invFun p = q := hf.leftInverse_invFun q
  change Aligned g (physicalNorm g) (realize (baseCore g) p.1)
    (realize (baseCore g) (if allowed g p then (hf.invFun p).val.2 else 0)) _
  rw [ite_eq_left hp, hinv]
  exact hw.1

/-- Native aligned tests are Borel, Bochner L2 admissible, and retain sharp integrated energy. -/
theorem measurable_connection_ideal_tests (g : SmoothRiemannianMetric I M)
    (κ : ℝ) (hκ : 0 ≤ κ) (hRic : RicciLower g κ) :
    ∃ W : HodgeDomain g × ScalarDomain g → HodgeDomain g,
      @Measurable _ _ (borel _) (borel _) W ∧
      (∀ u b, (¬ ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
        0 ≤ scalarH1ToL2 g b x ∧
          scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x) → W (u, b) = 0) ∧
      (∀ u b, ‖W (u, b)‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) *
        (3 * ‖b‖ ^ 2 + 11 * (1 + κ) * ‖u‖ ^ 2)) ∧
      (∀ u b, (∀ᵐ x ∂(riemannianVolumeMeasure I M g),
        0 ≤ scalarH1ToL2 g b x ∧
          scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x) →
        Aligned g (physicalNorm g) (realize (baseCore g) u)
          (realize (baseCore g) (W (u, b))) (scalarH1ToL2 g b) ∧
        scalarMinimalEnergy g (formNorm g κ hκ hRic u) b ≤
          ⟪tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g u),
            tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g (W (u, b)))⟫_ℝ) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        (u : Ω → HodgeDomain g) (b : Ω → ScalarDomain g),
        MemLp u 2 μ → MemLp b 2 μ →
        MemLp (fun t => W (u t, b t)) 2 μ ∧
        (∫ t, ‖W (u t, b t)‖ ^ 2 ∂μ) ≤ ((Module.finrank ℝ E : ℝ) + 2) *
          (3 * (∫ t, ‖b t‖ ^ 2 ∂μ) + 11 * (1 + κ) * (∫ t, ‖u t‖ ^ 2 ∂μ)) ∧
        ((∀ᵐ t ∂μ, ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
          0 ≤ scalarH1ToL2 g (b t) x ∧
            scalarH1ToL2 g (b t) x ≤ physicalNorm g (realize (baseCore g) (u t)) x) →
          Integrable (fun t => scalarMinimalEnergy g (formNorm g κ hκ hRic (u t)) (b t)) μ ∧
          Integrable (fun t =>
            ⟪tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g (u t)),
              tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g (W (u t, b t)))⟫_ℝ) μ ∧
          (∫ t, scalarMinimalEnergy g (formNorm g κ hκ hRic (u t)) (b t) ∂μ) ≤
            ∫ t, ⟪tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g (u t)),
              tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g (W (u t, b t)))⟫_ℝ ∂μ) := by
  classical
  let := native_separable g κ hκ hRic
  let : MeasurableSpace (HodgeDomain g) := borel _
  let : BorelSpace (HodgeDomain g) := ⟨rfl⟩
  let : MeasurableSpace (ScalarDomain g) := borel _
  let : BorelSpace (ScalarDomain g) := ⟨rfl⟩
  let : MeasurableSpace (HodgeDomain g × ScalarDomain g) := borel _
  let : BorelSpace (HodgeDomain g × ScalarDomain g) := ⟨rfl⟩
  obtain ⟨W, hm, hz, ha⟩ := measurable_selection g κ hκ hRic
  have hn (u : HodgeDomain g) (b : ScalarDomain g) :
      ‖W (u, b)‖ ^ 2 ≤ ((Module.finrank ℝ E : ℝ) + 2) *
        (3 * ‖b‖ ^ 2 + 11 * (1 + κ) * ‖u‖ ^ 2) := by
    by_cases hp : allowed g (u, b)
    · exact aligned_bound g κ hκ hRic u _ b ((allowed_iff g u b).mp hp) (ha _ hp)
    · rw [hz _ hp, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  have he (u : HodgeDomain g) (b : ScalarDomain g)
      (hb : ∀ᵐ x ∂(riemannianVolumeMeasure I M g),
        0 ≤ scalarH1ToL2 g b x ∧
          scalarH1ToL2 g b x ≤ physicalNorm g (realize (baseCore g) u) x) :
      Aligned g (physicalNorm g) (realize (baseCore g) u)
        (realize (baseCore g) (W (u, b))) (scalarH1ToL2 g b) ∧
      scalarMinimalEnergy g (formNorm g κ hκ hRic u) b ≤
        ⟪tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g u),
          tensorCovGradL2Compl g 0 1 (hodgeToConnectionH1 g (W (u, b)))⟫_ℝ := by
    have hWa := ha (u, b) ((allowed_iff g u b).mpr hb)
    obtain ⟨w, hw, _⟩ := connection_ideal_test g κ hκ hRic u b hb
    have heq : w = W (u, b) := ideal_test_unique g u w _ b hb hw.1 hWa
    exact ⟨hWa, heq ▸ hw.2⟩
  refine ⟨W, hm, fun u b hb => hz _ (fun hp => hb ((allowed_iff g u b).mp hp)), hn, he, ?_⟩
  intro Ω _ μ u b hu hb
  have hWm : AEStronglyMeasurable (fun t => W (u t, b t)) μ :=
    (hm.comp_aemeasurable
      (hu.aestronglyMeasurable.prodMk hb.aestronglyMeasurable).aemeasurable).aestronglyMeasurable
  have hui := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hbi := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  have hBi := ((hbi.const_mul 3).add (hui.const_mul (11 * (1 + κ)))).const_mul
    ((Module.finrank ℝ E : ℝ) + 2)
  have hWi : Integrable (fun t => ‖W (u t, b t)‖ ^ 2) μ :=
    hBi.mono' (hWm.norm.pow 2) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hn (u t) (b t))
  have hWlp := (memLp_two_iff_integrable_sq_norm hWm).mpr hWi
  refine ⟨hWlp, ?_, ?_⟩
  · have hi := integral_mono hWi hBi fun t => hn (u t) (b t)
    simp only [Pi.add_apply] at hi
    rw [integral_const_mul, integral_add (hbi.const_mul 3)
      (hui.const_mul (11 * (1 + κ))), integral_const_mul, integral_const_mul] at hi
    exact hi
  · intro hab
    have hNm := (formNorm_continuous g κ hκ hRic).comp_aestronglyMeasurable
      hu.aestronglyMeasurable
    have hNi : Integrable (fun t => ‖formNorm g κ hκ hRic (u t)‖ ^ 2) μ :=
      (hui.const_mul (1 + κ)).mono' (hNm.norm.pow 2) (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (formNorm_spec g κ hκ hRic (u t)).2.2)
    have hNlp := (memLp_two_iff_integrable_sq_norm hNm).mpr hNi
    have hleft := memLp_one_iff_integrable.mp ((scalarMinimalEnergy g).memLp_of_bilin 1 hNlp hb)
    let A := (tensorCovGradL2Compl g 0 1).comp (hodgeToConnectionH1 g)
    have hright := memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 (A.comp_memLp' hu) (A.comp_memLp' hWlp))
    refine ⟨hleft, hright, integral_mono_ae hleft hright ?_⟩
    filter_upwards [hab] with t ht
    exact (he (u t) (b t) ht).2

end DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
end
