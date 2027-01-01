/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeTraceWeakTests

/-!
# Two-time scalar trace and duality

Restart the same named homogeneous relative scalar evolution at any nonnegative
time. Its actual native time-Lp realization satisfies fixed-test duality and the
full primitive-test boundary identity with terminal-minus-initial terms, in both
restricted and oriented integral forms. Equal nonzero endpoints remain valid at
zero elapsed time; rough scalar L2 data are not assigned native H1 endpoints.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Complete two-time native trace/duality contract on the local clock.
The first block identifies the named trajectory and its fixed native-test law.
The second block gives the full boundary law for genuine primitive test data. -/
def ScalarRelativeTwoTimeTraceDualityFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let Q := scalarRelativeFormDomain g D
  let K := scalarRelativeL2Domain g D
  let F := scalarRelativeToL2 g D
  let Z := scalarRelativeL2Evolution g D
  (∀ (s T : NNReal) (f : K),
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let Φ : NNReal → K := fun r => Z (s + r) f
    let w : Lp Q 2 ν := scalarRelativeTimeEvolution g D T (Z s f)
    Continuous Φ ∧ Φ 0 = Z s f ∧ Φ T = Z (s + T) f ∧
    (∀ r : NNReal, Φ r = Z r (Z s f)) ∧
    (∀ᵐ r ∂ν, F (w r) = Φ (Real.toNNReal r)) ∧
    ‖w‖ ≤ Real.sqrt ((T : ℝ) + 1 / 2) * ‖Z s f‖ ∧
    (∀ c : Q, F c = Z s f →
      ∀ᵐ r ∂ν, w r = scalarRelativeEvolution g D (Real.toNNReal r) c) ∧
    (∀ c : Q, F c = f →
      ∀ᵐ r ∂ν, w r =
        scalarRelativeEvolution g D (s + Real.toNNReal r) c) ∧
    (∀ z : Lp Q 2 ν,
      (∀ᵐ r ∂ν, F (z r) = Φ (Real.toNNReal r)) → z = w) ∧
    (∀ c : Q,
      Integrable (fun r => scalarMinimalEnergy g (w r) c) ν ∧
      ⟪Z (s + T) f, F c⟫_ℝ - ⟪Z s f, F c⟫_ℝ =
        -(∫ r, scalarMinimalEnergy g (w r) c ∂ν) ∧
      IntervalIntegrable (fun r => scalarMinimalEnergy g (w r) c)
        volume 0 (T : ℝ) ∧
      ⟪Z (s + T) f, F c⟫_ℝ - ⟪Z s f, F c⟫_ℝ =
        -(∫ r in (0 : ℝ)..(T : ℝ), scalarMinimalEnergy g (w r) c))) ∧
  (∀ s T : NNReal,
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    ∀ (a b : Q) (u du : Lp Q 2 ν),
      ScalarRelativeTimeTracePair g D T a b u du →
      let U : ℝ → Q := fun r => a + ∫ q in (0 : ℝ)..r, du q
      ContinuousOn U (Icc (0 : ℝ) (T : ℝ)) ∧ U 0 = a ∧ U T = b ∧
      (T = 0 → a = b ∧ u = 0 ∧ du = 0) ∧
      ∀ f : K,
        let w : Lp Q 2 ν := scalarRelativeTimeEvolution g D T (Z s f)
        Integrable (fun r => ⟪Z (s + Real.toNNReal r) f, F (du r)⟫_ℝ) ν ∧
        Integrable (fun r => scalarMinimalEnergy g (w r) (u r)) ν ∧
        (∫ r, ⟪Z (s + Real.toNNReal r) f, F (du r)⟫_ℝ ∂ν) =
          (∫ r, scalarMinimalEnergy g (w r) (u r) ∂ν) +
            ⟪Z (s + T) f, F b⟫_ℝ - ⟪Z s f, F a⟫_ℝ ∧
        IntervalIntegrable (fun r =>
          ⟪Z (s + Real.toNNReal r) f, F (du r)⟫_ℝ) volume 0 (T : ℝ) ∧
        IntervalIntegrable (fun r => scalarMinimalEnergy g (w r) (u r))
          volume 0 (T : ℝ) ∧
        (∫ r in (0 : ℝ)..(T : ℝ),
          ⟪Z (s + Real.toNNReal r) f, F (du r)⟫_ℝ) =
          (∫ r in (0 : ℝ)..(T : ℝ), scalarMinimalEnergy g (w r) (u r)) +
            ⟪Z (s + T) f, F b⟫_ℝ - ⟪Z s f, F a⟫_ℝ)

private lemma restart (g : SmoothRiemannianMetric I M) (D : Set M)
    (s r : NNReal) (f : scalarRelativeL2Domain g D) :
    scalarRelativeL2Evolution g D (s + r) f =
      scalarRelativeL2Evolution g D r (scalarRelativeL2Evolution g D s f) := by
  rw [add_comm s r, scalarRelativeL2Evolution_add]
  rfl

private lemma slab_integral (T : NNReal) (h : ℝ → ℝ) :
    (∫ r, h r ∂volume.restrict (Icc (0 : ℝ) (T : ℝ))) =
      ∫ r in (0 : ℝ)..(T : ℝ), h r :=
  integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le T.coe_nonneg).symm

/-- The same named relative evolution satisfies the full two-time trace/duality
contract for its native time-Lp realization and actual primitive test endpoints. -/
theorem scalarRelativeTwoTimeTraceDuality
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativeTwoTimeTraceDualityFullProp g D := by
  unfold ScalarRelativeTwoTimeTraceDualityFullProp
  intro Q K F Z
  constructor
  · intro s T f ν Φ w
    have hr (r : NNReal) : Φ r = Z r (Z s f) := restart g D s r f
    have hae : ∀ᵐ r ∂ν, F (w r) = Φ (Real.toNNReal r) := by
      filter_upwards [scalarRelativeTimeEvolution_realizes g D T (Z s f)] with r h
      exact h.trans (hr (Real.toNNReal r)).symm
    refine ⟨(continuous_scalarRelativeL2Evolution g D f).comp
      (continuous_const.add continuous_id), by simp only [Φ, add_zero], rfl, hr, hae,
      (scalarRelativeTimeEvolution g D T).le_of_opNorm_le
        (norm_scalarRelativeTimeEvolution_le g D T) (Z s f), ?_, ?_, ?_, ?_⟩
    · intro c hc
      change ∀ᵐ r ∂ν, scalarRelativeTimeEvolution g D T (Z s f) r = _
      rw [← hc]
      exact scalarRelativeTimeEvolution_ae_native g D T c
    · intro c hc
      filter_upwards [hae] with r h
      apply scalarRelativeToL2_injective g D
      exact h.trans (by
        change scalarRelativeL2Evolution g D (s + Real.toNNReal r) f = _
        rw [← hc, scalarRelativeL2Evolution_apply_scalarRelativeToL2])
    · intro z hz
      apply scalarRelativeTimeEvolution_unique g D T (Z s f) z
      filter_upwards [hz] with r h
      exact h.trans (hr (Real.toNNReal r))
    · intro c
      obtain ⟨hi, he⟩ := scalarRelativeTimeEvolution_weak_identity g D T (Z s f) c
      rw [← restart g D s T f] at he
      refine ⟨hi, he,
        (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mpr hi, ?_⟩
      rw [← slab_integral]
      exact he
  · intro s T ν a b u du hp U
    obtain ⟨hc, h0, hT, hz, hw⟩ := scalarRelativeTraceWeakIdentity g D T a b u du hp
    refine ⟨hc, h0, hT, hz, ?_⟩
    intro f w
    obtain ⟨hi, he, hbalance⟩ := hw (Z s f)
    have hi' : Integrable (fun r => ⟪Z (s + Real.toNNReal r) f, F (du r)⟫_ℝ) ν := by
      simpa only [Z, F, ν, restart] using hi
    have hb : (∫ r, ⟪Z (s + Real.toNNReal r) f, F (du r)⟫_ℝ ∂ν) =
        (∫ r, scalarMinimalEnergy g (w r) (u r) ∂ν) +
          ⟪Z (s + T) f, F b⟫_ℝ - ⟪Z s f, F a⟫_ℝ := by
      simpa only [Z, F, ν, w, restart] using hbalance
    refine ⟨hi', he, hb,
      (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mpr hi',
      (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mpr he, ?_⟩
    rw [← slab_integral, ← slab_integral]
    exact hb

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
