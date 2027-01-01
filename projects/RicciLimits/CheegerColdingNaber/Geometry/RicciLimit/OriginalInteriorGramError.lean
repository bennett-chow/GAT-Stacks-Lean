/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalAverageRestriction
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! Actual B8 Gram data produce a common vanishing interior error parameter. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Relative volume comparison turns original B8 squared Gram control into
one nonnegative error sequence tending to zero that controls both the Ricci
lower bound and every actual B2 normalized Gram error. No noncollapse is assumed. -/
theorem exists_original_b8_interior_gram_error_sequence
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    {k : ℕ} (q : ∀ i, M i → EuclideanSpace ℝ (Fin k)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i α β, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2)
      (riemannianBallOf (g i) (o i) 8) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i α β, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i))) ∧
      (∀ i α β, IntegrableOn (fun x =>
        ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
          (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2)
        (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) ∧
      ∀ i α β, (∫ x in riemannianBallOf (g i) (o i) 2,
        ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
          (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
        (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) 2) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  intro hGi hG
  let F (i : ℕ) (α β : Fin k) (x : M i) :=
    ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
      (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
  let A (i : ℕ) (α β : Fin k) := (∫ x in riemannianBallOf (g i) (o i) 2,
    F i α β x ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 2)
  have hA (i : ℕ) (α β : Fin k) : 0 ≤ A i α β :=
    div_nonneg (integral_nonneg (fun x => sq_nonneg _)) measureReal_nonneg
  have hsub (i : ℕ) : riemannianBallOf (g i) (o i) 2 ⊆
      riemannianBallOf (g i) (o i) 8 := fun x hx =>
    hx.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 8))
  have hRic8 : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i)
      (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    filter_upwards [hκzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 16))]
      with i hi
    intro x hx v
    have hc : -((1 : ℝ) ^ 2) ≤ -κ i / 16 := by linarith
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Module.finrank ℝ E - 1)))
      (metric_inner_self_nonneg (g i) x v)
    apply hh.trans
    convert hRic i x hx v using 1
    ring
  have hAzero (α β : Fin k) : Tendsto (fun i => A i α β) atTop (𝓝 0) := by
    have hlarge : Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) 8,
        F i α β x ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 8))
        atTop (𝓝 0) := by
      apply squeeze_zero (fun i => div_nonneg (integral_nonneg (fun x => sq_nonneg _))
        measureReal_nonneg) ?_ (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hκzero.pow 2)
      intro i
      have hv := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
        (by norm_num : (0 : ℝ) < 8)
      exact (div_le_iff₀ (ENNReal.toReal_pos hv.1 hv.2)).mpr (hG i α β)
    exact tendsto_normalized_ball_integral_zero_of_larger_ball M g hg o
      zero_le_one (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 8)
      hRic8 (fun i => F i α β) (fun i => hGi i α β) (fun i x => sq_nonneg _) hlarge
  let δ (i : ℕ) := κ i + ∑ α, ∑ β, Real.sqrt (A i α β)
  have hδκ (i : ℕ) : κ i ≤ δ i := by
    dsimp only [δ]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun α _ =>
      Finset.sum_nonneg fun β _ => Real.sqrt_nonneg _)
  have hδ (i : ℕ) : 0 ≤ δ i := (hκ i).trans (hδκ i)
  have hδA (i : ℕ) (α β : Fin k) : Real.sqrt (A i α β) ≤ δ i := by
    have h1 : Real.sqrt (A i α β) ≤ ∑ b, Real.sqrt (A i α b) :=
      Finset.single_le_sum (fun b _ => Real.sqrt_nonneg _) (Finset.mem_univ β)
    have h2 : (∑ b, Real.sqrt (A i α b)) ≤ ∑ a, ∑ b, Real.sqrt (A i a b) :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => Real.sqrt_nonneg _)
        (Finset.mem_univ α)
    exact h1.trans (h2.trans (le_add_of_nonneg_left (hκ i)))
  refine ⟨δ, hδ, ?_, ?_, fun i α β => (hGi i α β).mono_set (hsub i), ?_⟩
  · have hs (α β : Fin k) : Tendsto (fun i => Real.sqrt (A i α β)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using (hAzero α β).sqrt
    have hh := hκzero.add (tendsto_finsetSum Finset.univ fun α _ =>
      tendsto_finsetSum Finset.univ fun β _ => hs α β)
    simpa only [Finset.sum_const_zero, add_zero] using hh
  · intro i x hx v
    have hc : -δ i ≤ -κ i / 16 := by linarith [hδκ i, hκ i]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Module.finrank ℝ E - 1)))
      (metric_inner_self_nonneg (g i) x v)
    apply hh.trans
    convert hRic i x (hsub i hx) v using 1
    ring
  · intro i α β
    have hv := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
      (by norm_num : (0 : ℝ) < 2)
    apply (div_le_iff₀ (ENNReal.toReal_pos hv.1 hv.2)).mp
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (A i α β)) (hδA i α β) 2
    change A i α β ≤ δ i ^ 2
    simpa only [Real.sq_sqrt (hA i α β)] using hh
end DifferentialGeometry
