/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatEdge

/-! # Projected edge estimates for completed rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Uniform bound on the tests while passing to measurable sources.
The measure for the approximation is the original source volume. -/
def nativeBoundedTestContract (μ : Measure U) : Prop :=
  ∀ (B : ℝ) (f : U → ℝ), 0 ≤ B → AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, |f x| ≤ B) →
    ∃ a : ℕ → U →ᵇ ℝ, (∀ j, ‖a j‖ ≤ B) ∧ (∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (f x))) ∧
      ∀ ν : Measure U, IsFiniteMeasure ν → ν ≪ μ →
        Tendsto (fun j => ∫ x, a j x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) ∧
        Tendsto (fun j => ∫ x, (a j x) ^ 2 ∂ν) atTop (𝓝 (∫ x, (f x) ^ 2 ∂ν))

/-- Same projected distance at regular and completed vertices. -/
def nativeProjectedEdge (μ : Measure U) {X Q : Type*} [MetricSpace Q]
    (p : X → Q) (q : ℝ) (k : X → Lp ℝ 2 μ) : Prop :=
  ∀ (B : ℝ) (f : U → ℝ), 0 ≤ B → AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, |f x| ≤ B) →
    ∀ x y, let d := dist (p x) (p y)
           let ν := fun z => nativeRowMeasure μ (k z)
           ((∫ z, f z ∂ν y) - ∫ z, f z ∂ν x) ^ 2 ≤ d ^ 2 *
             (((∫ z, f z ^ 2 ∂ν x) - (∫ z, f z ∂ν x) ^ 2) / (2 * q) +
               3 * B ^ 2 * d / (2 * q * Real.sqrt (2 * q)))

/-- Transfer the regular bound to the actual measures at all pairs. -/
def nativeCompletedEdgeContract (μ : Measure U) {G X Q : Type*}
    [MetricSpace X] [MetricSpace Q] (i : G → X) (p : X → Q) : Prop :=
  DenseRange i → Continuous p → ∀ (K q : ℝ) (F : G → (U →ᵇ ℝ) → ℝ) (k : X → Lp ℝ 2 μ),
    0 < q → nativeHeatRowFamily μ i K q F k →
    (∀ x y, ∀ f : U →ᵇ ℝ, let d := dist (p (i x)) (p (i y))
      (F y f - F x f) ^ 2 ≤ d ^ 2 * ((F x (f * f) - F x f ^ 2) / (2 * q) +
        3 * ‖f‖ ^ 2 * d / (2 * q * Real.sqrt (2 * q)))) →
    nativeProjectedEdge μ p q k

variable [NormalSpace U]

/-- The subsequence and its norm cap are fixed before changing the measure. -/
theorem native_bounded_test (μ : Measure U) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    nativeBoundedTestContract μ := by
  intro B f hb hm hf
  have hi : MemLp f 2 μ := MemLp.of_bound hm B hf
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp (hd (hi.toLp f))
  choose a ha using hw
  obtain ⟨j, _, hj⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  let g := fun n => (a (j n) ⊔ BoundedContinuousFunction.const U (-B)) ⊓
    BoundedContinuousFunction.const U B
  have hg (n) (x) : |g n x| ≤ B := by
    change |min (max (a (j n) x) (-B)) B| ≤ B
    exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith only [hb]), min_le_right _ _⟩
  have he (n) : ∀ᵐ x ∂μ, w (j n) x = a (j n) x := by
    rw [← ha]
    exact BoundedContinuousFunction.coeFn_toLp 2 μ ℝ _
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    filter_upwards [hj, ae_all_iff.mpr he, hf, hi.coeFn_toLp] with x hx hy hz hu
    rw [hu] at hx
    have hv : Tendsto (fun n => a (j n) x) atTop (𝓝 (f x)) :=
      hx.congr' (Eventually.of_forall hy)
    have h := (hv.max (tendsto_const_nhds (x := -B))).min (tendsto_const_nhds (x := B))
    rw [max_eq_left (abs_le.mp hz).1, min_eq_left (abs_le.mp hz).2] at h
    exact h
  refine ⟨g, fun n => (BoundedContinuousFunction.norm_le hb).mpr (hg n), ht, ?_⟩
  intro ν hν hdν
  have ht' := ht.filter_mono hdν.ae_le
  constructor
  · exact tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (g n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hg n)) ht'
  apply tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
    (fun n => ((g n).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
  · intro n
    apply ae_of_all
    intro x
    change ‖(g n x) ^ 2‖ ≤ B ^ 2
    rw [norm_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg n x) 2
  exact ht'.mono fun x hx => hx.pow 2

omit [NormalSpace U] [BorelSpace U] in
private lemma completed_moments (μ : Measure U) {G X Q : Type*} [MetricSpace X] [MetricSpace Q]
    {i : G → X} {p : X → Q} (hi : DenseRange i) (hp : Continuous p)
    {K q : ℝ} {F : G → (U →ᵇ ℝ) → ℝ} {k : X → Lp ℝ 2 μ}
    (hk : nativeHeatRowFamily μ i K q F k)
    (f : U →ᵇ ℝ) (B : ℝ)
    (h : ∀ x y, let d := dist (p (i x)) (p (i y))
                (F y f - F x f) ^ 2 ≤ d ^ 2 * ((F x (f * f) - F x f ^ 2) / (2 * q) +
                  3 * B ^ 2 * d / (2 * q * Real.sqrt (2 * q)))) :
    ∀ x y, let d := dist (p x) (p y)
           (nativeRowEval μ k f y - nativeRowEval μ k f x) ^ 2 ≤ d ^ 2 *
            ((nativeRowEval μ k (f * f) x - nativeRowEval μ k f x ^ 2) / (2 * q) +
              3 * B ^ 2 * d / (2 * q * Real.sqrt (2 * q))) := by
  have hu : Continuous (nativeRowEval μ k f) := (hk.2.1 f).1
  have hv : Continuous (nativeRowEval μ k (f * f)) := (hk.2.1 (f * f)).1
  have he (a : U →ᵇ ℝ) (x) : nativeRowEval μ k a (i x) = F x a := (hk.2.1 a).2.1 x
  refine hi.induction_on₂ ?_ ?_
  · dsimp only
    apply isClosed_le <;> fun_prop
  intro x y
  dsimp only
  rw [he, he, show nativeRowEval μ k ((f : U → ℝ) * f) (i x) = _ from he (f * f) x]
  exact h x y

/-- Complete the pair first, and then take the two moments along one
sequence capped by the essential bound in the original volume. -/
theorem native_completed_edge (μ : Measure U) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {G X Q : Type*} [MetricSpace X] [MetricSpace Q] (i : G → X) (p : X → Q) :
    nativeCompletedEdgeContract μ i p := by
  intro hi hp K q F k hq hk h B f hb hm hf x y
  obtain ⟨a, ha, _, ht⟩ := native_bounded_test μ B f hb hm hf
  let ν := fun z => nativeRowMeasure μ (k z)
  have hν := native_row_measure μ i K q F k hk
  have hprob (z) : IsProbabilityMeasure (ν z) := (hν z).1
  have hfin (z) : IsFiniteMeasure (ν z) := by
    have h' := hprob z
    infer_instance
  have hl (z) := ht (ν z) (hfin z) (hν z).2.1
  let d := dist (p x) (p y)
  let c := 3 * B ^ 2 * d / (2 * q * Real.sqrt (2 * q))
  have hu := (((hl x).2.sub ((hl x).1.pow 2)).div_const (2 * q)).add_const c
  apply le_of_tendsto_of_tendsto ((((hl y).1.sub (hl x).1).pow 2)) (hu.const_mul (d ^ 2))
  filter_upwards [] with n
  have he (z) (g : U → ℝ) : (∫ t, g t ∂ν z) = nativeRowEval μ k g z := (hν z).2.2.2.1 g
  have hs : (∫ t, a n t ^ 2 ∂ν x) = nativeRowEval μ k (a n * a n) x := by
    simp_rw [sq]
    exact he x (a n * a n)
  rw [hs, he, he]
  apply completed_moments μ hi hp hk (a n) B _ x y
  intro z w
  refine (h z w (a n)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))) (sq_nonneg _))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha n) 2) (by norm_num))
    dist_nonneg

end DifferentialGeometry.PDE.RicciFlow
end
