module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The `W_1`-Wasserstein distance via the Lipschitz dual formula

This file formalizes the definition of the `W_1`-Wasserstein distance used by Bamler,
*Entropy and heat kernel bounds on a Ricci flow background*, arXiv:2008.07093v3,
Section 2.4, equation `(eq_d_W1_def)`:

`d^g_{W_1}(μ₁, μ₂) = sup_f (∫ f dμ₁ - ∫ f dμ₂)`,

where the supremum is over all bounded `1`-Lipschitz functions `f : M → ℝ`.  We work on an
arbitrary (pseudo)metric space with its Borel σ-algebra and take values in `ℝ≥0∞`, so that
infinite distances are allowed exactly as in Bamler's remark after the definition.

The definition is the dual one, not the coupling one.  The equality with the coupling
definition (Kantorovich--Rubinstein) is *not* assumed; it is recorded as a statement in the
report.  The file also provides the equivalent absolute-value form of the supremum, which is
what makes symmetry and the triangle inequality immediate.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace DifferentialGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- A bounded real-valued `1`-Lipschitz function on a pseudometric space.  This is the test
class in Bamler's dual definition of `W_1` (arXiv:2008.07093v3, §2.4). -/
structure BoundedOneLipschitz (X : Type*) [PseudoMetricSpace X] where
  /-- The underlying function. -/
  toFun : X → ℝ
  /-- The function is `1`-Lipschitz. -/
  lipschitz : LipschitzWith 1 toFun
  /-- The function is bounded; the bound is kept explicit and nonnegative. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |toFun x| ≤ C

namespace BoundedOneLipschitz

instance : CoeFun (BoundedOneLipschitz X) (fun _ => X → ℝ) :=
  ⟨BoundedOneLipschitz.toFun⟩

@[ext]
theorem ext {f g : BoundedOneLipschitz X} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f hf bf =>
    cases g with
    | mk g hg bg =>
      simp only at h
      have hfg : f = g := funext h
      subst hfg
      rfl

/-- The zero test function. -/
def zero : BoundedOneLipschitz X where
  toFun := fun _ => 0
  lipschitz := LipschitzWith.const' 0
  bound := ⟨0, le_rfl, fun _ => by simp⟩

/-- The pointwise negation of a test function.  This is the reason the supremum of the signed
differences equals the supremum of their absolute values. -/
def neg (f : BoundedOneLipschitz X) : BoundedOneLipschitz X where
  toFun := fun x => -f x
  lipschitz := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, neg_sub_neg, abs_neg,
      abs_sub_comm] using f.lipschitz.dist_le_mul x y
  bound := by
    obtain ⟨C, hC, h⟩ := f.bound
    exact ⟨C, hC, fun x => by simpa using h x⟩

@[simp]
theorem zero_apply (x : X) : (zero : BoundedOneLipschitz X) x = 0 := rfl

@[simp]
theorem neg_apply (f : BoundedOneLipschitz X) (x : X) : f.neg x = -f x := rfl

end BoundedOneLipschitz


/-- The bounded `1`-Lipschitz function `z ↦ min (dist z x) (dist x y)`.  It is the test
function used to prove `W_1(δ_x, δ_y) = d(x,y)` from the dual definition. -/
def boundedDist (x y : X) : BoundedOneLipschitz X where
  toFun := fun z => min (dist z x) (dist x y)
  lipschitz := (LipschitzWith.dist_left x).min_const (dist x y)
  bound := ⟨dist x y, dist_nonneg, fun z => by
    rw [abs_of_nonneg (le_min dist_nonneg dist_nonneg)]
    exact min_le_right _ _⟩

@[simp]
theorem boundedDist_apply_self (x y : X) : boundedDist x y x = 0 := by
  simp [boundedDist]

@[simp]
theorem boundedDist_apply_right (x y : X) : boundedDist x y y = dist x y := by
  simp [boundedDist, dist_comm]

section Integral

variable [MeasurableSpace X]

/-- The signed integral pairing `∫ f dμ - ∫ f dν` of a bounded `1`-Lipschitz test function. -/
noncomputable def lipschitzIntegralDiff (μ ν : ProbabilityMeasure X)
    (f : BoundedOneLipschitz X) : ℝ :=
  (∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)

/-- The `W_1`-Wasserstein distance in Bamler's Lipschitz dual form
(arXiv:2008.07093v3, §2.4, `(eq_d_W1_def)`), with values in `ℝ≥0∞` so that infinite
distances are allowed. -/
noncomputable def wassersteinOne (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨆ f : BoundedOneLipschitz X, ENNReal.ofReal (lipschitzIntegralDiff μ ν f)

@[simp]
theorem lipschitzIntegralDiff_self (μ : ProbabilityMeasure X) (f : BoundedOneLipschitz X) :
    lipschitzIntegralDiff μ μ f = 0 := by
  simp [lipschitzIntegralDiff]

theorem lipschitzIntegralDiff_neg (μ ν : ProbabilityMeasure X)
    (f : BoundedOneLipschitz X) :
    lipschitzIntegralDiff μ ν f.neg = -lipschitzIntegralDiff μ ν f := by
  simp only [lipschitzIntegralDiff, BoundedOneLipschitz.neg_apply, integral_neg]
  ring

theorem lipschitzIntegralDiff_comm (μ ν : ProbabilityMeasure X)
    (f : BoundedOneLipschitz X) :
    lipschitzIntegralDiff ν μ f = -lipschitzIntegralDiff μ ν f := by
  simp only [lipschitzIntegralDiff]
  ring

/-- The absolute-value form of Bamler's dual supremum.  It is equal to the signed supremum
because the class of bounded `1`-Lipschitz functions is closed under negation. -/
theorem wassersteinOne_eq_iSup_abs (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν =
      ⨆ f : BoundedOneLipschitz X,
        ENNReal.ofReal |lipschitzIntegralDiff μ ν f| := by
  apply le_antisymm
  · refine iSup_le fun f => ?_
    exact (ENNReal.ofReal_le_ofReal (le_abs_self (lipschitzIntegralDiff μ ν f))).trans
      (le_iSup (fun g : BoundedOneLipschitz X =>
        ENNReal.ofReal |lipschitzIntegralDiff μ ν g|) f)
  · refine iSup_le fun f => ?_
    have hf : ENNReal.ofReal (lipschitzIntegralDiff μ ν f) ≤ wassersteinOne μ ν := by
      simpa only [wassersteinOne] using
        (le_iSup (fun f : BoundedOneLipschitz X =>
          ENNReal.ofReal (lipschitzIntegralDiff μ ν f)) f)
    have hnf : ENNReal.ofReal (-lipschitzIntegralDiff μ ν f) ≤ wassersteinOne μ ν := by
      simpa only [wassersteinOne, lipschitzIntegralDiff_neg] using
        (le_iSup (fun g : BoundedOneLipschitz X =>
          ENNReal.ofReal (lipschitzIntegralDiff μ ν g)) f.neg)
    rw [abs_eq_max_neg, ENNReal.ofReal_max]
    exact max_le hf hnf

@[simp]
theorem wassersteinOne_self (μ : ProbabilityMeasure X) : wassersteinOne μ μ = 0 := by
  simp [wassersteinOne]

theorem wassersteinOne_comm (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν = wassersteinOne ν μ := by
  rw [wassersteinOne_eq_iSup_abs, wassersteinOne_eq_iSup_abs]
  refine iSup_congr fun f => ?_
  rw [lipschitzIntegralDiff_comm, abs_neg]

theorem wassersteinOne_triangle (μ ν κ : ProbabilityMeasure X) :
    wassersteinOne μ κ ≤ wassersteinOne μ ν + wassersteinOne ν κ := by
  rw [wassersteinOne_eq_iSup_abs μ κ]
  refine iSup_le fun f => ?_
  have h_abs : |lipschitzIntegralDiff μ κ f| ≤
      |lipschitzIntegralDiff μ ν f| + |lipschitzIntegralDiff ν κ f| := by
    have h := abs_add_le (lipschitzIntegralDiff μ ν f) (lipschitzIntegralDiff ν κ f)
    simpa only [lipschitzIntegralDiff, sub_add_sub_cancel] using h
  calc
    ENNReal.ofReal |lipschitzIntegralDiff μ κ f| ≤
        ENNReal.ofReal (|lipschitzIntegralDiff μ ν f| +
          |lipschitzIntegralDiff ν κ f|) := ENNReal.ofReal_le_ofReal h_abs
    _ = ENNReal.ofReal |lipschitzIntegralDiff μ ν f| +
        ENNReal.ofReal |lipschitzIntegralDiff ν κ f| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ wassersteinOne μ ν + wassersteinOne ν κ := by
      rw [wassersteinOne_eq_iSup_abs μ ν, wassersteinOne_eq_iSup_abs ν κ]
      gcongr
      · exact le_iSup (fun g : BoundedOneLipschitz X =>
          ENNReal.ofReal |lipschitzIntegralDiff μ ν g|) f
      · exact le_iSup (fun g : BoundedOneLipschitz X =>
          ENNReal.ofReal |lipschitzIntegralDiff ν κ g|) f

end Integral


section Borel

variable [MeasurableSpace X] [BorelSpace X]

/-- A bounded `1`-Lipschitz function is integrable against every finite measure; this is the
form used for probability measures below. -/
theorem BoundedOneLipschitz.integrable (f : BoundedOneLipschitz X) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, _hC, h⟩ := f.bound
  refine Integrable.of_bound (f.lipschitz.continuous.measurable.aestronglyMeasurable) C ?_
  filter_upwards with x
  simpa only [Real.norm_eq_abs] using h x

/-- Integrals of a bounded `1`-Lipschitz function against a Dirac probability measure. -/
@[simp]
theorem integral_boundedOneLipschitz_dirac (f : BoundedOneLipschitz X) (x : X) :
    ∫ z, f z ∂(diracProba x : Measure X) = f x := by
  simpa only [diracProba, ProbabilityMeasure.coe_mk] using
    integral_dirac' (fun z => f z) x
      (f.lipschitz.continuous.measurable.stronglyMeasurable)

/-- The `W_1`-distance between two Dirac measures is the distance of their base points.  This is
the model computation used by Bamler after Lemma 2.7 of arXiv:2008.07093v3. -/
theorem wassersteinOne_diracProba (x y : X) :
    wassersteinOne (diracProba x) (diracProba y) = ENNReal.ofReal (dist x y) := by
  apply le_antisymm
  · rw [wassersteinOne_eq_iSup_abs]
    refine iSup_le fun f => ?_
    rw [lipschitzIntegralDiff, integral_boundedOneLipschitz_dirac,
      integral_boundedOneLipschitz_dirac]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using f.lipschitz.dist_le_mul x y)
  · rw [wassersteinOne_eq_iSup_abs]
    have hD : |lipschitzIntegralDiff (diracProba x) (diracProba y) (boundedDist x y)| =
        dist x y := by
      rw [lipschitzIntegralDiff, integral_boundedOneLipschitz_dirac,
        integral_boundedOneLipschitz_dirac, boundedDist_apply_self,
        boundedDist_apply_right, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    rw [← hD]
    exact le_iSup (fun f : BoundedOneLipschitz X =>
      ENNReal.ofReal |lipschitzIntegralDiff (diracProba x) (diracProba y) f|)
      (boundedDist x y)

/-- The statement that the `W_1`-distance separates Borel probability measures on a compact
metric space: `W_1(μ,ν) = 0 → μ = ν`.  This is the positive-definiteness part of Bamler's
remark that `d^g_{W_1}` is a metric.  It is recorded as a proposition because the proof needs
the fact that bounded Lipschitz functions are uniformly dense in continuous functions on a
compact metric space; see `the project notes`. -/
def WassersteinOneSeparatesMeasuresStatement (X : Type*) [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] : Prop :=
  ∀ μ ν : ProbabilityMeasure X, wassersteinOne μ ν = 0 → μ = ν

/-- A pseudometric space has finite diameter if all distances are bounded by a nonnegative
constant. -/
def HasFiniteDiameter (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : X, dist x y ≤ D

/-- The real-valued `W_1`-distance, defined as the coercion of the `ℝ≥0∞`-valued distance.
On a space of finite diameter it is finite (see `wassersteinOne_lt_top_of_finiteDiameter`). -/
noncomputable def wassersteinOneReal (μ ν : ProbabilityMeasure X) : ℝ :=
  (wassersteinOne μ ν).toReal

/-- On a nonempty pseudometric space of finite diameter, the `ℝ≥0∞`-valued `W_1`-distance is
finite.  The constant `2D` is not sharp; only finiteness is asserted. -/
theorem wassersteinOne_lt_top_of_finiteDiameter [Nonempty X]
    (h : HasFiniteDiameter X) (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν < ⊤ := by
  obtain ⟨D, hD, hxy⟩ := h
  rw [wassersteinOne_eq_iSup_abs]
  refine iSup_lt_iff.mpr ⟨ENNReal.ofReal (2 * D), ENNReal.ofReal_lt_top, ?_⟩
  intro f
  refine ENNReal.ofReal_le_ofReal ?_
  let x₀ : X := Classical.choice inferInstance
  have hsub (ρ : ProbabilityMeasure X) :
      ∫ x, (f x - f x₀) ∂(ρ : Measure X) = ∫ x, f x ∂ρ - f x₀ := by
    rw [integral_sub (f.integrable (ρ : Measure X)) (integrable_const _), integral_const]
    simp [Measure.real_def]
  have hbound (ρ : ProbabilityMeasure X) :
      ‖∫ x, (f x - f x₀) ∂(ρ : Measure X)‖ ≤ D := by
    have hg : ∀ᵐ x ∂(ρ : Measure X), ‖f x - f x₀‖ ≤ D := by
      filter_upwards with x
      rw [Real.norm_eq_abs]
      have hdist : |f x - f x₀| ≤ dist x x₀ := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
          f.lipschitz.dist_le_mul x x₀
      exact hdist.trans (hxy x x₀)
    calc
      ‖∫ x, (f x - f x₀) ∂(ρ : Measure X)‖ ≤ D * (ρ : Measure X).real Set.univ :=
        norm_integral_le_of_norm_le_const hg
      _ = D := by simp [Measure.real_def]
  have hDdiff : lipschitzIntegralDiff μ ν f =
      (∫ x, (f x - f x₀) ∂(μ : Measure X)) -
        ∫ x, (f x - f x₀) ∂(ν : Measure X) := by
    rw [lipschitzIntegralDiff, hsub μ, hsub ν]
    ring
  rw [hDdiff]
  calc
    |(∫ x, (f x - f x₀) ∂(μ : Measure X)) -
        ∫ x, (f x - f x₀) ∂(ν : Measure X)| ≤
        ‖∫ x, (f x - f x₀) ∂(μ : Measure X)‖ +
          ‖∫ x, (f x - f x₀) ∂(ν : Measure X)‖ := by
      have htri : |(∫ x, (f x - f x₀) ∂(μ : Measure X)) -
          ∫ x, (f x - f x₀) ∂(ν : Measure X)| ≤
          |∫ x, (f x - f x₀) ∂(μ : Measure X)| +
            |∫ x, (f x - f x₀) ∂(ν : Measure X)| := by
        have h := abs_add_le (∫ x, (f x - f x₀) ∂(μ : Measure X))
          (-(∫ x, (f x - f x₀) ∂(ν : Measure X)))
        simpa only [sub_eq_add_neg, abs_neg] using h
      simpa only [Real.norm_eq_abs] using htri
    _ ≤ D + D := add_le_add (hbound μ) (hbound ν)
    _ = 2 * D := by ring

end Borel

end DifferentialGeometry
