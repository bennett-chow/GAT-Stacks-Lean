/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscUpperAverage

/-! # Smooth proper tests for terminal averages -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Pass smooth same-class inequalities to a regular center.
A low constant outside the open bounds the limiting samples
from above in the first passage and from below at T. -/
def nativeDiscSmoothAverageContract : Prop :=
  ∀ {N X : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    [TopologicalSpace X] [ChartedSpace N X] [IsManifold 𝓘(ℂ, N) ∞ X]
    (V : TopologicalSpace.Opens X),
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    ∀ (θ : ℝ → Form N X 2) (f : ℝ → V → ℝ) (H : X → ℝ)
      (T B : ℝ), 0 < T → 0 ≤ B → Measurable H → (∀ y, |H y| ≤ B) →
      (∀ t ∈ Ioo 0 T, Continuous (f t) ∧ ∀ x, |f t x| ≤ B) →
      (∀ x : V, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (H x))) →
      (∀ t ∈ Ioo 0 T,
        ∃ (d : ℝ) (U : ℝ → C^∞⟮𝓘(ℝ, N), X; ℝ⟯), B ≤ d ∧
          (∀ a ∈ Ioc (0 : ℝ) 1, tsupport ⇑(U a) ⊆ V ∧
            (∀ y, |U a y - d| ≤ B + 2) ∧
            IsSemipositive11 (θ t + manifoldDdc J (U a) (U a).contMDiff)) ∧
          ∀ x : V, Tendsto (fun a => U a x - d) (𝓝[>] 0) (𝓝 (f t x))) →
      ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
        (p : V) (γ : Z → X) (K c : ℝ) (r : ℝ → ℝ), Measurable γ →
        Tendsto r (𝓝[<] T) (𝓝 c) →
        (∀ᶠ t in 𝓝[<] T, ∀ w : C^∞⟮𝓘(ℝ, N), X; ℝ⟯,
          IsSemipositive11 (θ t + manifoldDdc J w w.contMDiff) →
          K * w p + r t ≤ ∫ z, w (γ z) ∂μ) →
        K * H p + c ≤ ∫ z, H (γ z) ∂μ

/-- Pass through the cutoff first and the clock second. The intermediate
extension by the lower bound accounts for samples outside the open set. -/
theorem native_disc_smooth_average : nativeDiscSmoothAverageContract := by
  intro N X _ _ _ _ _ _ V
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro θ f H T B hT hB hm hH hf hl hU Z _ μ _ p γ K c r hγ hr hw
  let j := (Subtype.val : V → X)
  let F := fun t => Function.extend j (f t) (fun _ : X => -B)
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have hj : MeasurableEmbedding j :=
    _root_.Topology.IsOpenEmbedding.measurableEmbedding (f := (Subtype.val : V → X))
      V.isOpen.isOpenEmbedding_subtypeVal
  have h₁ (t) (ht : t ∈ Ioo 0 T) : Measurable (F t) :=
    hj.measurable_extend (hf t ht).1.measurable measurable_const
  have h₂ (t) (x : V) : F t x = f t x := hj.injective.extend_apply _ _ x
  have h₃ (t) (x : X) (hx : x ∉ V) : F t x = -B := by
    apply Function.extend_apply'
    rintro ⟨y, rfl⟩
    exact hx y.property
  have h₄ (t) (ht : t ∈ Ioo 0 T) (x : X) : |F t x| ≤ B := by
    by_cases hx : x ∈ V
    · let y : V := ⟨x, hx⟩
      exact (congrArg (fun z : ℝ => |z|) (h₂ t y)).trans_le ((hf t ht).2 y)
    rw [h₃ t x hx, abs_neg, abs_of_nonneg hB]
  have hi : Integrable (fun z => H (γ z)) μ := (integrable_const B).mono'
    (hm.comp hγ).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact hH _)
  refine native_disc_upper_average μ (𝓝[<] T) (fun t z => F t (γ z)) (fun z => H (γ z))
    (fun t => K * f t p + r t) _ B hi (((hl p).const_mul K).add hr) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hT, hw] with t ht hwt
    refine ⟨((h₁ t ht).comp hγ).aestronglyMeasurable, ae_of_all _ fun z => h₄ t ht _, ?_⟩
    obtain ⟨d, U, hd, hu, hlim⟩ := hU t ht
    have hi' : Integrable (fun z => F t (γ z)) μ := (integrable_const B).mono'
      ((h₁ t ht).comp hγ).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact h₄ t ht _)
    refine native_disc_upper_average μ (𝓝[>] 0) (fun a z => U a (γ z) - d)
      (fun z => F t (γ z)) (fun a => K * (U a p - d) + r t) _ (B + 2) hi'
      (((hlim p).const_mul K).add_const (r t)) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
      refine ⟨(((U a).contMDiff.continuous.measurable.comp hγ).sub
        measurable_const).aestronglyMeasurable, ae_of_all _ fun z => (hu a ha).2.1 _, ?_⟩
      let w : C^∞⟮𝓘(ℝ, N), X; ℝ⟯ := U a + ⟨fun _ => -d, contMDiff_const⟩
      have he : manifoldDdc J w w.contMDiff = manifoldDdc J (U a) (U a).contMDiff := by
        have h := manifoldDdc_add J (U a).contMDiff (contMDiff_const (c := -d)) w.contMDiff
        rw [manifoldDdc_const, add_zero] at h
        exact h
      exact hwt w (by rw [he]; exact (hu a ha).2.2)
    refine ae_of_all _ fun z b hb => ?_
    by_cases hz : γ z ∈ V
    · let x : V := ⟨γ z, hz⟩
      exact (hlim x).eventually (gt_mem_nhds ((h₂ t x).symm.trans_lt hb))
    rw [h₃ t _ hz] at hb
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hz ((hu a ha).1 h')), zero_sub]
    exact (neg_le_neg hd).trans_lt hb
  refine ae_of_all _ fun z b hb => ?_
  by_cases hz : γ z ∈ V
  · let x : V := ⟨γ z, hz⟩
    have hx : H x < b := hb
    exact ((hl x).eventually (gt_mem_nhds hx)).mono fun t ht => (h₂ t x).trans_lt ht
  exact Eventually.of_forall fun t =>
    (h₃ t _ hz).trans_lt ((abs_le.mp (hH _)).1.trans_lt hb)

end DifferentialGeometry.PDE.RicciFlow
end
