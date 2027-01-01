/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Gradient

/-!
# Native weak gradients of intrinsic Lipschitz scalars

A bounded intrinsically Lipschitz scalar on a finite-volume smooth manifold
has its canonical Riemannian gradient as a native weak witness. The manifold
need not be compact or complete, and the metric gradient bound is sharp.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma pairing_aestronglyMeasurable_of_intrinsic_lipschitz
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0}
    (hLip : ∀ x y, edist (u x) (u y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    AEStronglyMeasurable (fun x => g.inner x (gradFun g u x) (Y x))
      (riemannianVolumeMeasure I M g) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  have hlocal (a : M) : ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
      AEStronglyMeasurable (fun x => g.inner x (gradFun g u x) (Y x)) (μ.restrict U) := by
    obtain ⟨χ, hχ, hχc, hχone⟩ :=
      DifferentialGeometry.Analysis.exists_bump_nhds (I := I)
        (isCompact_singleton : IsCompact ({a} : Set M))
    have hone : χ =ᶠ[𝓝 a] 1 := by simpa only [nhdsSet_singleton] using hχone
    obtain ⟨U, hUsub, hUopen, haU⟩ := mem_nhds_iff.mp hone
    let X := smoothSmul χ hχ Y
    have hX : HasCompactSupport X := by
      change HasCompactSupport (fun x : M => χ x • (Y x : E))
      exact hχc.smul_right
    have hi :=
      (integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
        g X hX hLip).1
    refine ⟨U, hUopen, haU, hi.aestronglyMeasurable.restrict.congr ?_⟩
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with x hx
    have hχx : χ x = 1 := by simpa only [mem_ofPred_eq, Pi.one_apply] using hUsub hx
    rw [inner_gradFun]
    change mfderiv I 𝓘(ℝ, ℝ) u x (χ x • Y x) = mfderiv I 𝓘(ℝ, ℝ) u x (Y x)
    rw [hχx, one_smul]
  choose U hU haU hlocalU using hlocal
  obtain ⟨s, hs, hcover⟩ := countable_cover_nhds (fun a => (hU a).mem_nhds (haU a))
  let _ := hs.toEncodable
  have hm := AEStronglyMeasurable.iUnion (fun a : s => hlocalU a)
  have hc : (⋃ a : s, U a) = univ := by simpa only [iUnion_subtype] using hcover
  simpa only [hc, Measure.restrict_univ] using hm

/-- A bounded intrinsically Lipschitz scalar on a finite-volume smooth manifold
has its canonical gradient as a native weak witness, with scalar and actual
metric-length `L²` membership and the sharp a.e. gradient bound. -/
theorem intrinsic_lipschitz_weakGradient_memL2
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {u : M → ℝ} {L B : ℝ≥0}
    (hLip : ∀ x y, edist (u x) (u y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y)
    (hB : ∀ x, ‖u x‖₊ ≤ B) :
    HasWeakRiemannianGradLp (I := I) (M := M) g u
        (fun x => (gradFun (I := I) g u x : E)) ∧
      MemLp u 2 (riemannianVolumeMeasure I M g) ∧
      MemLp (fun x => Real.sqrt
        (g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x)))
        2 (riemannianVolumeMeasure I M g) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        Real.sqrt (g.inner x (gradFun (I := I) g u x)
          (gradFun (I := I) g u x)) ≤ (L : ℝ) := by
  have hu : Continuous u := intrinsic_lip_cont g hLip
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt
      (g.inner x (gradFun g u x) (gradFun g u x))) (riemannianVolumeMeasure I M g) :=
    (Real.continuous_sqrt.measurable.comp
      (DifferentialGeometry.Analysis.measurable_inner_gradFun g u u)).aestronglyMeasurable
  have hbound (x : M) : Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)) ≤ (L : ℝ) :=
    grad_norm_le_lip_all g hLip
  refine ⟨⟨pairing_aestronglyMeasurable_of_intrinsic_lipschitz g hLip, ?_⟩,
    MemLp.of_bound hu.aestronglyMeasurable (B : ℝ)
      (Eventually.of_forall fun x => by exact_mod_cast hB x),
    MemLp.of_bound hmeas (L : ℝ) (Eventually.of_forall fun x => ?_),
    Eventually.of_forall hbound⟩
  · intro X hX
    have hi :=
      (integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
        g X hX hLip).2
    calc
      _ = ∫ x, tangentSectionAction X u x ∂riemannianVolumeMeasure I M g := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          simpa only [tangentSectionAction] using inner_gradFun g u x (X x)
      _ = _ := hi
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hbound x

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
