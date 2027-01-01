import DifferentialGeometry.Analysis.Integration.Measure.SublevelVolume
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! Vanishing of derivatives almost everywhere on fixed level sets for manifold volume. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Topology.Morse

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On each fixed level set, the differential of a smooth scalar vanishes
volume-almost everywhere. The level itself can be critical and have positive volume. -/
theorem ae_mfderiv_eq_zero_on_level (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (a : ℝ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, f x = a → mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
  let U : TopologicalSpace.Opens M :=
    ⟨{x | 0 < normGradSqFun g f x}, isOpen_lt continuous_const (normGradSqFun_continuous g hf)⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let fU := fun x : U => f x.1
  have hfU : ContMDiff I 𝓘(ℝ, ℝ) ∞ fU := hf.comp (contMDiff_subtype_val (I := I) (U := U))
  have hreg (x : U) (_ : fU x = a) : ¬ IsCriticalPointAt I fU x := by
    intro hz
    have hzero : mfderiv I 𝓘(ℝ, ℝ) f x.1 = 0 := by
      ext v
      have hder := mfderiv_comp (I := I) (I' := I) (f := (Subtype.val : U → M))
        (g := f) x (hf.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt (by simp))
      change mfderiv I 𝓘(ℝ, ℝ) (f ∘ Subtype.val) x = 0 at hz
      rw [hder] at hz
      have hv := congrArg (fun A : TangentSpace I x →L[ℝ] ℝ => A v) hz
      change mfderiv I 𝓘(ℝ, ℝ) f x.1 (mfderiv I I Subtype.val x v) = 0 at hv
      exact (congrArg (mfderiv I 𝓘(ℝ, ℝ) f x.1)
        (mfderiv_subtype_val_apply (I := I) U x v)).symm.trans hv
    exact (show 0 < normGradSqFun g f x.1 from x.property).ne'
      ((normGradSqFun_eq_zero_iff).mpr hzero)
  have hz := riemannianVolumeMeasure_levelSet_eq_zero I (g.restrictOpen U) fU a hfU hreg
  let S := {x : M | f x = a}
  have hS : MeasurableSet S := (isClosed_eq hf.continuous continuous_const).measurableSet
  have hmap := congrArg (fun τ : Measure M => τ S) (map_riemannianVolumeMeasure_restrictOpen g U)
  change (Measure.map (Subtype.val : U → M) _ S) = (riemannianVolumeMeasure I M g).restrict U S
    at hmap
  rw [Measure.map_apply continuous_subtype_val.measurable hS, Measure.restrict_apply hS] at hmap
  have hnull : riemannianVolumeMeasure I M g (S ∩ U) = 0 := hmap.symm.trans hz
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hxa
  apply normGradSqFun_eq_zero_iff.mp
  apply le_antisymm _ (normGradSqFun_nonneg g f x)
  exact not_lt.mp (fun hpos => hx ⟨hxa, hpos⟩)

end DifferentialGeometry
