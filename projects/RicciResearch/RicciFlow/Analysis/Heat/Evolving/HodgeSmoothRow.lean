/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeAdjointSmoothImage
import RicciFlow.Analysis.Heat.Evolving.HodgeSobolevEvaluation
import RicciFlow.Analysis.Heat.Evolving.HodgeComposition
import RicciFlow.Analysis.Sobolev.CovariantL2Pairing
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Smooth covector rows of the actual one-form heat propagator, constructed
by splitting the time interval and applying the actual adjoint smoothing. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every terminal point and direction has a unique smooth initial covector
field representing directional evaluation of the actual Hodge propagator.
The pairing uses the actual initial Riemannian volume and metric. No heat
kernel, row regularity or representation formula is assumed. -/
theorem exists_unique_smooth_oneFormHeatRow (x : M) (v : TangentSpace I x) :
    ∃! θ : Tensor0SField (I := I) (M := M) ∞ 1,
      ∀ η : Tensor0SField (I := I) (M := M) ∞ 1,
        (∫ y, inner0S (g s) y 1 (θ y) (η y) ∂riemannianVolumeMeasure I M (g s)) =
          oneFormHeatMap g hst hg hflow η x (fun _ => v) := by
  let r := (s + t) / 2
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hl : Icc s r ⊆ Icc s t := Icc_subset_Icc le_rfl hrt.le
  have hr : Icc r t ⊆ Icc s t := Icc_subset_Icc hsr.le le_rfl
  have hgl := hg.mono (prod_mono Subset.rfl hl)
  have hgr := hg.mono (prod_mono Subset.rfl hr)
  have hfl := fun a ha x v w => (hflow a (hl ha) x v w).mono hl
  have hfr := fun a ha x v w => (hflow a (hr ha) x v w).mono hr
  obtain ⟨Φ, hΦ, _⟩ := exists_unique_oneFormHeatEvaluationL2 g hrt hgr hfr x v
  let Z := (InnerProductSpace.toDual ℝ (TensorL2 0 1 (g r))).symm Φ
  obtain ⟨θ, hθ, _⟩ := oneFormHeatL2_adjoint_has_unique_smooth_representative
    g hsr hgl hfl Z
  have hpair (S : SmoothCcTensor (g s) 0 1) :
      ⟪SmoothCcTensor.toL2 (compactCovariantTensor (g s) θ), SmoothCcTensor.toL2 S⟫_ℝ =
        oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) S) x (fun _ => v) := by
    rw [hθ, ContinuousLinearMap.adjoint_inner_left, oneFormHeatL2_toL2]
    rw [show Z = (InnerProductSpace.toDual ℝ (TensorL2 0 1 (g r))).symm Φ from rfl,
      InnerProductSpace.toDual_symm_apply, hΦ, compactTensorToCovariant_compactCovariantTensor]
    have hc := congrArg
      (fun A : Tensor0SField (I := I) (M := M) ∞ 1 →ₗ[ℝ]
        Tensor0SField (I := I) (M := M) ∞ 1 => A (compactTensorToCovariant (g s) S))
      (oneFormHeatMap_comp g hst hg hflow hsr hrt)
    exact congrArg (fun η : Tensor0SField (I := I) (M := M) ∞ 1 => η x (fun _ => v)) hc
  have hrep (η : Tensor0SField (I := I) (M := M) ∞ 1) :
      (∫ y, inner0S (g s) y 1 (θ y) (η y) ∂riemannianVolumeMeasure I M (g s)) =
        oneFormHeatMap g hst hg hflow η x (fun _ => v) := by
    have h := hpair (compactCovariantTensor (g s) η)
    simpa only [inner_toL2_eq_integral_inner0S,
      compactTensorToCovariant_compactCovariantTensor] using h
  refine ⟨θ, hrep, fun ζ hζ => ?_⟩
  have he : SmoothCcTensor.toL2 (compactCovariantTensor (g s) ζ) =
      SmoothCcTensor.toL2 (compactCovariantTensor (g s) θ) := by
    apply ext_inner_right ℝ
    intro U
    refine SmoothCcTensor.denseRange_toL2.induction_on U ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)
    · intro S
      rw [inner_toL2_eq_integral_inner0S, compactTensorToCovariant_compactCovariantTensor,
        hζ, hpair]
  have he' := SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq _ _ he
  have h := congrArg (compactTensorToCovariant (g s)) he'
  simpa only [compactTensorToCovariant_compactCovariantTensor] using h

end RicciFlow.Analysis.Heat.Evolving
