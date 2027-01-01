/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.GaussLemma

/-! # Exact lengths of intrinsic radial geodesics

The speed and length are computed in the actual metric, including the reversed
radial segment used to compare exponential branches. No minimizing claim is made.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The actual speed of the intrinsic radial geodesic equals its launch norm. -/
theorem intrinsicRadial_velocity_enorm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (z : E) (t : ℝ) :
    ‖mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g hEnorm p (normalFrame g p z)) t 1‖ₑ =
      ENNReal.ofReal ‖z‖ := by
  have hn : ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := hEnorm
  rw [hn, intrinsicGeodesic_speedSq_eq g hEnorm p (normalFrame g p z) t,
    normalFrame_sqrt]

/-- Exact length on an arbitrary time interval of an intrinsic radial geodesic. -/
theorem pathELength_intrinsicRadial
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (z : E) (a b : ℝ) :
    Manifold.pathELength I (intrinsicGeodesic g hEnorm p (normalFrame g p z)) a b =
      ENNReal.ofReal ‖z‖ * ENNReal.ofReal (b - a) := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  simp_rw [intrinsicRadial_velocity_enorm]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]

/-- Reversing the unit radial segment preserves its exact length. -/
theorem pathELength_intrinsicRadial_reverse
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (z : E) :
    Manifold.pathELength I
      (fun t : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - t)) 0 1 =
      ENNReal.ofReal ‖z‖ := by
  have h := Manifold.pathELength_comp_of_antitoneOn (I := I)
    (γ := intrinsicGeodesic g hEnorm p (normalFrame g p z))
    (f := fun t : ℝ => 1 - t) zero_le_one
    (fun x _ y _ hxy => sub_le_sub_left hxy 1)
    (by fun_prop)
    ((intrinsicGeodesic_contMDiffOn g hEnorm p (normalFrame g p z)).mdifferentiableOn
      (by simp) |>.mono (subset_univ _))
  simpa only [Function.comp_def, sub_self, sub_zero, pathELength_intrinsicRadial,
    ENNReal.ofReal_one, mul_one] using h

/-- The reversed radial geodesic has the same actual squared metric speed. -/
theorem intrinsicRadial_reverse_speedSq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (z : E) (t : ℝ) :
    let γ := fun s : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - s)
    g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = ‖z‖^2 := by
  let γ := intrinsicGeodesic g hEnorm p (normalFrame g p z)
  let f := fun s : ℝ => 1 - s
  have hγ : MDifferentiable 𝓘(ℝ, ℝ) I γ :=
    (contMDiffOn_univ.mp (intrinsicGeodesic_contMDiffOn g hEnorm p
      (normalFrame g p z))).mdifferentiable (by simp)
  have hf : DifferentiableAt ℝ f t := by dsimp [f]; fun_prop
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t 1 =
      -(1 : TangentSpace 𝓘(ℝ, ℝ) (f t)) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ f t 1 = (-1 : ℝ)
    rw [fderiv_apply_one_eq_deriv]
    exact ((hasDerivAt_id t).const_sub 1).deriv
  change g.inner (γ (f t)) (mfderiv 𝓘(ℝ, ℝ) I (γ ∘ f) t 1)
    (mfderiv 𝓘(ℝ, ℝ) I (γ ∘ f) t 1) = _
  rw [mfderiv_comp t (hγ (f t)) hf.mdifferentiableAt]
  simp only [ContinuousLinearMap.comp_apply, hd, map_neg, neg_apply, neg_neg]
  exact (intrinsicGeodesic_speedSq_eq g hEnorm p (normalFrame g p z) (f t)).trans
    ((normalFrame_inner g p z z).trans (real_inner_self_eq_norm_sq z))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
