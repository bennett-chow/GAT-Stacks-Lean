/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.Regularity
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula

/-! The two local parabolic identities used in the entropy-density calculation.
All curvature and Hessian expressions are the actual metric quantities. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection
  Analysis.Parabolic.Harnack Geometry.Curvature Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

omit [T2Space M] [SigmaCompactSpace M] in
/-- Time differentiation of the actual squared gradient for a jointly smooth
scalar family and a fixed metric. -/
theorem gradientNormSq_hasDerivAt {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (y : M) :
    HasDerivAt (fun s => normGradSqFun g (u s) y)
      (2 * g.inner y (gradFun g (u t) y)
        (gradFun g (fun z => deriv (fun s => u s z) t) y)) t := by
  let D := RealTimeInterval.openInfinite 0 1 (by norm_num)
  have hv := gradientFun_time_deriv (D := D) g u hu ht (x := y)
  have hh := ((g.inner y).hasFDerivAt.comp_hasDerivAt t hv).clm_apply hv
  simp only [gradient_eq_gradFun, Function.comp_def] at hh
  convert hh using 1
  · rfl
  · rw [g.symm y]
    ring

/-- The Li–Yau quantity has the local drift evolution. Unlike a global Li–Yau
estimate, this statement needs no Ricci sign and no compactness. -/
theorem PositiveHeatKernel.liYau_evolution [NeZero (Module.finrank ℝ E)]
    (K : PositiveHeatKernel g) {t : ℝ} (ht : 0 < t) (x y : M) :
    let h := fun s z => Real.log (K.density s x z)
    let q := liYauQuantity g h
    HasDerivAt (fun s => q s y)
      (laplacian (LeviCivita g) g (q t) y +
        2 * g.inner y (gradFun g (h t) y) (gradFun g (q t) y) -
        2 * chartHessFrobeniusSq g (h t) y -
        2 * ricciTensor g y (gradFun g (h t) y) (gradFun g (h t) y)) t := by
  let D := RealTimeInterval.openInfinite 0 1 (by norm_num)
  let hs := fun s (hs : s ∈ D.carrier) => K.spatial_smooth s hs x
  let hl := fun s (hs : s ∈ D.carrier) => K.log_smooth hs x
  let hp := fun s (hs : s ∈ D.carrier) => K.positive s hs x
  have hq := K.liYau_joint_smooth x
  have hqs := fun s (hs : s ∈ D.regular) => spatial_smooth_of_joint hq hs
  have hde (s : ℝ) (hs : s ∈ D.regular) (z : M) :
      HasDerivAt (fun r => K.density r x z) (ΔG g ⟨_, K.spatial_smooth s hs x⟩ z) s :=
    (K.heat_equation s hs x z).congr_deriv
      (laplacian_levi_eq g (K.spatial_smooth s hs x) z)
  have heq := liYauQuantity_evolution_identity (D := D) g
    (fun s z => K.density s x z) (K.joint_smooth x) hs hl hp hde hqs ht y
  have hd := (time_differentiable_of_joint hq ht y).hasDerivAt
  apply hd.congr_deriv
  change deriv (fun s => liYauQuantity g (fun r z => Real.log (K.density r x z)) s y) t -
    ΔG g ⟨_, hqs t (show t ∈ D.regular from ht)⟩ y = _ at heq
  rw [gradient_eq_gradFun, gradient_eq_gradFun,
    ← laplacian_levi_eq g (hqs t (show t ∈ D.regular from ht)) y] at heq
  linarith only [heq]

/-- The squared logarithmic gradient has the same local drift source as the
Li–Yau quantity. This is the fixed-metric Bochner calculation. -/
theorem PositiveHeatKernel.logGradient_evolution [NeZero (Module.finrank ℝ E)]
    (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    let h := fun s z => Real.log (K.density s x z)
    let G := fun s => normGradSqFun g (h s)
    HasDerivAt (fun s => G s y)
      (laplacian (LeviCivita g) g (G t) y +
        2 * g.inner y (gradFun g (h t) y) (gradFun g (G t) y) -
        2 * chartHessFrobeniusSq g (h t) y -
        2 * ricciTensor g y (gradFun g (h t) y) (gradFun g (h t) y)) t := by
  let h := fun s z => Real.log (K.density s x z)
  let G := fun s => normGradSqFun g (h s)
  have hh := K.log_smooth ht x
  have hG := normGradSqFun_contMDiff g hh
  have hL := Δ_g_contMDiff g ⟨_, hh⟩
  have heq : (fun z => deriv (fun s => h s z) t) =
      fun z => ΔG g ⟨_, hh⟩ z + G t z := by
    funext z
    rw [K.log_evolution ht x z, laplacian_levi_eq g hh z]
    rfl
  have hd := gradientNormSq_hasDerivAt (g := g) (u := h) (K.log_joint_smooth x) ht y
  apply hd.congr_deriv
  rw [heq, Geometry.Connection.gradFun_add g (f := ΔG g ⟨_, hh⟩) (h := G t)
    (hL.mdifferentiable (by simp) y)
    (hG.mdifferentiable (by simp) y), map_add]
  have hb := bochner_pointwise_concrete_metric g hh y
  rw [← laplacian_levi_eq g hG y] at hb
  change laplacian (LeviCivita g) g (G t) y = _ at hb
  linarith only [hb]

end CheegerJiangNaber
