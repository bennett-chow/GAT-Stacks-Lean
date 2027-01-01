/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! # Intrinsic and coordinate Hessians at actual critical points

The scalar differential is the actual manifold derivative. At a critical point,
the Levi-Civita Hessian equals the ordinary coordinate Hessian, transported by the
canonical centered chart tangent equivalence. The Christoffel correction vanishes
because of criticality; no Hessian identity is supplied as an assumption.
-/

noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Vanishing of the actual scalar differential is equivalent to vanishing of
the actual differential in the centered chart. -/
theorem mvfderiv_eq_zero_iff_centered_chart {f : M → ℝ} {x : M}
    (hf : MDiffAt f x) :
    mvfderiv I f x = 0 ↔ fderiv ℝ (scalarOnE (I := I) x f) (extChartAt I x x) = 0 := by
  have hx : extChartAt I x x ∈ interior (extChartAt I x).target := by
    rw [IsOpen.interior_eq (isOpen_extChartAt_target (I := I) x)]
    exact (extChartAt I x).map_source (mem_extChartAt_source x)
  have he (v : TangentSpace I x) :=
    mfderiv_scalar_eq_chart_fderiv I x f (mem_chart_source H x) hx hf v
  simp only [trivToE_self_eq_centeredChartTangentEquiv] at he
  constructor
  · intro h
    ext w
    obtain ⟨v, rfl⟩ := (centeredChartTangentEquiv (I := I) x).surjective w
    change fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)
      (centeredChartTangentEquiv (I := I) x v) = 0
    simpa only [ContinuousLinearEquiv.coe_coe, h, zero_apply] using
      (he v).symm
  · intro h
    ext v
    rw [he]
    change fderiv ℝ (scalarOnE (I := I) x f) (extChartAt I x x)
      (centeredChartTangentEquiv (I := I) x v) = 0
    rw [h]
    rfl

omit [T2Space M] in
private theorem chart_second_partial_eq_hessian {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    chartIteratedPartialDeriv (I := I) x f i j (extChartAt I x x) =
      fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x)
        (chartModelBasis E i) (chartModelBasis E j) := by
  have hs := (scalarOnE_contDiffOn (I := I) x hf).contDiffAt
    ((isOpen_extChartAt_target (I := I) x).mem_nhds
      ((extChartAt I x).map_source (mem_extChartAt_source x)))
  have hd := (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  let L := ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E j)
  have h := (L.hasFDerivAt.comp (extChartAt I x x) hd.hasFDerivAt).fderiv
  exact congrArg (fun A => A (chartModelBasis E i)) h

/-- At an actual critical point, the intrinsic Hessian is the pullback of the
ordinary second Fréchet derivative by the canonical chart tangent equivalence. -/
theorem abstractHessian_eq_centered_chart_of_critical
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hcrit : mvfderiv I f x = 0)
    (v w : TangentSpace I x) :
    abstractHessian g f x v w =
      fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x)
        (centeredChartTangentEquiv (I := I) x v)
        (centeredChartTangentEquiv (I := I) x w) := by
  have hzero := (mvfderiv_eq_zero_iff_centered_chart
    (hf.contMDiffAt.mdifferentiableAt (by simp))).mp hcrit
  let A := centeredChartTangentEquiv (I := I) x
  let B : (E →L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    A.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let Q := fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x)
  let C := B.toContinuousLinearMap.comp (Q.comp A.toContinuousLinearMap)
  let b := centeredChartTangentBasis (I := I) x
  have hbas (i j : Fin (Module.finrank ℝ E)) :
      abstractHessian g f x (b i) (b j) = C (b i) (b j) := by
    rw [chartHessianMatrixIdentity_holds g hf x i j, chartHessianTensor_def]
    have hp (k : Fin (Module.finrank ℝ E)) :
        partialDeriv (E := E) k (scalarOnE (I := I) x f) (extChartAt I x x) = 0 := by
      change fderiv ℝ (scalarOnE (I := I) x f) (extChartAt I x x) _ = 0
      rw [hzero]
      rfl
    simp only [hp, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [chart_second_partial_eq_hessian hf]
    change Q (chartModelBasis E i) (chartModelBasis E j) = Q (A (b i)) (A (b j))
    simp only [A, b, centeredChartTangentBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hlin : (abstractHessian g f x).toLinearMap = C.toLinearMap := by
    apply b.ext
    intro i
    have hrow : (abstractHessian g f x (b i)).toLinearMap = (C (b i)).toLinearMap :=
      b.ext (hbas i)
    ext z
    exact congrArg (fun L => L z) hrow
  have h := congrArg (fun L => L v w) hlin
  exact h

/-- The intrinsic-to-coordinate Hessian identity only needs smoothness on an
actual open neighborhood of the critical point. -/
theorem abstractHessian_eq_centered_chart_of_criticalOn
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hx : x ∈ U)
    (hcrit : mvfderiv I f x = 0) (v w : TangentSpace I x) :
    abstractHessian g f x v w =
      fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x)
        (centeredChartTangentEquiv (I := I) x v)
        (centeredChartTangentEquiv (I := I) x w) := by
  obtain ⟨F, hF, he⟩ := DifferentialGeometry.exists_smooth_germ hU hx hf
  have hd : mvfderiv I F x = mvfderiv I f x := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.eq_of_nhds]
    rfl
  have hy := (extChartAt I x).map_source (mem_extChartAt_source x)
  have hc := (continuousOn_extChartAt_symm x).continuousAt
    ((isOpen_extChartAt_target (I := I) x).mem_nhds hy)
  have hsym : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hec : scalarOnE (I := I) x F =ᶠ[𝓝 (extChartAt I x x)] scalarOnE (I := I) x f :=
    he.comp_tendsto (by simpa only [hsym] using hc.tendsto)
  rw [← abstractHessian_congr_of_eventuallyEq g he, ← hec.fderiv.fderiv_eq]
  exact abstractHessian_eq_centered_chart_of_critical g hF (hd.trans hcrit) v w

/-- The actual intrinsic Hessian at a critical point is independent of the
chosen smooth Riemannian metric. -/
theorem abstractHessian_eq_of_critical
    (g g' : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hx : x ∈ U)
    (hcrit : mvfderiv I f x = 0) : abstractHessian g f x = abstractHessian g' f x := by
  ext v w
  rw [abstractHessian_eq_centered_chart_of_criticalOn g hU hf hx hcrit,
    abstractHessian_eq_centered_chart_of_criticalOn g' hU hf hx hcrit]

/-- Strict negativity of the intrinsic Hessian at a critical point is
equivalent to strict negativity of its actual centered-coordinate Hessian. -/
theorem negative_abstractHessian_iff_centered_chart
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hx : x ∈ U)
    (hcrit : mvfderiv I f x = 0) :
    (∀ v : TangentSpace I x, v ≠ 0 → abstractHessian g f x v v < 0) ↔
      (∀ w : E, w ≠ 0 →
        fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x) w w < 0) := by
  let A := centeredChartTangentEquiv (I := I) x
  have he (v : TangentSpace I x) :=
    abstractHessian_eq_centered_chart_of_criticalOn g hU hf hx hcrit v v
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := A.surjective w
    rw [← he]
    exact h v (fun hv => hw (hv ▸ A.map_zero))
  · intro h v hv
    rw [he]
    exact h (A v) (fun hzero => hv (A.map_eq_zero_iff.mp hzero))

/-- Strong invertibility of the intrinsic Hessian and of the actual coordinate
Hessian are equivalent at a critical point. -/
theorem isInvertible_abstractHessian_iff_centered_chart
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hx : x ∈ U)
    (hcrit : mvfderiv I f x = 0) :
    (abstractHessian g f x).IsInvertible ↔
      (fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x)).IsInvertible := by
  let A := centeredChartTangentEquiv (I := I) x
  let B : (E →L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    A.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have he : abstractHessian g f x = B.toContinuousLinearMap.comp
      ((fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x f)) (extChartAt I x x)).comp
        A.toContinuousLinearMap) := by
    ext v w
    exact abstractHessian_eq_centered_chart_of_criticalOn g hU hf hx hcrit v w
  rw [he]
  simp

end DifferentialGeometry.Geometry.Connection
