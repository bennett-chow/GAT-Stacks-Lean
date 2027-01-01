/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.ActualHeat
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoCovectorTraceNorm
import RicciFlow.Geometry.Operator.IntrinsicHessian
import DifferentialGeometry.Geometry.Connection.TensorNabla.TotalPullback
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # The actual two-coordinate Hessian source for the Jacobian heat inequality

The coefficient-one estimate comes from the actual ordered two-form equation,
the alternating factorial normalization, and the trace of the original
Hessian in the actual orthonormal frame. No residual estimate is assumed.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators Matrix
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The actual differentiated one-form is the first-slot curry of the
actual unbundled Hessian tensor. -/
theorem multilinear_differential_eq_curry_hessTensorAt
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    ((LeviCivita g).multilinear 1)
      (fun z => differential1FormFun (I := I) f z) x v =
      tensor0SCurry (I := I) (𝕜 := ℝ) 1 x (hessTensorAt g f x) v := by
  apply tensor0SSpace_ext 1 x
  intro tail
  rw [tensor0S_curry_apply_cons, ← hessianSec_eq_hessTensorAt g hf,
    hessianSec_apply]
  exact (totalNabla0SFun_apply_eq_multilinear 1 (LeviCivita g) (duSec f hf)
    x v tail).symm

/-- The actual orthonormal indexed trace of Hessian rows recovers its full
metric squared norm, without a dimension loss. -/
theorem sum_normSq_differential_covariant_rows
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    (∑ m : Fin (Module.finrank ℝ E), normSq0S g x 1
      (((LeviCivita g).multilinear 1)
        (fun z => differential1FormFun (I := I) f z) x (smoothOrthoFrame g x m x))) =
      normSq0S g x 2 (hessTensorAt g f x) := by
  simp_rw [multilinear_differential_eq_curry_hessTensorAt g f hf]
  have horth : ∀ i j, g.inner x (smoothOrthoFrameBasis g x i)
      (smoothOrthoFrameBasis g x j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    have hpos : 0 < Module.finrank ℝ E := (Nat.zero_le i.val).trans_lt i.isLt
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hpos⟩
    simpa only [smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x i j
  simpa only [smoothOrthoFrameBasis_apply] using normSq0S_curry_sum g x 1
    (smoothOrthoFrameBasis g x) (metricInverseInBasis_of_orthonormal g _ horth)
    (hessTensorAt g f x)

/-- The explicit original two-coordinate heat residual has normalized norm
bounded by the sum of the two actual Hessian energies. -/
theorem sqrt_normSq_orderedDifferentialPairSum_two_le_hessian
    (g : ℝ → SmoothRiemannianMetric I M) (f : Fin 2 → ℝ → M → ℝ)
    (t : ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j t)) (x : M) :
    Real.sqrt (normSq0S (g t) x 2
      ((-2 : ℝ) • (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
        (orderedDifferentialPairSum g f t x).toContinuousMultilinearMap) / 2) ≤
      normSq0S (g t) x 2 (hessTensorAt (g t) (f 0 t) x) +
      normSq0S (g t) x 2 (hessTensorAt (g t) (f 1 t) x) := by
  classical
  let α (m : Fin (Module.finrank ℝ E)) : Tensor0SSpace 1 I x := ((LeviCivita (g t)).multilinear 1)
    (fun z => differential1FormFun (I := I) (f 0 t) z) x (smoothOrthoFrame (g t) x m x)
  let β (m : Fin (Module.finrank ℝ E)) : Tensor0SSpace 1 I x := ((LeviCivita (g t)).multilinear 1)
    (fun z => differential1FormFun (I := I) (f 1 t) z) x (smoothOrthoFrame (g t) x m x)
  have hfilter : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) =
      {(0, 1)} := by decide
  have hform : orderedDifferentialPairSum g f t x =
      ∑ m, orderedCotangentForm x 2 ![α m, β m] := by
    unfold orderedDifferentialPairSum
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_singleton]
    congr 1
    funext i
    fin_cases i <;> with_unfolding_all rfl
  have hraw : (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
      (orderedDifferentialPairSum g f t x).toContinuousMultilinearMap =
      ∑ m, (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
        (orderedCotangentForm x 2 ![α m, β m]).toContinuousMultilinearMap := by
    rw [hform]
    have hs : (∑ m, orderedCotangentForm x 2 ![α m, β m]).toContinuousMultilinearMap =
        ∑ m, (orderedCotangentForm x 2 ![α m, β m]).toContinuousMultilinearMap :=
      map_sum (ContinuousAlternatingMap.toContinuousMultilinearMapLinear (R := ℝ)) _ _
    rw [hs, map_sum]
  rw [hraw]
  have hh := sqrt_normSq_two_covector_trace_le (g t) x α β
  rw [Finset.sum_add_distrib] at hh
  simpa only [α, β, sum_normSq_differential_covariant_rows (g t) (f 0 t) (hf 0),
    sum_normSq_differential_covariant_rows (g t) (f 1 t) (hf 1)] using hh

/-- The actual caloric pair gives the closed-face regularized Jacobian heat
inequality, with its actual two Hessian square norms and coefficient one. -/
theorem regularized_orderedDifferentialTensor_two_heat_le_hessian
    (g : ℝ → SmoothRiemannianMetric I M) (f : Fin 2 → ℝ → M → ℝ)
    (c d : ℝ) (hcd : c < d)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d))
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ i s, s ∈ Icc c d → ∀ z : M,
      HasDerivWithinAt (fun r => f i r z)
        (laplacian (LeviCivita (g s)) (g s) (f i s) z) (Icc c d) s)
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) {η : ℝ} (hη : 0 < η) :
    derivWithin (fun r => Real.sqrt
        (normSq0S (g r) x 2 (orderedDifferentialTensor f r x) / 2 + η)) (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t)
        (fun z => Real.sqrt
          (normSq0S (g t) z 2 (orderedDifferentialTensor f t z) / 2 + η)) x ≤
      normSq0S (g t) x 2 (hessTensorAt (g t) (f 0 t) x) +
      normSq0S (g t) x 2 (hessTensorAt (g t) (f 1 t) x) := by
  have hsmooth (j : Fin 2) : ContMDiff I 𝓘(ℝ) ∞ (f j t) := by
    rw [← contMDiffOn_univ]
    exact (hf j).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have hh := regularized_orderedDifferentialTensor_heat_le_pairSum
    g f c d hcd hg hf hheat x t ht hη
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hh
  exact hh.trans (sqrt_normSq_orderedDifferentialPairSum_two_le_hessian g f t hsmooth x)

end RicciFlow.Geometry.Operator
