/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.CurvatureNullity
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Flatness from `d - 1` parallel orthonormal gradients (`SplitFlatnessStatement`)

Proof of the flatness child of `LimitFromStrongSplitting.lean` (Bamler III,
arXiv:2009.03243v2, lines 5896–5897).

* A vanishing Hessian makes the gradient field parallel (`hessFun_eq_cov_grad`), so
  `R(u, v)∇y_a = 0` (`riemannOp_apply_eq_zero_of_covApply_eq_smul` with `c = 0`).
* For fixed `u, v` the endomorphism `A = R(u, v)` is `g`-skew (antisymmetry of `Rm` in
  its last pair) and kills the orthonormal family `∇y_1, …, ∇y_{d-1}`. A `g`-skew map
  killing a family of codimension one is zero (`eq_zero_of_skew_of_orthonormal`).
* Hence `R = 0`, so the Ricci tensor (the trace of `Z ↦ R(Z, v)w`) and its metric trace
  vanish. The case `d = 1`, `k = 0` is covered by the same argument (empty family).
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

/-- **Linear algebra.** On a `(k + 1)`-dimensional real space with a positive definite
symmetric form `B`, a `B`-skew endomorphism killing a `B`-orthonormal family of `k`
vectors is zero. -/
theorem eq_zero_of_skew_of_orthonormal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [FiniteDimensional ℝ V] {k : ℕ}
    (hV : Module.finrank ℝ V = k + 1) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (b : Fin k → V) (hb : ∀ a c, B (b a) (b c) = if a = c then 1 else 0)
    (A : V →L[ℝ] V) (hskew : ∀ v w, B (A v) w = -B v (A w)) (hA : ∀ a, A (b a) = 0) :
    A = 0 := by
  classical
  -- the coordinate map `w ↦ (B w (b a))_a` and its one-dimensional kernel
  let Φ : V →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun w a => B w (b a)
      map_add' := fun v w => by funext a; simp
      map_smul' := fun c w => by funext a; simp }
  have hΦ : Function.Surjective Φ := by
    intro f
    refine ⟨∑ c, f c • b c, ?_⟩
    funext a
    simp [Φ, hb]
  have hker : Module.finrank ℝ (LinearMap.ker Φ) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ, finrank_top, Module.finrank_fin_fun, hV] at h
    omega
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.mp hker
  -- the projection off the family lands in the kernel
  let P : V → V := fun w => w - ∑ c, B w (b c) • b c
  have hP : ∀ w, P w ∈ LinearMap.ker Φ := by
    intro w
    rw [LinearMap.mem_ker]
    funext a
    simp [Φ, P, hb]
  have hAP : ∀ w, A (P w) = A w := by
    intro w
    simp [P, hA]
  have hAb : ∀ w c, B (A w) (b c) = 0 := by
    intro w c
    rw [hskew, hA, map_zero, neg_zero]
  have hBP : ∀ v w, B (A v) (P w) = B (A v) w := by
    intro v w
    simp [P, hAb]
  have hee : B (A (e : V)) (e : V) = 0 := by
    have h := hskew (e : V) (e : V)
    rw [hsymm (e : V) (A (e : V))] at h
    linarith
  have hBA : ∀ v w, B (A v) w = 0 := by
    intro v w
    obtain ⟨c₁, hc₁⟩ := he ⟨P v, hP v⟩
    obtain ⟨c₂, hc₂⟩ := he ⟨P w, hP w⟩
    have h₁ : c₁ • (e : V) = P v := congrArg Subtype.val hc₁
    have h₂ : c₂ • (e : V) = P w := congrArg Subtype.val hc₂
    rw [← hBP, ← hAP, ← h₁, ← h₂]
    simp [hee]
  ext v
  by_contra hv
  exact (ne_of_gt (hpos (A v) hv)) (hBA v (A v))

/-- **Parallel gradient.** A smooth function with vanishing Hessian has parallel gradient,
so the curvature annihilates its gradient: `R(u, v)∇f = 0`. -/
theorem riemannOp_gradientFun_eq_zero_of_hessTensorAt_eq_zero {d : ℕ} {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 d) N) {f : N → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) (hH : ∀ z, hessTensorAt g f z = 0)
    (z : N) (u v : TangentSpace (𝓡 d) z) :
    riemannOp (LeviCivita (I := 𝓡 d) g) z u v (gradientFun g f z) = 0 := by
  have hcov : ∀ (p : N) (w : TangentSpace (𝓡 d) p),
      (LeviCivita (I := 𝓡 d) g).toFun (fun x => gradientFun g f x) p w = 0 := by
    intro p w
    set r := (LeviCivita (I := 𝓡 d) g).toFun (fun x => gradientFun g f x) p w
    have h := hessFun_eq_cov_grad (I := 𝓡 d) g hf p w r
    rw [← hessTensorAt_apply, hH p] at h
    have h0 : g.inner p r r = 0 := h.symm.trans (zero_apply _)
    by_contra hr
    exact (ne_of_gt (g.pos p r hr)) h0
  exact riemannOp_apply_eq_zero_of_covApply_eq_smul
    (cov := LeviCivita (I := 𝓡 d) g) (LeviCivita_torsion_eq_zero (I := 𝓡 d) g)
    (Z := fun y => gradientFun g f y) (gradientFun_smooth g hf) (c := 0)
    (fun p w => by rw [hcov p w, zero_smul]) z u v

/-- **`Rm` is `g`-skew in its last pair**, read on `riemannOp`:
`g(R(u, v)p, q) = -g(p, R(u, v)q)`. -/
theorem inner_riemannOp_skew {d : ℕ} {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (z : N) (u v p q : TangentSpace (𝓡 d) z) :
    g.inner z (riemannOp (LeviCivita (I := 𝓡 d) g) z u v p) q =
      -g.inner z p (riemannOp (LeviCivita (I := 𝓡 d) g) z u v q) := by
  have hanti := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := 𝓡 d) g z)).2.1 u v p q
  change metricRm04StandardAt g z u v p q = -metricRm04StandardAt g z u v q p at hanti
  rw [rm04_eq_inner_riem, rm04_eq_inner_riem] at hanti
  rw [g.symm z _ q]
  exact hanti

/-- **`SplitFlatnessStatement`.** `d - 1` smooth functions with orthonormal gradients and
vanishing Hessians on a Riemannian `d`-manifold force `Ric = 0` and `R = 0`. -/
theorem splitFlatness : SplitFlatnessStatement.{u} := by
  intro d _ N _ _ _ _ _ g k hk yinf hsm hON hH z
  have hR : ∀ u v w : TangentSpace (𝓡 d) z,
      riemannOp (LeviCivita (I := 𝓡 d) g) z u v w = 0 := by
    intro u v w
    have hA : riemannOp (LeviCivita (I := 𝓡 d) g) z u v = 0 := by
      refine eq_zero_of_skew_of_orthonormal (V := TangentSpace (𝓡 d) z) (k := k) ?_
        (g.inner z) (g.symm z) (g.pos z) (fun a => gradientFun g (yinf a) z)
        (fun a c => hON a c z) _ (inner_riemannOp_skew g z u v) ?_
      · change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = k + 1
        rw [finrank_euclideanSpace_fin]
        omega
      · intro a
        exact riemannOp_gradientFun_eq_zero_of_hessTensorAt_eq_zero g (hsm a) (hH a) z u v
    rw [hA]
    rfl
  have hRic : ∀ v w : TangentSpace (𝓡 d) z, ricciTensor g z v w = 0 := by
    intro v w
    have hEndo : ricciEndo g z v w = 0 := by
      ext p
      exact hR p v w
    rw [ricciTensor_apply, hEndo, map_zero]
  refine ⟨?_, metricScalarAt_eq_zero_of_ricciTensor_eq_zero g z hRic⟩
  apply Tensor0SBundle.ext0S_basis (Tensor.Coordinates.centeredChartTangentBasis (I := 𝓡 d) z)
  intro slots
  simp only [Tensor0SBundle.component0S_apply]
  change metricRicciAt g z
    (fun a : Fin 2 => Tensor.Coordinates.centeredChartTangentBasis (I := 𝓡 d) z (slots a)) = 0
  have hslots :
      (fun a : Fin 2 => Tensor.Coordinates.centeredChartTangentBasis (I := 𝓡 d) z (slots a)) =
        vec2 (I := 𝓡 d)
          (Tensor.Coordinates.centeredChartTangentBasis (I := 𝓡 d) z (slots 0))
          (Tensor.Coordinates.centeredChartTangentBasis (I := 𝓡 d) z (slots 1)) := by
    funext a
    fin_cases a <;> rfl
  rw [hslots, metricRicciAt_apply_eq_ricciTensor]
  exact hRic _ _

end RicciFlow.Bamler.Structure
