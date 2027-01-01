/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.LaplacianCommutatorDerivatives
import RicciFlow.Geometry.Operator.Laplacian.FiniteOrder
import DifferentialGeometry.Geometry.Connection.LeviCivita.Hessian.ScalarBochner

/-!
# The Hessian of `Δf` as a trace of `∇∇∇²f`

* `laplacian_metricCov_contMDiff`: `Δf` is smooth.
* `duSec_laplacian_eq_metricTraceFirstTwoField`: `d(Δf)_w = Σ_k ∇_w h_{kk}` as fields.
* `hessTensorAt_laplacian_eq_sum`: `(∇²Δf)_{ac} = Σ_k ∇_a∇_c h_{kk}` in an orthonormal basis.
-/

open Set Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.RicciIdentity
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry.HessianEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The Laplacian of a smooth function is smooth. -/
theorem laplacian_metricCov_contMDiff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (laplacian (metricCov g) g f) :=
  contMDiff_infty.2 fun m =>
    contMDiff_laplacian_leviCivita_of_contMDiff_add_two g m (hf.of_le (by simp))

/-- The slot permutation `(p, q, w) ↦ (w, p, q)`. -/
def traceShuffle3 : Equiv.Perm (Fin 3) where
  toFun q := if q = 0 then 2 else if q = 1 then 0 else 1
  invFun q := if q = 0 then 1 else if q = 1 then 2 else 0
  left_inv q := by fin_cases q <;> rfl
  right_inv q := by fin_cases q <;> rfl

/-- `∇h` with its derivative slot moved last: `(p, q, w) ↦ ∇_w h_{pq}`. -/
def nablaHessianTraceFirst (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) traceShuffle3
    (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf))

/-- `d(Δf)` is the trace of `∇h` over its last two slots, as fields. -/
theorem duSec_laplacian_eq_metricTraceFirstTwoField (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    duSec (laplacian (metricCov g) g f) (laplacian_metricCov_contMDiff g hf) =
      metricTraceFirstTwoField g (s := 1) (nablaHessianTraceFirst g hf) := by
  set hS := hessianSec (metricCov g) (metricCov_smooth g) f hf
  have hgrad : ∀ y : M,
      MDiffAt (T% fun z : M => gradientFun g f z) y := fun y =>
    (gradientFun_contMDiffAt g (hf y)).mdifferentiableAt (by simp)
  have htrace := lc_lapTrace g f (duSec f hf) hS (duSec_realizes f hf)
    (hessianSec_nabla (metricCov g) (metricCov_smooth g) f hf) hgrad
  refine DFunLike.ext _ _ (fun y => ?_)
  refine tensor0SSpace_ext 1 y (fun v => ?_)
  have hdl : traceNablaHessianForDLap g (covStep g 2 hS y) (v 0) =
      differential1FormFun (laplacian (metricCov g) g f) y (fun _ => v 0) :=
    traceNablaHessianRealizesDLapAt_of_leviCivita g f hS (covStep g 2 hS)
      (totalNabla0S_realizes 2 (metricCov g) hS _) htrace y (v 0)
  have hv : v = fun _ : Fin 1 => v 0 := by
    funext q; fin_cases q; rfl
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g y
  have hinv := metricInverseInBasis_of_orthonormal g basis hON
  rw [duSec_apply, hv, ← hdl, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis _ hinv, traceNablaHessianForDLap,
    metricTraceLastTwo0SAt3_eq_sum_basis g basis _ hinv, metricTrace0S2InBasis]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [nablaHessianTraceFirst, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  congr 1
  funext q; fin_cases q <;> rfl

/-- **The Hessian of `Δf`** in an orthonormal basis: `(∇²Δf)_{ac} = Σ_k ∇_a∇_c h_{kk}`. -/
theorem hessTensorAt_laplacian_eq_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (a c : TangentSpace 𝓘(ℝ, E) x) :
    hessTensorAt g (laplacian (metricCov g) g f) x (vec2 a c) =
      ∑ k, covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x
        (vec4 a c (b k) (b k)) := by
  have : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold 𝓘(ℝ, E) ∞ M
    infer_instance
  have hΔ := laplacian_metricCov_contMDiff g hf
  have hmc : IsMetricCompatible (metricCov g) g :=
    leviCivitaConnectionOfMetric_isMetricCompatible g
  have hinv := metricInverseInBasis_of_orthonormal g b hON
  rw [hessTensorAt_apply, ← DifferentialGeometry.Geometry.hessianSec_metricCov_eq_hessFun g hΔ,
    hessianSec_apply]
  have hcons : vec2 a c = (Fin.cons a (fun _ : Fin 1 => c) : Fin 2 → _) := by
    funext q; fin_cases q <;> rfl
  rw [hcons, duSec_laplacian_eq_metricTraceFirstTwoField g hf,
    nabla_metricTraceFirstTwo0S (metricCov g) g hmc (nablaHessianTraceFirst g hf) b _ hinv a
      (fun _ => c)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nablaHessianTraceFirst, totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply,
    covStep_apply_eq]
  congr 1
  funext q
  rw [cons_apply_frontExtendEquiv]
  fin_cases q <;> rfl

end RicciFlow.Geometry.HessianEvolution
