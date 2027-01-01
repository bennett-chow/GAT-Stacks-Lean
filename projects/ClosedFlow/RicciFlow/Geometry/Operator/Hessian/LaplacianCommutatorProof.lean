/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.LaplacianCommutatorAlgebra
import RicciFlow.Geometry.Operator.Hessian.LaplacianCommutatorTrace
import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Sections

/-!
# Proof of the Hessian-Laplacian commutator formula

* `covStep_covStep_hessianSec_swap`: the Ricci identity for `h = ∇²f` in an orthonormal basis.
* `metricRicci_eq_sum_basis`: `R_{uv} = Σ_k R_{kuvk}`.
* `hessianLaplacianCommutator`: `HessianLaplacianCommutatorStatement`.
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

/-- **Ricci identity for the Hessian** in an orthonormal basis:
`∇_a∇_b h_{cd} - ∇_b∇_a h_{cd} = -Σ_l R_{abcl} h_{ld} - Σ_l R_{abdl} h_{cl}`. -/
theorem covStep_covStep_hessianSec_swap (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (a a' c d : TangentSpace 𝓘(ℝ, E) x) :
    covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x
        (vec4 a a' c d) -
      covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x
        (vec4 a' a c d) =
      -(∑ l, metricRm04 g x (vec4 a a' c (b l)) *
          hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 (b l) d)) -
        ∑ l, metricRm04 g x (vec4 a a' d (b l)) *
          hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 c (b l)) := by
  set hS := hessianSec (metricCov g) (metricCov_smooth g) f hf
  set T3 := covStep g 2 hS
  have hn2 : Nabla20SRealizesAt 2 (leviCivitaConnectionOfMetric g) hS T3 x
      (covStep g 3 T3 x) := by
    refine ⟨fun z X slots => ?_, fun X slots => ?_⟩
    · exact totalNabla0SFun_apply_section 2 (metricCov g) X hS z slots
    · exact totalNabla0SFun_apply_section 3 (metricCov g) X T3 x slots
  have hR := tensor0S_ricciIdentity_of_leviCivita g (metricRm13 g) hS T3
    (hS x) (T3 x) (covStep g 3 T3 x)
    (rm13Section_realizes (metricCov g) (metricCov_smooth g)) rfl rfl hn2 a a' (vec2 c d)
  have hin : ∀ p q : TangentSpace 𝓘(ℝ, E) x,
      metricTraceInput p q (vec2 c d) = vec4 p q c d := by
    intro p q
    funext r
    fin_cases r <;> rfl
  have hu0 : ∀ v : TangentSpace 𝓘(ℝ, E) x, Function.update (vec2 c d) 0 v = vec2 v d := by
    intro v; funext r; fin_cases r <;> rfl
  have hu1 : ∀ v : TangentSpace 𝓘(ℝ, E) x, Function.update (vec2 c d) 1 v = vec2 c v := by
    intro v; funext r; fin_cases r <;> rfl
  have hv0 : vec2 c d 0 = c := rfl
  have hv1 : vec2 c d 1 = d := rfl
  rw [hin, hin] at hR
  rw [hR, curvatureAction0SAt, Fin.sum_univ_two, metricRm13_eq_sum_basis g b hON,
    metricRm13_eq_sum_basis g b hON]
  simp only [oneFormAtSlot0S_apply, hu0, hu1, hv0, hv1]
  ring

/-- The Ricci tensor as a trace of `Rm` in an orthonormal basis: `R_{uv} = Σ_k R_{kuvk}`. -/
theorem metricRicci_eq_sum_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    metricRicci g x (vec2 u v) = ∑ k, metricRm04 g x (vec4 (b k) u v (b k)) := by
  have hinv := metricInverseInBasis_of_orthonormal g b hON
  have hRic := levi_civita_ricci_section_eq_riemann_trace g
  change metricRicci g = metricTraceCovariantFourField g (metricRm04 g) at hRic
  rw [hRic]
  change metricTraceFirstTwo0STensor g ((metricRm04 g x).domDomCongr covariantFourTracePerm)
    (vec2 u v) = _
  rw [metricTraceFirstTwo0STensor_apply, metricTraceFirstTwo0SAt_eq_sum_basis g b _ hinv,
    metricTrace0S2InBasis]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Tensor0SSpace.domDomCongr_apply]
  congr 1
  funext q
  fin_cases q <;> rfl

/-- `(∇Rm)(a, b, c, d, ∇f) = Σ_l (∇Rm)(a, b, c, d, e_l) f_l` in an orthonormal basis. -/
theorem nablaRm_gradient_eq_sum_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ)
    (x : M) {n : ℕ} (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (a a' c d : TangentSpace 𝓘(ℝ, E) x) :
    totalNabla0SFun 4 (metricCov g) (metricRm04 g) x (vec5 a a' c d (gradientFun g f x)) =
      ∑ l, totalNabla0SFun 4 (metricCov g) (metricRm04 g) x (vec5 a a' c d (b l)) *
        mvfderiv (I := 𝓘(ℝ, E)) f x (b l) := by
  have h := tensor_update_eq_sum_basis g b hON
    (totalNabla0SFun 4 (metricCov g) (metricRm04 g) x) (vec5 a a' c d (gradientFun g f x)) 4
    (gradientFun g f x)
  have hm : Function.update (vec5 a a' c d (gradientFun g f x)) 4 (gradientFun g f x) =
      vec5 a a' c d (gradientFun g f x) := by
    funext q; fin_cases q <;> rfl
  rw [hm] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_gradientFun, mul_comm]
  congr 2
  funext q
  fin_cases q <;> rfl

/-- `Rm(b, c, d, ∇_a ∇f) = Σ_l Rm(b, c, d, e_l) h_{al}` in an orthonormal basis. -/
theorem metricRm04_nablaGradient_eq_sum_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (a a' c d : TangentSpace 𝓘(ℝ, E) x) :
    metricRm04 g x (vec4 a' c d ((metricCov g (fun y => gradientFun g f y) x) a)) =
      ∑ l, metricRm04 g x (vec4 a' c d (b l)) *
        hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 a (b l)) := by
  have h := tensor_update_eq_sum_basis g b hON (metricRm04 g x)
    (vec4 a' c d ((metricCov g (fun y => gradientFun g f y) x) a)) 3
    ((metricCov g (fun y => gradientFun g f y) x) a)
  have hm : Function.update (vec4 a' c d ((metricCov g (fun y => gradientFun g f y) x) a)) 3
      ((metricCov g (fun y => gradientFun g f y) x) a) =
      vec4 a' c d ((metricCov g (fun y => gradientFun g f y) x) a) := by
    funext q; fin_cases q <;> rfl
  rw [hm] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hessSec_inner_cov (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf x a (b l), mul_comm]
  congr 2
  funext q
  fin_cases q <;> rfl

/-- **The Hessian-Laplacian commutator formula** `HessianLaplacianCommutatorStatement`. -/
theorem hessianLaplacianCommutator : HessianLaplacianCommutatorStatement := by
  intro E _ _ _ M _ _ _ _ _ g f hf x n b hON i j
  classical
  set hS := hessianSec (metricCov g) (metricCov_smooth g) f hf with hS_def
  set T4 := covStep g 3 (covStep g 2 hS) with hT4
  have hinv := metricInverseInBasis_of_orthonormal g b hON
  have hlhs : metricTrace0S2TensorInBasis b identityInvMetric (T4 x) (vec2 (b i) (b j)) =
      ∑ a, T4 x (vec4 (b a) (b a) (b i) (b j)) := by
    rw [metricTrace0S2TensorInBasis_apply, metricTrace0S2InBasis]
    simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [hlhs]
  have hall := levi_civita_bianchi_trace_identities g b identityInvMetric hinv
  dsimp only at hall
  obtain ⟨hBi, ⟨hN1, hN2, hN3⟩, hNRic⟩ := hall
  refine hessLaplacianCommutator_components
    (t := fun a a' c d => T4 x (vec4 (b a) (b a') (b c) (b d)))
    (hh := fun k l => hS x (vec2 (b k) (b l)))
    (R := fun a a' c d => metricRm04 g x (vec4 (b a) (b a') (b c) (b d)))
    (NN := fun A X Y Z W => totalNabla0SFun 4 (metricCov g) (metricRm04 g) x
      (vec5 (b A) (b X) (b Y) (b Z) (b W)))
    (df := fun l => mvfderiv (I := 𝓘(ℝ, E)) f x (b l))
    (DRic := fun A B C => totalNabla0SFun 2 (metricCov g) (metricRicci g) x
      (Fin.cons (b A) (vec2 (b B) (b C))))
    (Ric := fun u v => metricRicci g x (vec2 (b u) (b v)))
    (H := fun a c => hessTensorAt g (laplacian (metricCov g) g f) x (vec2 (b a) (b c)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j
  · intro a a' c d
    rw [covStep_covStep_hessianSec_ricci g hf x, nablaRm_gradient_eq_sum_basis g f x b hON,
      metricRm04_nablaGradient_eq_sum_basis g hf x b hON]
  · intro a a' c d
    exact covStep_covStep_hessianSec_swap g hf x b hON _ _ _ _
  · intro a a' c d
    exact covStep_covStep_hessianSec_symm g hf x _ _ _ _
  · intro a c
    exact hessTensorAt_laplacian_eq_sum g hf x b hON _ _
  · intro A X Y Z W
    exact hBi _ _ _ _ _
  · intro A X Y Z W
    exact hN1 _ _ _ _ _
  · intro A X Y Z W
    exact hN2 _ _ _ _ _
  · intro A X Y Z W
    exact hN3 _ _ _ _ _
  · intro A B C
    have h := hNRic (b A) (b B) (b C)
    simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hc : (Fin.cons (b A) (vec2 (b B) (b C)) : Fin 3 → _) = vec3 (b A) (b B) (b C) := by
      funext q
      fin_cases q <;> rfl
    simp only [hc]
    exact h
  · intro u v
    exact metricRicci_eq_sum_basis g x b hON _ _
  · intro a a' c d
    exact rm04OutputSkewAt_of_leviCivita_realizes g (metricRm04 g)
      (rm04Section_realizes g (metricCov g) (metricCov_smooth g)) _ _ _ _
  · intro k l
    exact hessianSec_symm g hf x _ _

end RicciFlow.Geometry.HessianEvolution
