/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChartOsc
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChartGram
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChartGraph

/-! # A plane chart of a level set from a normal chart, oscillation and Gram data

Ricci-flow-free middle layer of the fiber chart (`Prop173FloorSelectionGenFiberChart`). Let
`ψ = exp_z ∘ L` be a `(1 ± 1/20)` chart on `B(0, R)` with `L` a `g`-isometry, and
`f : Fin k → M → ℝ` with `S = {f = 0}`, `f(z) = 0`, `dim M = k + 2`, such that the components
`Fᵢ = fᵢ ∘ exp_z ∘ L` are smooth, `DFᵢ(0) = dfᵢ(L ·)`, `DFᵢ` varies by at most
`1/(200 (k + 1))` on `B(0, R)`, and the Gram matrix of the `∇fᵢ(z)` is `β`-close to the
identity, `(k + 1) β ≤ 3/4`. Then `fiberChart_plane_of_graph` applies to `F̂ = Mx ∘ F`, where
`Mx` (`fiberChart_exists_coisometry_normalizer`) makes `DF̂(0)` a coisometry.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Bamler.Structure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The derivative of `v ↦ (Fᵢ v)ᵢ` into `ℝᵏ` (Euclidean). -/
theorem fiberChart_euclid_pi_hasFDerivAt {k : ℕ} (Fi : Fin k → E → ℝ)
    (hd : ∀ i, Differentiable ℝ (Fi i)) (v : E) :
    HasFDerivAt (fun v => (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i => Fi i v))
      (((EuclideanSpace.equiv (Fin k) ℝ).symm :
          (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)) ∘L
        ContinuousLinearMap.pi fun i => fderiv ℝ (Fi i) v) v := by
  have hpi : HasFDerivAt (fun v i => Fi i v)
      (ContinuousLinearMap.pi fun i => fderiv ℝ (Fi i) v) v :=
    hasFDerivAt_pi.mpr fun i => (hd i v).hasFDerivAt
  exact (EuclideanSpace.equiv (Fin k) ℝ).symm.hasFDerivAt.comp v hpi

omit [FiniteDimensional ℝ E] in
/-- The oscillation of `v ↦ (Fᵢ v)ᵢ` is at most `(k + 1)` times that of the components. -/
theorem fiberChart_euclid_pi_osc {k : ℕ} (Fi : Fin k → E → ℝ)
    (hd : ∀ i, Differentiable ℝ (Fi i)) {θ' : ℝ} (hθ' : 0 ≤ θ') (v : E)
    (hosc : ∀ i, ‖fderiv ℝ (Fi i) v - fderiv ℝ (Fi i) 0‖ ≤ θ') :
    ‖fderiv ℝ (fun v => (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i => Fi i v)) v -
      fderiv ℝ (fun v => (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i => Fi i v)) 0‖ ≤
        ((k : ℝ) + 1) * θ' := by
  rw [(fiberChart_euclid_pi_hasFDerivAt Fi hd v).fderiv,
    (fiberChart_euclid_pi_hasFDerivAt Fi hd 0).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hcomp : ∀ i, |fderiv ℝ (Fi i) v w - fderiv ℝ (Fi i) 0 w| ≤ θ' * ‖w‖ := by
    intro i
    have h1 := (fderiv ℝ (Fi i) v - fderiv ℝ (Fi i) 0).le_of_opNorm_le (hosc i) w
    rwa [sub_apply, Real.norm_eq_abs] at h1
  set q : EuclideanSpace ℝ (Fin k) :=
    (((EuclideanSpace.equiv (Fin k) ℝ).symm : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)) ∘L
        ContinuousLinearMap.pi fun i => fderiv ℝ (Fi i) v) w -
      (((EuclideanSpace.equiv (Fin k) ℝ).symm :
          (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)) ∘L
        ContinuousLinearMap.pi fun i => fderiv ℝ (Fi i) 0) w with hqdef
  have hq : ∀ i, q i = fderiv ℝ (Fi i) v w - fderiv ℝ (Fi i) 0 w := fun i => rfl
  change ‖q‖ ≤ ((k : ℝ) + 1) * θ' * ‖w‖
  have hsum : ∑ i, q i ^ 2 ≤ (k : ℝ) * (θ' * ‖w‖) ^ 2 := by
    calc ∑ i, q i ^ 2 ≤ ∑ _i : Fin k, (θ' * ‖w‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
      _ = (k : ℝ) * (θ' * ‖w‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hsq : ‖q‖ ^ 2 ≤ (((k : ℝ) + 1) * θ' * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, q i ^ 2 ≤ (k : ℝ) * (θ' * ‖w‖) ^ 2 := hsum
      _ ≤ ((k : ℝ) + 1) ^ 2 * (θ' * ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = (((k : ℝ) + 1) * θ' * ‖w‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- **A plane chart of a level set from normal-chart, oscillation and Gram data.** -/
theorem fiberChart_plane_of_components [T2Space M] {k : ℕ}
    (hdim : Module.finrank ℝ E = k + 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : Set M) (z : M)
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) (L : E →L[ℝ] E)
    (hL : ∀ v, g.inner z (L v) (L v) = ‖v‖ ^ 2) {R : ℝ} (hR : 0 < R) (hψ0 : ψ 0 = z)
    (hsrc : ball (0 : E) R ⊆ ψ.source)
    (hψexp : ∀ v ∈ ball (0 : E) R, ψ v = expMap g z (show TangentSpace 𝓘(ℝ, E) z from L v))
    (hψm : ∀ v ∈ ball (0 : E) R, ∀ e : E,
      (1 - 1 / 20) * ‖e‖ ^ 2 ≤ g.inner (ψ v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v e) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v e) ∧
      g.inner (ψ v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v e) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v e) ≤
        (1 + 1 / 20) * ‖e‖ ^ 2)
    (f : Fin k → M → ℝ) (hS : ∀ p, p ∈ S ↔ ∀ i, f i p = 0) (hfz : ∀ i, f i z = 0)
    (hcd : ∀ i, ContDiff ℝ ∞
      (fun v => f i (expMap g z (show TangentSpace 𝓘(ℝ, E) z from L v))))
    (h0 : ∀ i w, fderiv ℝ (fun v => f i (expMap g z (show TangentSpace 𝓘(ℝ, E) z from L v))) 0
      w = @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f i) z (L w)))
    (hosc : ∀ i, ∀ v ∈ ball (0 : E) R,
      ‖fderiv ℝ (fun v => f i (expMap g z (show TangentSpace 𝓘(ℝ, E) z from L v))) v -
        fderiv ℝ (fun v => f i (expMap g z (show TangentSpace 𝓘(ℝ, E) z from L v))) 0‖ ≤
        1 / (200 * ((k : ℝ) + 1)))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβk : ((k : ℝ) + 1) * β ≤ 3 / 4)
    (hA : ∀ i j, |g.inner z (gradientFun g (f i) z) (gradientFun g (f j) z) -
      (if i = j then 1 else 0)| ≤ β) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) → M, Φ 0 = z ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ (ball 0 (R / 10)) ∧
      InjOn Φ (ball 0 (R / 10)) ∧ MapsTo Φ (ball 0 (R / 10)) S ∧
      (∀ z' ∈ S, riemannianEDistOf g z z' < ENNReal.ofReal (R / 20) →
        ∃ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 20), Φ v = z') ∧
      (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 10), ∀ e : EuclideanSpace ℝ (Fin 2),
        (1 - 1 / 20) * ‖e‖ ^ 2 ≤ g.inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e) ∧
        g.inner (Φ v) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e) ≤ 2 * ‖e‖ ^ 2) := by
  set Fi : Fin k → E → ℝ := fun i v =>
    f i (expMap g z (show TangentSpace 𝓘(ℝ, E) z from L v)) with hFidef
  have hd : ∀ i, Differentiable ℝ (Fi i) := fun i => (hcd i).differentiable (by simp)
  set eW : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm with heWdef
  set F : E → EuclideanSpace ℝ (Fin k) := fun v => eW (fun i => Fi i v) with hFdef
  have hFd := fiberChart_euclid_pi_hasFDerivAt Fi hd
  set T : E →L[ℝ] EuclideanSpace ℝ (Fin k) := fderiv ℝ F 0 with hTdef
  have hTcomp : ∀ w i, T w i = @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f i) z (L w)) := by
    intro w i
    rw [hTdef, (hFd 0).fderiv]
    exact h0 i w
  obtain ⟨Mx, hMx, hMxi, hLc⟩ := fiberChart_exists_coisometry_normalizer T
    (fiberChart_gram_lower_adjoint g z f L hL hβ0 hβk hA T hTcomp)
  set Fh : E → EuclideanSpace ℝ (Fin k) := fun v => Mx (F v) with hFhdef
  have hFhd : ∀ v, HasFDerivAt Fh (Mx ∘L fderiv ℝ F v) v := fun v =>
    Mx.hasFDerivAt.comp v (hFd v).differentiableAt.hasFDerivAt
  have hFhs : ContDiff ℝ ∞ Fh :=
    Mx.contDiff.comp (eW.contDiff.comp (contDiff_pi.mpr hcd))
  have hexp0 : expMap g z (show TangentSpace 𝓘(ℝ, E) z from L 0) = z := by
    rw [← hψexp 0 (mem_ball_self hR), hψ0]
  have hF0 : F 0 = 0 := by
    have h0' : (fun i => Fi i 0) = 0 := funext fun i => by
      change f i (expMap g z (show TangentSpace 𝓘(ℝ, E) z from L 0)) = 0
      rw [hexp0]
      exact hfz i
    change eW (fun i => Fi i 0) = 0
    rw [h0', map_zero]
  have hFh0 : Fh 0 = 0 := by
    change Mx (F 0) = 0
    rw [hF0, map_zero]
  have hderiv : ∀ v ∈ ball (0 : E) R, ‖fderiv ℝ Fh v - Mx ∘L T‖ ≤ 1 / 100 := by
    intro v hv
    have hFosc : ‖fderiv ℝ F v - T‖ ≤ 1 / 200 := by
      have h := fiberChart_euclid_pi_osc Fi hd (θ' := 1 / (200 * ((k : ℝ) + 1)))
        (by positivity) v (fun i => hosc i v hv)
      have he : ((k : ℝ) + 1) * (1 / (200 * ((k : ℝ) + 1))) = 1 / 200 := by
        field_simp
      rw [he] at h
      exact h
    rw [(hFhd v).fderiv, ← ContinuousLinearMap.comp_sub]
    calc ‖Mx ∘L (fderiv ℝ F v - T)‖ ≤ ‖Mx‖ * ‖fderiv ℝ F v - T‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * (1 / 200) := mul_le_mul hMx hFosc (norm_nonneg _) (by norm_num)
      _ = 1 / 100 := by norm_num
  have hSF : ∀ v ∈ ball (0 : E) R, ψ v ∈ S ↔ Fh v = 0 := by
    intro v hv
    rw [hS, hψexp v hv]
    constructor
    · intro h0'
      have hF0' : F v = 0 := by
        ext i
        exact h0' i
      change Mx (F v) = 0
      rw [hF0', map_zero]
    · intro h0' i
      have hF0' : F v = 0 := hMxi (by rw [map_zero]; exact h0')
      exact congrArg (fun q : EuclideanSpace ℝ (Fin k) => q i) hF0'
  have hdimW : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) + 2 := by
    rw [finrank_euclideanSpace_fin, hdim]
  exact fiberChart_plane_of_graph hdimW g S z ψ hR ⟨by norm_num, le_rfl⟩ hψ0 hsrc hψm hLc
    hFhs.contDiffOn hFh0 hderiv hSF

end RicciFlow.Bamler.Structure
