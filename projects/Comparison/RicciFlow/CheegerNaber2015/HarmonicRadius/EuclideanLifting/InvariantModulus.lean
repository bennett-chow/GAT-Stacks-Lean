/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.JetModulus

/-! # Uniform local Hölder moduli for the actual scalar Hessian energy and gradient Gram matrix -/

noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

omit [NeZero (Module.finrank ℝ (Coordinates n))] [∀ s, SigmaCompactSpace (M s)] in
theorem uniformHolderBound_gradientPair
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s)) (f v : ∀ s, M s → ℝ)
    (hf : ∀ s, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (f s) (φ s '' U))
    (hv : ∀ s, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (v s) (φ s '' U))
    {α : ℝ≥0} (ha : α ≤ 1) {K : Set E} (hK : Bornology.IsBounded K) (hKU : K ⊆ U)
    (hF : UniformHolderBound α (fun s (x : K) => fderiv ℝ (f s ∘ φ s) x))
    (hV : UniformHolderBound α (fun s (x : K) => fderiv ℝ (v s ∘ φ s) x)) :
    UniformHolderBound α (fun s (x : K) => (g s).inner (φ s x)
      (gradFun (g s) (f s) (φ s x)) (gradFun (g s) (v s) (φ s x))) := by
  have hp (i : Idx) : UniformHolderBound α
      (fun s (x : K) => partialDeriv i (f s ∘ φ s) x) :=
    hF.clm (ContinuousLinearMap.apply ℝ ℝ (modelBasis n i))
  have hq (i : Idx) : UniformHolderBound α
      (fun s (x : K) => partialDeriv i (v s ∘ φ s) x) :=
    hV.clm (ContinuousLinearMap.apply ℝ ℝ (modelBasis n i))
  have hEq : (fun s (x : K) =>
      parameterGradientPair (h s).chart.principal (f s ∘ φ s) (v s ∘ φ s) x) =
      (fun s (x : K) => (g s).inner (φ s x) (gradFun (g s) (f s) (φ s x))
        (gradFun (g s) (v s) (φ s x))) :=
    funext fun s => funext fun x => (h s).chart.parameterGradientPair_eq (hf s) (hv s)
      ⟨x, hKU x.property⟩
  rw [← hEq]
  exact uniformHolderBound_sum fun i => uniformHolderBound_sum fun j =>
    ((uniformHolderBound_principal h ha hK hKU i j).mul (hp i)).mul (hq j)

theorem exists_uniformHolderBound_hessianEnergy (hr : r ≤ 1)
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s)) {N : ℝ}
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ N)
    (f : ∀ s, M s → ℝ) (hf : ∀ s, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (f s) (φ s '' U))
    (hh : ∀ s, ∀ x ∈ φ s '' U, laplacian (LeviCivita (g s)) (g s) (f s) x = 0) {V A : ℝ}
    (hv : ∀ s, ∀ x ∈ U, |f s (φ s x)| ≤ V)
    (hg : ∀ s, ∀ x ∈ U, Real.sqrt (normGradSqFun (g s) (f s) (φ s x)) ≤ A)
    {α : ℝ≥0} (hα : 0 < α) (ha : α < 1) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ UniformHolderBound α
      (fun s (x : closedBall (0 : E) t) =>
        normSq0S (g s) (φ s x) 2 (hessTensorAt (g s) (f s) (φ s x))) := by
  obtain ⟨t, ht, htr, C, hC⟩ := exists_local_hessian_holderBound_of_harmonic h f hf hh hv hg hα ha
  let K := closedBall (0 : E) t
  have hK : IsCompact K := isCompact_closedBall ..
  have hKU : K ⊆ U := closedBall_subset_ball htr
  have hF := uniformHolderBound_harmonic_differential h f hf hh hv hg hα ha hK hKU
  have hD := uniformHolderBound_of_holderOn (fun s => (hC s).2) (fun s => (hC s).1)
  let u s := f s ∘ φ s
  have hp (i : Idx) : UniformHolderBound α (fun s (x : K) => partialDeriv i (u s) x) :=
    hF.clm (ContinuousLinearMap.apply ℝ ℝ (modelBasis n i))
  have hpp (i j : Idx) : UniformHolderBound α
      (fun s (x : K) => partialDeriv i (partialDeriv j (u s)) x) := by
    have h2 := (hD.clm (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (modelBasis n i))).clm
      (ContinuousLinearMap.apply ℝ ℝ (modelBasis n j))
    have he s (x : K) : partialDeriv i (partialDeriv j (u s)) x =
        fderiv ℝ (fderiv ℝ (u s)) x (modelBasis n i) (modelBasis n j) :=
      jetDir_jetDir_eq_hessian (((h s).chart.contDiffOn_scalar_comp (hf s)).contDiffAt
        (isOpen_ball.mem_nhds (hKU x.property)) |>.of_le (by simp))
    simp_rw [he]
    exact h2
  have hc (i j : Idx) : UniformHolderBound α (fun s (x : K) =>
      parameterHessian (h s).chart.parameterConnection (u s) i j x) :=
    (hpp i j).sub (uniformHolderBound_sum fun l =>
      (uniformHolderBound_connection hr h hR hα ha hK hKU i j l).mul (hp l))
  have hpA := uniformHolderBound_principal h ha.le hK.isBounded hKU
  have hE : UniformHolderBound α (fun s (x : K) => parameterHessianEnergy (h s).chart.principal
      (h s).chart.parameterConnection (u s) x) :=
    uniformHolderBound_sum fun a => uniformHolderBound_sum fun b =>
      uniformHolderBound_sum fun c => uniformHolderBound_sum fun d =>
        (((hpA a c).mul (hpA b d)).mul (hc a b)).mul (hc c d)
  refine ⟨t, ht, htr, ?_⟩
  have he : (fun s (x : K) => parameterHessianEnergy (h s).chart.principal
      (h s).chart.parameterConnection (u s) x) = (fun s (x : K) =>
        normSq0S (g s) (φ s x) 2 (hessTensorAt (g s) (f s) (φ s x))) :=
    funext fun s => funext fun x => (h s).chart.parameterHessianEnergy_eq (hf s) ⟨x, hKU x.property⟩
  exact he ▸ hE

end DifferentialGeometry.HarmonicRadius
