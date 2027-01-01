/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorL2MetricTransport
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinPairingCompactness
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Native representation of vector Galerkin pairing limits

Physical bounds and dense compact tests construct the bounded functional and its
native Riesz representative. Convergence remains along the original subsequence.
-/
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem finite_inner_limit_bound (x : ℕ → F) (v : ℕ → F) (l : ℕ → ℝ)
    {B : ℝ} (hx : ∀ n, ‖x n‖ ≤ B)
    (hl : ∀ j, Tendsto (fun n => ⟪x n, v j⟫_ℝ) atTop (𝓝 (l j)))
    (s : Finset ℕ) (a : ℕ → ℝ) :
    |∑ j ∈ s, a j * l j| ≤ B * ‖∑ j ∈ s, a j • v j‖ := by
  have ht : Tendsto (fun n => ⟪x n, ∑ j ∈ s, a j • v j⟫_ℝ) atTop
      (𝓝 (∑ j ∈ s, a j * l j)) := by
    simp only [inner_sum, inner_smul_right]
    exact tendsto_finsetSum s (fun j _ => (hl j).const_mul (a j))
  exact le_of_tendsto ht.abs (Eventually.of_forall fun n =>
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _)))

/-- Uniformly bounded real inner-product data converging on an actually dense test
family determine one bounded functional, with convergence against every test. -/
theorem exists_continuousLinearMap_of_inner_tendsto_on_dense
    (x : ℕ → F) (v : ℕ → F) (l : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ n, ‖x n‖ ≤ B) (hv : DenseRange v)
    (hl : ∀ j, Tendsto (fun n => ⟪x n, v j⟫_ℝ) atTop (𝓝 (l j))) :
    ∃ L : F →L[ℝ] ℝ, ‖L‖ ≤ B ∧ (∀ j, L (v j) = l j) ∧
      ∀ w, Tendsto (fun n => ⟪x n, w⟫_ℝ) atTop (𝓝 (L w)) := by
  let e := Finsupp.linearCombination ℝ v
  let a := Finsupp.linearCombination ℝ l
  have he : DenseRange e := by
    apply Dense.mono (s₁ := Set.range v) ?_ hv
    rintro _ ⟨j, rfl⟩
    exact ⟨Finsupp.single j 1, by simp [e]⟩
  have hab (q : ℕ →₀ ℝ) : ‖a q‖ ≤ B * ‖e q‖ := by
    simpa only [a, e, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
      Real.norm_eq_abs] using finite_inner_limit_bound x v l hx hl q.support q
  let L : F →L[ℝ] ℝ := a.extendOfNorm e
  have hL : ‖L‖ ≤ B := LinearMap.opNorm_extendOfNorm_le he hB hab
  have hj (j : ℕ) : L (v j) = l j := by
    have hh := LinearMap.extendOfNorm_eq (f := a) (e := e) he ⟨B, hab⟩ (Finsupp.single j 1)
    simpa only [a, e, Finsupp.linearCombination_single, one_smul] using hh
  have hEq : Equicontinuous (fun n (w : F) => ⟪x n, w⟫_ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => B * r)
      (by
        have ht : Tendsto (fun r : ℝ => B * r) (𝓝 (0 : ℝ)) (𝓝 (B * 0)) :=
          (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).const_mul B
        simpa only [mul_zero] using ht)
    intro w z n
    rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _))
  refine ⟨L, hL, hj, fun w => hv.induction_on w
    (hEq.isClosed_setOfPred_tendsto L.continuous) ?_⟩
  intro j
  rw [hj]
  exact hl j

end InnerProductSpace

open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual dense-test limits, their physical span functional and bounded extension,
with a native weak representative unique on the closed slab. -/
def VectorL2PairingRepresentation (T M0 : ℝ)
    (g : ℝ → SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (X : ℕ → ∀ t : Icc (0 : ℝ) T, TensorL2 1 0 (g t.val))
    (σ : ℕ → ℕ) (l : ℕ → C(Icc (0 : ℝ) T, ℝ)) : Prop :=
  let v := fun (t : Icc (0 : ℝ) T) j => compactVectorToL2 (g t.val) (U j)
  let P := fun t => Submodule.span ℝ (Set.range (v t))
  (∀ t, DenseRange (v t)) ∧
  (∀ t (s : Finset ℕ) (a : ℕ → ℝ),
    (∑ j ∈ s, a j • v t j) = 0 → (∑ j ∈ s, a j * l j t) = 0) ∧
  (∀ t (s : Finset ℕ) (a : ℕ → ℝ),
    |∑ j ∈ s, a j * l j t| ≤ Real.sqrt M0 * ‖∑ j ∈ s, a j • v t j‖) ∧
  ∃ ell : ∀ t : Icc (0 : ℝ) T, P t →ₗ[ℝ] ℝ,
    ∃ L : ∀ t : Icc (0 : ℝ) T, TensorL2 1 0 (g t.val) →L[ℝ] ℝ,
      ∃ f : ∀ t : Icc (0 : ℝ) T, TensorL2 1 0 (g t.val),
        (∀ t (s : Finset ℕ) (a : ℕ → ℝ) (w : P t),
          w.val = (∑ j ∈ s, a j • v t j) → ell t w = ∑ j ∈ s, a j * l j t) ∧
        (∀ t (w : P t), |ell t w| ≤ Real.sqrt M0 * ‖w.val‖) ∧
        (∀ t (w : P t), L t w.val = ell t w) ∧
        (∀ t, ‖L t‖ ≤ Real.sqrt M0) ∧
        (∀ t w, L t w = ⟪f t, w⟫_ℝ) ∧
        (∀ t, ‖f t‖ ^ 2 ≤ M0) ∧
        (∀ t j, ⟪f t, v t j⟫_ℝ = l j t) ∧
        (∀ t (w : TensorL2 1 0 (g t.val)),
          Tendsto (fun k => ⟪X (σ k) t, w⟫_ℝ) atTop (𝓝 ⟪f t, w⟫_ℝ)) ∧
        (∀ t (L' : TensorL2 1 0 (g t.val) →L[ℝ] ℝ),
          (∀ j, L' (v t j) = l j t) → L' = L t) ∧
        (∀ f' : ∀ t : Icc (0 : ℝ) T, TensorL2 1 0 (g t.val),
          (∀ t j, ⟪f' t, v t j⟫_ℝ = l j t) → ∀ t, f' t = f t)

private theorem pairing_representation_of_dense
    {T M0 : ℝ} (hM0 : 0 ≤ M0) (g : ℝ → SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (X : ℕ → ∀ t : Icc (0 : ℝ) T, TensorL2 1 0 (g t.val))
    (σ : ℕ → ℕ) (l : ℕ → C(Icc (0 : ℝ) T, ℝ))
    (hU : ∀ t : Icc (0 : ℝ) T, DenseRange (fun j => compactVectorToL2 (g t.val) (U j)))
    (hX : ∀ n t, ‖X n t‖ ^ 2 ≤ M0)
    (hl : ∀ j (t : Icc (0 : ℝ) T), Tendsto (fun k =>
      ⟪X (σ k) t, compactVectorToL2 (g t.val) (U j)⟫_ℝ) atTop (𝓝 (l j t))) :
    VectorL2PairingRepresentation T M0 g U X σ l := by
  let v := fun (t : Icc (0 : ℝ) T) j => compactVectorToL2 (g t.val) (U j)
  let P := fun t => Submodule.span ℝ (Set.range (v t))
  have hx (t : Icc (0 : ℝ) T) (n : ℕ) : ‖X (σ n) t‖ ≤ Real.sqrt M0 :=
    Real.le_sqrt_of_sq_le (hX (σ n) t)
  have hfun (t : Icc (0 : ℝ) T) :
      ∃ L : TensorL2 1 0 (g t.val) →L[ℝ] ℝ,
        ‖L‖ ≤ Real.sqrt M0 ∧ (∀ j, L (v t j) = l j t) ∧
        ∀ w, Tendsto (fun k => ⟪X (σ k) t, w⟫_ℝ) atTop (𝓝 (L w)) :=
    InnerProductSpace.exists_continuousLinearMap_of_inner_tendsto_on_dense
      (fun k => X (σ k) t) (v t) (fun j => l j t) (Real.sqrt_nonneg M0)
      (hx t) (hU t) (fun j => hl j t)
  choose L hLn hLj hLt using hfun
  dsimp only [v] at hLj
  let f (t : Icc (0 : ℝ) T) :=
    (InnerProductSpace.toDual ℝ (TensorL2 1 0 (g t.val))).symm (L t)
  let ell (t : Icc (0 : ℝ) T) : P t →ₗ[ℝ] ℝ := (L t).toLinearMap.comp (P t).subtype
  have hR (t : Icc (0 : ℝ) T) (w : TensorL2 1 0 (g t.val)) :
      L t w = ⟪f t, w⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
  have htest (t : Icc (0 : ℝ) T) (j : ℕ) : ⟪f t, v t j⟫_ℝ = l j t := by
    rw [← hR]
    exact hLj t j
  have hb (t : Icc (0 : ℝ) T) (s : Finset ℕ) (a : ℕ → ℝ) :
      |∑ j ∈ s, a j * l j t| ≤ Real.sqrt M0 * ‖∑ j ∈ s, a j • v t j‖ :=
    InnerProductSpace.finite_inner_limit_bound (fun k => X (σ k) t) (v t)
      (fun j => l j t) (hx t) (fun j => hl j t) s a
  refine ⟨hU, ?_, hb, ell, L, f, ?_, ?_, ?_, hLn, hR, ?_, htest, ?_, ?_, ?_⟩
  · intro t s a hz
    have hh := hb t s a
    rw [hz, norm_zero, mul_zero] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  · intro t s a w hw
    change L t w.val = _
    rw [hw, map_sum]
    simp only [map_smul, hLj, smul_eq_mul]
  · intro t w
    change |L t w.val| ≤ _
    simpa only [Real.norm_eq_abs] using (L t).le_of_opNorm_le (hLn t) w.val
  · intro t w
    rfl
  · intro t
    calc
      ‖f t‖ ^ 2 = ‖L t‖ ^ 2 := by rw [(InnerProductSpace.toDual ℝ _).symm.norm_map]
      _ ≤ (Real.sqrt M0) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (hLn t)
      _ = M0 := Real.sq_sqrt hM0
  · intro t w
    rw [← hR]
    exact hLt t w
  · intro t L' hL'
    apply ContinuousLinearMap.ext
    intro w
    exact (hU t).induction_on w (isClosed_eq L'.continuous (L t).continuous)
      (fun j => (hL' j).trans (hLj t j).symm)
  · intro f' hf' t
    apply ext_inner_right ℝ
    intro w
    exact (hU t).induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      (fun j => (hf' t j).trans (htest t j).symm)

variable [I.Boundaryless] {D : RealTimeInterval}

/-- Native metric transport and actual scalar limits construct their physical
representative along the same indices, with no equation or energy premise. -/
theorem exists_vectorL2PairingRepresentation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (c T K M0 : ℝ) (hK : 0 ≤ K) (hM0 : 0 ≤ M0)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (w : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x w w| ≤
        K * (S.family.metric (c - t)).inner x w w) :
    let g := fun t => S.family.metric (c - t)
    ∀ (U : ℕ → compactlySupportedSmoothTangentSections I M),
      DenseRange (fun j => compactVectorToL2 (S.family.metric c) (U j)) →
    ∀ (X : ℕ → ∀ t : Icc (0 : ℝ) T, TensorL2 1 0 (g t.val)),
      (∀ n t, ‖X n t‖ ^ 2 ≤ M0) →
    ∀ (σ : ℕ → ℕ) (l : ℕ → C(Icc (0 : ℝ) T, ℝ)),
      (∀ j, TendstoUniformly (fun k (t : Icc (0 : ℝ) T) =>
        ⟪X (σ k) t, compactVectorToL2 (g t.val) (U j)⟫_ℝ) (l j) atTop) →
      VectorL2PairingRepresentation T M0 g U X σ l := by
  intro g U hU X hX σ l hl
  have hd : ∀ t : Icc (0 : ℝ) T,
      DenseRange (fun j => compactVectorToL2 (g t.val) (U j)) :=
    (exists_vectorL2MetricTransport S hS c T K hK hreg hRic).choose_spec.2.2.2 U hU
  exact pairing_representation_of_dense hM0 g U X σ l hd hX
    (fun j t => (hl j).tendsto_at t)

/-- The actual finite-field mass and scalar pairing limits have the same native
representation, without an additional equation or energy hypothesis. -/
theorem exists_vectorGalerkinPairingRepresentation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (c T K M0 : ℝ) (hK : 0 ≤ K) (hM0 : 0 ≤ M0)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (w : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x w w| ≤
        K * (S.family.metric (c - t)).inner x w w) :
    let g0 := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    ∀ (U : ℕ → compactlySupportedSmoothTangentSections I M)
      (J : ∀ n, vectorH1CountableSpan g0 U n →ₗ[ℝ]
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hJ : ∀ n w, HasCompactSupport (J n w : ∀ x, TangentSpace I x)),
      VectorH1ProjectionFamily g0 U J hJ →
    ∀ γ : ∀ n, ℝ → vectorH1CountableSpan g0 U n,
      (∀ n t, t ∈ Icc (0 : ℝ) T →
        vectorGalerkinMass (g t) (J n) (hJ n) (γ n t) (γ n t) ≤ M0) →
    ∀ (σ : ℕ → ℕ) (l : ℕ → C(Icc (0 : ℝ) T, ℝ)),
      (∀ j, TendstoUniformly (fun k (t : Icc (0 : ℝ) T) =>
        vectorFieldMassPairing (g t.val) (J (σ k) (γ (σ k) t.val)) (U j).val)
          (l j) atTop) →
      VectorL2PairingRepresentation T M0 g U
        (fun n t => vectorCoreToL2 (g t.val) (J n) (hJ n) (γ n t.val)) σ l := by
  intro g0 g U J hJ hF γ hmass σ l hl
  have hX (n : ℕ) (t : Icc (0 : ℝ) T) :
      ‖vectorCoreToL2 (g t.val) (J n) (hJ n) (γ n t.val)‖ ^ 2 ≤ M0 := by
    rw [norm_sq_vectorCoreToL2]
    exact hmass n t.val t.property
  have hpair (n : ℕ) (t : Icc (0 : ℝ) T) (j : ℕ) :
      ⟪vectorCoreToL2 (g t.val) (J n) (hJ n) (γ n t.val),
        compactVectorToL2 (g t.val) (U j)⟫_ℝ =
      vectorFieldMassPairing (g t.val) (J n (γ n t.val)) (U j).val :=
    inner_compactVectorToL2 (g t.val) ⟨J n (γ n t.val), hJ n (γ n t.val)⟩ (U j)
  apply exists_vectorL2PairingRepresentation S hS c T K M0 hK hM0 hreg hRic U hF.2.1
    (fun n t => vectorCoreToL2 (g t.val) (J n) (hJ n) (γ n t.val)) hX σ l
  intro j
  change TendstoUniformly (fun k (t : Icc (0 : ℝ) T) =>
    ⟪vectorCoreToL2 (g t.val) (J (σ k)) (hJ (σ k)) (γ (σ k) t.val),
      compactVectorToL2 (g t.val) (U j)⟫_ℝ) (l j) atTop
  simpa only [hpair] using hl j

end DifferentialGeometry.PDE.RicciFlow
