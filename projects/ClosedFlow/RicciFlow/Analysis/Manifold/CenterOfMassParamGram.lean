/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParam
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Gram matrices as inputs of the parametrised centre of mass

The frozen statement (G2), `ParamCenterOfMassConvergenceStatement`, takes metrics as bilinear
forms `G k : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ`. The chart Gram metrics of the local atlas (`lrstGram`,
`lrstChartGram`) are matrices `ℝ × E → Fin d → Fin d → ℝ` in a basis (`chartModelBasis`). This
file bridges the two formats; everything here is proved.

* `gramToBilin b` is the continuous linear equivalence sending a Gram matrix `G` to the bilinear
  form `B` with `B (b i) (b j) = G i j` (`gramToBilin_apply_basis`), so that
  `B v w = ∑ i j, (b.repr v i) G i j (b.repr w j)` (`gramToBilin_apply`).
* `mapCInfConvergenceOnCompacts_continuousLinearEquiv_comp`: `C^∞` convergence on compacta is
  preserved by left composition with a fixed continuous linear equivalence. No smoothness of the
  sequence is needed, since `iteratedFDeriv` commutes with such a composition unconditionally.
* Eventual `ContDiffAt` on compacta transfers (`eventually_contDiffAt_gramToBilin`).
* `isCoordMetricOn_gramToBilin`: a smooth symmetric Gram matrix with positive quadratic form
  gives a coordinate metric; `isCoordMetricOn_gramToBilin_of_posDef` takes `Matrix.PosDef`.
* `paramCenterOfMassConvergence_of_gram`: (G2) applied to Gram-matrix inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

section Gram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

/-- The `i`-th coordinate functional of a basis, as a continuous linear map. -/
def basisCoordCLM (i : Fin d) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (b.coord i)

@[simp] theorem basisCoordCLM_apply (i : Fin d) (v : E) : basisCoordCLM b i v = b.repr v i :=
  rfl

/-- Gram matrices in the basis `b` and bilinear forms, as a linear equivalence. -/
def gramToBilinLinearEquiv : (Fin d → Fin d → ℝ) ≃ₗ[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) where
  toFun G := ∑ i, ∑ j, G i j • (basisCoordCLM b i).smulRight (basisCoordCLM b j)
  invFun B := fun i j => B (b i) (b j)
  map_add' G H := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c G := by simp [Finset.smul_sum, smul_smul]
  left_inv G := by
    funext k l
    simp [Finsupp.single_apply]
  right_inv B := by
    refine ContinuousLinearMap.coe_injective (b.ext fun k => ?_)
    refine ContinuousLinearMap.coe_injective (b.ext fun l => ?_)
    simp [Finsupp.single_apply]

/-- **Gram matrix to bilinear form.** The continuous linear equivalence sending a Gram matrix
`G` in the basis `b` to the bilinear form `B` with `B (b i) (b j) = G i j`. -/
def gramToBilin : (Fin d → Fin d → ℝ) ≃L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (gramToBilinLinearEquiv b).toContinuousLinearEquiv

theorem gramToBilin_apply (G : Fin d → Fin d → ℝ) (v w : E) :
    gramToBilin b G v w = ∑ i, ∑ j, b.repr v i * G i j * b.repr w j := by
  change (∑ i, ∑ j, G i j • (basisCoordCLM b i).smulRight (basisCoordCLM b j)) v w = _
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, basisCoordCLM_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

@[simp] theorem gramToBilin_apply_basis (G : Fin d → Fin d → ℝ) (i j : Fin d) :
    gramToBilin b G (b i) (b j) = G i j :=
  congrFun (congrFun ((gramToBilinLinearEquiv b).left_inv G) i) j

@[simp] theorem gramToBilin_symm_apply (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (gramToBilin b).symm B = fun i j => B (b i) (b j) :=
  rfl

end Gram

section Convergence

variable {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `C^∞` convergence on compacta is preserved by left composition with a fixed continuous
linear equivalence. No smoothness of the sequence or the limit is assumed. -/
theorem mapCInfConvergenceOnCompacts_continuousLinearEquiv_comp {U : Set X}
    {Φ : ℕ → X → F} {Φinf : X → F} (e : F ≃L[ℝ] G)
    (h : MapCInfConvergenceOnCompacts U Φ Φinf) :
    MapCInfConvergenceOnCompacts U (fun k => e ∘ Φ k) (e ∘ Φinf) := by
  intro K hK hKU p ε hε
  have hL1 : (0 : ℝ) < ‖(e : F →L[ℝ] G)‖ + 1 := by positivity
  obtain ⟨k0, hk0⟩ := h K hK hKU p (ε / (‖(e : F →L[ℝ] G)‖ + 1)) (div_pos hε hL1)
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have heq : (fun y => (e ∘ Φ k) y - (e ∘ Φinf) y) = e ∘ fun y => Φ k y - Φinf y := by
    funext y
    simp
  have hbase : ‖iteratedFDeriv ℝ r (fun y => Φ k y - Φinf y) x‖ ≤
      ε / (‖(e : F →L[ℝ] G)‖ + 1) := hk0 k hk r hr x hx
  simp only [mapDerivNorm]
  rw [heq, e.iteratedFDeriv_comp_left]
  calc ‖(e : F →L[ℝ] G).compContinuousMultilinearMap
          (iteratedFDeriv ℝ r (fun y => Φ k y - Φinf y) x)‖
      ≤ ‖(e : F →L[ℝ] G)‖ * ‖iteratedFDeriv ℝ r (fun y => Φ k y - Φinf y) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ (‖(e : F →L[ℝ] G)‖ + 1) * (ε / (‖(e : F →L[ℝ] G)‖ + 1)) :=
        mul_le_mul (by linarith [norm_nonneg (e : F →L[ℝ] G)]) hbase (norm_nonneg _) hL1.le
    _ = ε := mul_div_cancel₀ ε hL1.ne'

end Convergence

section Transfer

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

/-- `C^∞` convergence of Gram matrices gives `C^∞` convergence of the bilinear forms. -/
theorem mapCInfConvergenceOnCompacts_gramToBilin {U : Set X}
    {G : ℕ → X → Fin d → Fin d → ℝ} {Ginf : X → Fin d → Fin d → ℝ}
    (h : MapCInfConvergenceOnCompacts U G Ginf) :
    MapCInfConvergenceOnCompacts U (fun k q => gramToBilin b (G k q))
      (fun q => gramToBilin b (Ginf q)) :=
  mapCInfConvergenceOnCompacts_continuousLinearEquiv_comp (gramToBilin b) h

theorem contDiffAt_gramToBilin {n : WithTop ℕ∞} {G : X → Fin d → Fin d → ℝ} {q : X}
    (h : ContDiffAt ℝ n G q) : ContDiffAt ℝ n (fun q => gramToBilin b (G q)) q :=
  (gramToBilin b).contDiff.contDiffAt.comp q h

theorem contDiffOn_gramToBilin {n : WithTop ℕ∞} {G : X → Fin d → Fin d → ℝ} {s : Set X}
    (h : ContDiffOn ℝ n G s) : ContDiffOn ℝ n (fun q => gramToBilin b (G q)) s :=
  (gramToBilin b).contDiff.comp_contDiffOn h

/-- Eventual smoothness on compacta transfers from Gram matrices to bilinear forms. -/
theorem eventually_contDiffAt_gramToBilin {Ω : Set X} {G : ℕ → X → Fin d → Fin d → ℝ}
    (h : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) :
    ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K,
      ContDiffAt ℝ ∞ (fun q => gramToBilin b (G k q)) q :=
  fun K hKΩ hK => (h K hKΩ hK).mono fun _ hk q hq => contDiffAt_gramToBilin b (hk q hq)

/-- **Coordinate metric from a Gram matrix.** A Gram matrix family that is `C^∞` on `Ω`,
symmetric, and has positive quadratic form at every point of `Ω` gives a coordinate metric. -/
theorem isCoordMetricOn_gramToBilin {Ω : Set X} {G : X → Fin d → Fin d → ℝ}
    (hG : ContDiffOn ℝ ∞ G Ω) (hsymm : ∀ q ∈ Ω, ∀ i j, G q i j = G q j i)
    (hpos : ∀ q ∈ Ω, ∀ x : Fin d → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * G q i j * x j) :
    IsCoordMetricOn Ω (fun q => gramToBilin b (G q)) := by
  refine ⟨contDiffOn_gramToBilin b hG, fun q hq v w => ?_, fun q hq v hv => ?_⟩
  · rw [gramToBilin_apply, gramToBilin_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm q hq]
    ring
  · rw [gramToBilin_apply]
    refine hpos q hq _ fun h0 => hv ?_
    have hr : b.repr v = 0 := by
      ext i
      exact congrFun h0 i
    simpa using hr

/-- `isCoordMetricOn_gramToBilin` with `Matrix.PosDef` (which includes symmetry). -/
theorem isCoordMetricOn_gramToBilin_of_posDef {Ω : Set X} {G : X → Fin d → Fin d → ℝ}
    (hG : ContDiffOn ℝ ∞ G Ω) (hpd : ∀ q ∈ Ω, Matrix.PosDef (Matrix.of (G q))) :
    IsCoordMetricOn Ω (fun q => gramToBilin b (G q)) := by
  refine isCoordMetricOn_gramToBilin b hG (fun q hq i j => ?_) (fun q hq x hx => ?_)
  · have h := congrFun (congrFun (hpd q hq).1 j) i
    simpa [Matrix.conjTranspose_apply] using h
  · have h := (hpd q hq).2 (x := Finsupp.equivFunOnFinite.symm x)
      fun h0 => hx (by
        have h1 := congrArg Finsupp.equivFunOnFinite h0
        rw [Equiv.apply_symm_apply] at h1
        exact h1.trans (funext fun i => by simp [Finsupp.equivFunOnFinite]))
    simpa [Finsupp.sum_fintype] using h

end Transfer

/-- **(G2) with Gram-matrix inputs.** The conclusion of `ParamCenterOfMassConvergenceStatement`
for the bilinear forms `gramToBilin b ∘ G k`, from hypotheses on Gram matrices in a basis `b`:
a smooth symmetric positive Gram matrix limit, eventual smoothness on compacta, and `C^∞`
convergence on compacta of the Gram matrices. -/
theorem paramCenterOfMassConvergence_of_gram (hG2 : ParamCenterOfMassConvergenceStatement)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (Ω : Set (ℝ × E)) (hΩ : IsOpen Ω)
    (G : ℕ → ℝ × E → Fin d → Fin d → ℝ) (Ginf : ℝ × E → Fin d → Fin d → ℝ)
    (hGinf : ContDiffOn ℝ ∞ Ginf Ω) (hsymm : ∀ q ∈ Ω, ∀ i j, Ginf q i j = Ginf q j i)
    (hpos : ∀ q ∈ Ω, ∀ x : Fin d → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * Ginf q i j * x j)
    (hGs : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q)
    (hconv : MapCInfConvergenceOnCompacts Ω G Ginf) :
    ∀ (ι : Type) [Countable ι] (W : ι → Set (ℝ × E)) (τ : ι → ℕ → ℝ × E → E)
      (lam : ι → ℝ × E → ℝ),
    (∀ β, IsOpen (W β) ∧ W β ⊆ Ω) →
    (∀ β, ∀ K ⊆ W β, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (τ β k) q) →
    (∀ β, MapCInfConvergenceOnCompacts (W β) (τ β) Prod.snd) →
    (∀ β, ContDiffOn ℝ ∞ (lam β) Ω) → (∀ β, ∀ q ∈ Ω, 0 ≤ lam β q) →
    (∀ β, Ω ∩ closure (Ω ∩ Function.support (lam β)) ⊆ W β) →
    (∀ q ∈ Ω, ∃ N ∈ 𝓝 q, {β | (N ∩ Function.support (lam β)).Nonempty}.Finite) →
    ∀ S ⊆ Ω, IsOpen S → (∀ q ∈ S, ∑ᶠ β, lam β q = 1) →
    ∃ Θ : ℕ → ℝ × E → E,
      (∀ K ⊆ S, IsCompact K → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ q ∈ K,
        Θ k q ∈ Metric.ball q.2 r ∧ ∀ y ∈ Metric.ball q.2 r,
          (IsMinOn (coordCenterEnergy {x | (q.1, x) ∈ Ω}
              (fun x => gramToBilin b (G k (q.1, x)))
              (fun β => lam β q) (fun β => τ β k q)) (Metric.ball q.2 r) y ↔ y = Θ k q)) ∧
      (∀ K ⊆ S, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (Θ k) q) ∧
      MapCInfConvergenceOnCompacts S Θ Prod.snd :=
  hG2 E Ω hΩ (fun k q => gramToBilin b (G k q)) (fun q => gramToBilin b (Ginf q))
    (isCoordMetricOn_gramToBilin b hGinf hsymm hpos) (eventually_contDiffAt_gramToBilin b hGs)
    (mapCInfConvergenceOnCompacts_gramToBilin b hconv)

end RicciFlow.Analysis.Manifold
