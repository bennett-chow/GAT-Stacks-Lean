/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.HigherRegularity

/-! # Changing constant frames in weak elliptic divergence equations -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal Matrix
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

def standardPrincipal (b : ι → E) (A : ι → ι → E → ℝ) (p q : Fin n) (x : E) : ℝ :=
  ∑ i, ∑ j, b i p * A i j x * b j q

omit [Fintype ι] in
theorem basisMatrix_mulVec_injective (b : Module.Basis ι ℝ E) :
    Function.Injective (Matrix.mulVec (fun (i : ι) (p : Fin n) => b i p)) := by
  classical
  intro ξ η h
  let l (ξ : Fin n → ℝ) : E →L[ℝ] ℝ := ∑ p, ξ p • EuclideanSpace.proj p
  have hlin : (l ξ).toLinearMap = (l η).toLinearMap := b.ext fun i => by
    change (∑ p : Fin n, ξ p • EuclideanSpace.proj p : E →L[ℝ] ℝ) (b i) = _
    change (∑ p : Fin n, ξ p • EuclideanSpace.proj p : E →L[ℝ] ℝ) (b i) =
      (∑ p : Fin n, η p • EuclideanSpace.proj p : E →L[ℝ] ℝ) (b i)
    simp only [sum_apply, smul_apply, smul_eq_mul]
    change (∑ p, ξ p * b i p) = ∑ p, η p * b i p
    simpa only [Matrix.mulVec, dotProduct, mul_comm] using congrFun h i
  have heq : l ξ = l η := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hlin v
  funext p
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L (e p)) heq
  simpa [l, sum_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply] using hh

theorem standardPrincipal_posDef (b : Module.Basis ι ℝ E) {A : ι → ι → E → ℝ} {x : E}
    (h : Matrix.PosDef (fun i j => A i j x)) :
    Matrix.PosDef (fun i j => standardPrincipal b A i j x) := by
  let P : Matrix ι (Fin n) ℝ := fun i j => b i j
  let Q : Matrix ι ι ℝ := Matrix.of fun i j => A i j x
  have hh := (show Q.PosDef from h).conjTranspose_mul_mul_same (B := P)
    (basisMatrix_mulVec_injective b)
  have heq : Pᴴ * Q * P = Matrix.of (fun p q => standardPrincipal b A p q x) := by
    ext p q
    change (Pᴴ * Q * P) p q = ∑ i, ∑ j, b i p * A i j x * b j q
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  rwa [heq] at hh

theorem jetDir_eq_basis (b : Module.Basis ι ℝ E) (v : E) (u : E → ℝ) (x : E) :
    jetDir v u x = ∑ i, b.repr v i * jetDir (b i) u x := by
  calc
    _ = (fderiv ℝ u x) (∑ i, b.repr v i • b i) := congrArg (fderiv ℝ u x) (b.sum_repr v).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, jetDir]

theorem jetDir_eq_standard (v : E) (u : E → ℝ) (x : E) :
    jetDir v u x = ∑ p, v p * jetDir (e p) u x :=
  jetDir_eq_basis (EuclideanSpace.basisFun _ ℝ).toBasis v u x

theorem standard_frameFlux (b : ι → E) (A : ι → ι → E → ℝ) (u : E → ℝ) (p : Fin n) (x : E) :
    frameFlux e (standardPrincipal b A) u p x = ∑ i, b i p * frameFlux b A u i x := by
  simp only [frameFlux, standardPrincipal, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ q, ∑ j, b i p * A i j x * b j q * jetDir (e q) u x := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ q, b i p * A i j x * b j q * jetDir (e q) u x :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [jetDir_eq_standard (b j), Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring

theorem HasFrameDivergence.to_standard {b : ι → E} {A : ι → ι → E → ℝ} {u f : E → ℝ}
    {U : Set E} (h : HasFrameDivergence b U (frameFlux b A u) f) :
    HasFrameDivergence e U (frameFlux e (standardPrincipal b A) u) f := by
  intro ψ hψ hc hs
  apply Eq.trans _ (h ψ hψ hc hs)
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  congr 1
  simp only [standard_frameFlux, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ p, jetDir (e p) ψ x * (b i p * frameFlux b A u i x)) =
    jetDir (b i) ψ x * frameFlux b A u i x
  rw [jetDir_eq_standard (b i), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem hasHolderJet_standardPrincipal {α : ℝ≥0} {U : Set E} (hU : IsOpen U) (hα : 0 < α)
    {k : ℕ} (b : ι → E) {A : ι → ι → E → ℝ} (h : ∀ i j, HasHolderJet α U k (A i j))
    (p q : Fin n) : HasHolderJet α U k (standardPrincipal b A p q) :=
  hasHolderJet_sum hU fun i => hasHolderJet_sum hU fun j =>
    (((hasHolderJet_const hU (b i p)).mul hU hα (h i j)).mul hU hα (hasHolderJet_const hU (b j q)))

omit [Fintype ι] in
theorem hasHolderJet_succ_of_frame_partials [Finite ι] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) {k : ℕ} (b : Module.Basis ι ℝ E) {u : E → ℝ} (hu : HasHolderJet α U k u)
    (hD : DifferentiableOn ℝ u U) (h : ∀ i, HasHolderJet α U k (jetDir (b i) u)) :
    HasHolderJet α U (k + 1) u := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨hu, hD, fun v => ?_⟩
  have hh := hasHolderJet_sum hU fun i => (hasHolderJet_const hU (b.repr v i)).mul hU hα (h i)
  exact hh.congr hU fun x _ => (jetDir_eq_basis b v u x).symm

end DifferentialGeometry.HarmonicRadius
