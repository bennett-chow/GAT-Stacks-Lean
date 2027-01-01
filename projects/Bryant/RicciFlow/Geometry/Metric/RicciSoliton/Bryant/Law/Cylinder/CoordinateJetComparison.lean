/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ModelCovariantJets

/-! # Converting uniform covariant derivative bounds to ordinary coordinate derivatives

This is the bounded-family counterpart of the fixed-end polynomial comparison
in `Bryant.Rigidity.Source.CovariantJetBounds`. Only the inverse bound at order
zero enters as a separate input.
-/

noncomputable section
open Filter Set Manifold
open scoped Topology Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
local notation "Cov" => Tensor0SField (I := I₄) (M := Cart) ∞
local notation "basis₄" => EuclideanSpace.basisFun (Fin 4) ℝ
variable {ι : Type*} {L : Filter ι} {p : ι → Cart}

private def basisDerivative (j : Fin 4) : (Cart →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (basis₄ j)

private theorem basisDerivative_separates (A : Cart →L[ℝ] ℝ) (h : ∀ j, basisDerivative j A = 0) :
    A = 0 := by
  ext v
  change ∀ j, A (basis₄ j) = 0 at h
  have he := congrArg A ((basis₄).sum_repr' v)
  simpa only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero, zero_apply] using he.symm

private theorem update_sum {d : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin d => Cart) ℝ)
    (v : Fin d → Cart) (j : Fin d) (w : Cart) :
    T (Function.update v j w) =
      ∑ a : Fin 4, ⟪basis₄ a, w⟫_ℝ * T (Function.update v j (basis₄ a)) := by
  let Q := T.toMultilinearMap.toLinearMap v j
  change Q w = ∑ a : Fin 4, ⟪basis₄ a, w⟫_ℝ * Q (basis₄ a)
  calc Q w = Q (∑ a, ⟪basis₄ a, w⟫_ℝ • basis₄ a) := congrArg Q ((basis₄).sum_repr' w).symm
       _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

theorem movingJet_coordinateConnection {n : ℕ} {G : ι → Cart → CartesianBilinear}
    (hG : MovingJetBound L p (n + 1) G)
    (hI : MovingJetBound L p n (fun i x => (G i x).inverse))
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (G i) (p i) ∧ (G i (p i)).IsInvertible) (a b : Cart) :
    MovingJetBound L p n (fun i => coordinateConnection (G i) a b) := by
  have hd := hs.mono fun _ hi => hi.1.fderiv_right (m := ∞) le_rfl
  have hk := hG.fderiv.clm (koszulPair a b) hd
  apply hI.bilinear hk (ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ Cart))
  exact hs.mono fun i hi => ⟨hi.2.contDiffAt_map_inverse.comp _ hi.1,
    (koszulPair a b).contDiff.contDiffAt.comp _ (hi.1.fderiv_right (m := ∞) le_rfl)⟩

/-- From zeroth-order component bounds at all covariant orders, control the first
`n` Cartesian derivatives in a family whose metric has `n` bounded derivatives. -/
theorem modelCovComponent_movingJets {r : ℕ} (g : ι → Metric₄) (A : ι → Cov r) (n : ℕ)
    (hG : MovingJetBound L p n (fun i => euclideanGram (g i)))
    (hI : MovingJetBound L p 0 (fun i x => (euclideanGram (g i) x).inverse))
    (hval : ∀ k (v : Fin (r + k) → Cart),
      MovingJetBound L p 0 (fun i => modelCovComponent (g i) (A i) k v))
    (k : ℕ) (v : Fin (r + k) → Cart) :
    MovingJetBound L p n (fun i => modelCovComponent (g i) (A i) k v) := by
  let G := fun i => euclideanGram (g i)
  have hgi : ∀ᶠ i in L, ContDiffAt ℝ ∞ (G i) (p i) ∧ (G i (p i)).IsInvertible :=
    .of_forall fun i => ⟨(contDiff_metric_inner (g i)).contDiffAt,euclideanGram_invertible ..⟩
  let U := fun k (v : Fin (r + k) → Cart) i => modelCovComponent (g i) (A i) k v
  have hsm (k) (v : Fin (r + k) → Cart) : ∀ᶠ i in L, ContDiffAt ℝ ∞ (U k v i) (p i) :=
    .of_forall fun i => modelCovComponent_smooth (g i) (A i) k v (p i)
  induction n generalizing k with
  | zero => exact hval k v
  | succ n ih =>
    have hprev := ih (hG.mono (Nat.le_succ n))
    have hc (a b : Cart) := movingJet_coordinateConnection hG
      ((hG.mono (Nat.le_succ n)).inverseGram hgi hI) hgi a b
    have hcs (a b : Cart) := hgi.mono fun i hi => coordinateConnection_smooth hi.1 hi.2 a b
    apply MovingJetBound.succ_of_fderiv (hval k v)
    apply MovingJetBound.of_components basisDerivative basisDerivative_separates
      ((hsm k v).mono fun i hi => hi.fderiv_right (m := ∞) le_rfl)
    intro l
    let q := fun (j : Fin (r + k)) (a : Fin 4) i =>
      (innerSL ℝ (basis₄ a)) ∘ coordinateConnection (G i) (basis₄ l) (v j)
    let b := fun (j : Fin (r + k)) (a : Fin 4) => U k (Function.update v j (basis₄ a))
    have hq (j a) := (hc (basis₄ l) (v j)).clm (innerSL ℝ (basis₄ a)) (hcs _ _)
    have hqs (j a) : ∀ᶠ i in L, ContDiffAt ℝ ∞ (q j a i) (p i) :=
      (hcs (basis₄ l) (v j)).mono fun i hi => (innerSL ℝ (basis₄ a)).contDiff.contDiffAt.comp _ hi
    have hterm (j a) : MovingJetBound L p n (fun i x => q j a i x * b j a i x) :=
      (hq j a).bilinear (hprev k (Function.update v j (basis₄ a))) (ContinuousLinearMap.mul ℝ ℝ)
        ((hqs j a).and (hsm _ _))
    have hterms (j a) : ∀ᶠ i in L, ContDiffAt ℝ ∞ (fun x => q j a i x * b j a i x) (p i) :=
      ((hqs j a).and (hsm k (Function.update v j (basis₄ a)))).mono fun i hi => hi.1.mul hi.2
    have hS (j) := MovingJetBound.sum Finset.univ (fun a _ => hterms j a) (fun a _ => hterm j a)
    have hSs (j) : ∀ᶠ i in L, ContDiffAt ℝ ∞ (fun x => ∑ a, q j a i x * b j a i x) (p i) :=
      (Filter.eventually_all.mpr (hterms j)).mono fun i hi => ContDiffAt.sum fun a _ => hi a
    have htotal := MovingJetBound.sum Finset.univ (fun j _ => hSs j) (fun j _ => hS j)
    have hts : ∀ᶠ i in L, ContDiffAt ℝ ∞ (fun x => ∑ j, ∑ a, q j a i x * b j a i x) (p i) :=
      (Filter.eventually_all.mpr hSs).mono fun i hi => ContDiffAt.sum fun j _ => hi j
    apply ((hprev (k + 1) (Fin.cons (basis₄ l) v)).add htotal ((hsm _ _).and hts)).congr
    apply Eventually.of_forall
    intro i
    apply Eventually.of_forall
    intro x
    change _ + _ = fderiv ℝ (modelCovComponent (g i) (A i) k v) x (basis₄ l)
    rw [fderiv_modelCovComponent]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (update_sum (iterCov (g i) r (A i) k x) v j _).symm

/-- For a scalar the first covariant derivative is its ordinary differential.
This supplies one extra ordinary derivative at unchanged metric regularity. -/
theorem scalarComponent_movingJets (g : ι → Metric₄) (A : ι → Cov 0) (n : ℕ)
    (hG : MovingJetBound L p n (fun i => euclideanGram (g i)))
    (hI : MovingJetBound L p 0 (fun i x => (euclideanGram (g i) x).inverse))
    (hval : ∀ k (v : Fin (0 + k) → Cart),
      MovingJetBound L p 0 (fun i => modelCovComponent (g i) (A i) k v)) :
    MovingJetBound L p (n + 1) (fun i => modelCovComponent (g i) (A i) 0 Fin.elim0) := by
  have h := modelCovComponent_movingJets g A n hG hI hval
  apply MovingJetBound.succ_of_fderiv (hval 0 Fin.elim0)
  apply MovingJetBound.of_components basisDerivative basisDerivative_separates
  · exact .of_forall fun i =>
      (modelCovComponent_smooth (g i) (A i) 0 Fin.elim0 (p i)).fderiv_right (m := ∞) le_rfl
  intro l
  apply (h 1 (Fin.cons (basis₄ l) Fin.elim0)).congr
  refine .of_forall fun i => .of_forall fun x => ?_
  change _ = fderiv ℝ (modelCovComponent (g i) (A i) 0 Fin.elim0) x (basis₄ l)
  rw [fderiv_modelCovComponent]
  simp

end BryantLaw
