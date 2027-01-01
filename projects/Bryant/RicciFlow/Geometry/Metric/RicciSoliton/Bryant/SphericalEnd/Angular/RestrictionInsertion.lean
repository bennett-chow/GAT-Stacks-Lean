/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DeviationJets

/-! # The normal insertion in the level restriction formula

The product of Ricci with the insertion of the potential gradient into an arbitrary
slot is a single metric trace of a permuted product of smooth covariant tensors.
This expression has two more powers of inverse length scale than the input field.
-/

noncomputable section
open Function Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {k d : ℕ}
local notation "Field" => Tensor0SField (I := I₄) (M := M) (n := ∞)

private def insertionEquiv (i : Fin k) : Fin (2+(1+k)) ≃ Fin ((k+1)+2) :=
  ((finCongr (by omega)).trans (Equiv.swap 0 ((0 : Fin (k+1)).succ.succ))).trans
    (Equiv.swap (0 : Fin (k+2)).succ i.succ.succ.succ)

/-- The Ricci and gradient insertion in slot `i`, with the derivative slot first. -/
def levelNormalInsertion (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (A : Field k) (i : Fin k) : Field (k+1) :=
  metricTraceFirstTwoField g (Tensor0SField.domDomCongr ∞ (insertionEquiv i)
    (tensor0SFieldProduct ∞ (metricRicci g)
      (tensor0SFieldProduct ∞ (metricDualOneForm g (gradG g f)) A)))

theorem levelNormalInsertion_scaleJets {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (hs : PositiveSolitonChart g f) (hr : EndScaleJets g f (metricRicci g) 2)
    {A : Field k} (hA : EndScaleJets g f A d) (i : Fin k) :
    EndScaleJets g f (levelNormalInsertion g f A i) (d+2) := by
  simpa [levelNormalInsertion, Nat.add_comm] using
    ((hr.product ((potentialDual_scaleJets hs hr).product hA)).permute
      (insertionEquiv i)).metricTrace

private theorem insertionEquiv_slots {U : Type*} (i : Fin k) (n X : U) (v : Fin k → U) :
    let z := Fin.cons n (Fin.cons n (Fin.cons X v)) ∘ insertionEquiv i
    (z ∘ Fin.castAdd (1+k)) = ![X, v i] ∧
      (z ∘ Fin.natAdd 2 ∘ Fin.castAdd k) = (fun _ : Fin 1 => n) ∧
      (z ∘ Fin.natAdd 2 ∘ Fin.natAdd 1) = update v i n := by
  dsimp only
  let one : Fin ((k+1)+2) := (0 : Fin (k+2)).succ
  let two : Fin ((k+1)+2) := (0 : Fin (k+1)).succ.succ
  let loc (j : Fin k) := j.succ.succ.succ
  let σ : Fin ((k+1)+2) ≃ Fin ((k+1)+2) := (Equiv.swap 0 two).trans (Equiv.swap one (loc i))
  have hone : one.val = 1 := rfl
  have htwo : two.val = 2 := rfl
  have hzero : (0 : Fin ((k+1)+2)).val = 0 := rfl
  have hv (j : Fin k) : (loc j).val = j.val+3 := rfl
  have h₀ : σ 0 = two := by
    change Equiv.swap one (loc i) (Equiv.swap 0 two 0) = two
    rw [Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
      have he := congrArg Fin.val h <;> simp only [hone,htwo,hv] at he <;> omega
  have h₁ : σ one = loc i := by
    have h : Equiv.swap 0 two one = one := by
      apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
        have he := congrArg Fin.val h <;> simp only [hone,htwo,hzero] at he <;> omega
    exact (congrArg (Equiv.swap one (loc i)) h).trans (Equiv.swap_apply_left ..)
  have h₂ : σ two = 0 := by
    change Equiv.swap one (loc i) (Equiv.swap 0 two two) = 0
    rw [Equiv.swap_apply_right]
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
      have he := congrArg Fin.val h <;> simp only [hone,hzero,hv] at he <;> omega
  have hloc (j : Fin k) : σ (loc j) = if j = i then one else loc j := by
    have h : Equiv.swap 0 two (loc j) = loc j := by
      apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
        have he := congrArg Fin.val h <;> simp only [hv,hzero,htwo] at he <;> omega
    change Equiv.swap one (loc i) (Equiv.swap 0 two (loc j)) = _
    rw [h]
    split_ifs with hji
    · subst j
      exact Equiv.swap_apply_right ..
    · apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have he := congrArg Fin.val h
        rw [hv,hone] at he
        omega
      · intro h
        have he := congrArg Fin.val h
        rw [hv,hv] at he
        exact hji (Fin.ext (by omega))
  let a : Fin ((k+1)+2) → U := Fin.cons n (Fin.cons n (Fin.cons X v))
  constructor
  · funext j
    fin_cases j
    · change a (σ 0) = X
      rw [h₀]
      rfl
    · change a (σ one) = v i
      rw [h₁]
      rfl
  constructor
  · funext j
    fin_cases j
    change a (σ two) = n
    rw [h₂]
    rfl
  · funext j
    change a (σ (Fin.cast (by omega) (Fin.natAdd 2 (Fin.natAdd 1 j)))) = update v i n j
    have he : Fin.cast (by omega) (Fin.natAdd 2 (Fin.natAdd 1 j)) = loc j := by
      apply Fin.ext
      change 2+(1+j.val) = (loc j).val
      rw [hv]
      omega
    rw [he,hloc]
    split_ifs with h
    · subst j
      simp [a,one]
    · simp [a,loc,update_of_ne h]

theorem levelNormalInsertion_apply (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (A : Field k) (i : Fin k) (p : M) (X : TangentSpace I₄ p) (v : Fin k → TangentSpace I₄ p) :
    levelNormalInsertion g f A i p (Fin.cons X v) =
      ricciTensor g p X (v i) * A p (update v i (gradFun g f p)) := by
  classical
  obtain ⟨e, he⟩ := BryantComparison.exists_frame g p finrank_euclideanSpace_fin
  let G := gradFun g f p
  let L := (A p).toMultilinearMap.toLinearMap v i
  have hcoord (j : Fin 4) : e.coord j G = g.inner p G (e j) := by
    have h := coord_eq_sum_inverseMetric_mul_inner g p e _
      (metricInverseInBasis_of_orthonormal g e he) j G
    simpa [identityInvMetric,diagonalInvMetric,g.symm p (e j) G] using h
  have hsum : ∑ j, g.inner p G (e j) * A p (update v i (e j)) = L G := by
    conv_rhs => rw [← e.sum_repr G, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, ← hcoord]
    rfl
  rw [levelNormalInsertion,traceField_frame g _ p e he]
  calc
    _ = ∑ j, ricciTensor g p X (v i) * (g.inner p G (e j) * A p (update v i (e j))) := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨h₁,h₂,h₃⟩ := insertionEquiv_slots i (e j) X v
      simp only [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
        tensor0SField_product_apply]
      change metricRicci g p ((Fin.cons (e j) (Fin.cons (e j) (Fin.cons X v)) ∘ _) ∘ _) *
        (metricDualOneForm g (gradG g f) p
          (((Fin.cons (e j) (Fin.cons (e j) (Fin.cons X v)) ∘ _) ∘ _) ∘ _) *
          A p (((Fin.cons (e j) (Fin.cons (e j) (Fin.cons X v)) ∘ _) ∘ _) ∘ _)) = _
      simp only [Function.comp_assoc] at h₁ h₂ h₃ ⊢
      rw [h₁,h₂,h₃]
      rw [show ![X, v i] = vec2 (I := I₄) X (v i) from by funext a; fin_cases a <;> rfl]
      rw [← metricRicciAt_apply_eq_ricciTensor]
      rfl
    _ = _ := by rw [← Finset.mul_sum, hsum]; rfl

end BryantBlueprint.NormalEndChart
