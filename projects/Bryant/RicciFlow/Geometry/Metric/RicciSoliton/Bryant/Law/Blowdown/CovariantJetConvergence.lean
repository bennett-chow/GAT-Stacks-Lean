/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.JetConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CoordinateJetComparison

/-! # Convergence of genuine covariant derivatives in Cartesian chart germs -/

noncomputable section
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
local notation "Cov" => Tensor0SField (I := I₄) (M := Cart) ∞
local notation "e₄" => EuclideanSpace.basisFun (Fin 4) ℝ
variable {ι : Type*} {L : Filter ι} {p : ι → Cart} {x : Cart} {g : ι → Metric₄} {G : Metric₄}

theorem JetsConverge.connection (hg : JetsConverge L p x (fun i => euclideanGram (g i))
    (euclideanGram G)) (v w : Cart) :
    JetsConverge L p x (fun i => coordinateConnection (euclideanGram (g i)) v w)
      (coordinateConnection (euclideanGram G) v w) := by
  have hi := hg.postcomp ContinuousLinearMap.inverse
    ((euclideanGram_invertible G x).contDiffAt_map_inverse (n := ∞))
    (.of_forall fun i => (euclideanGram_invertible (g i) (p i)).contDiffAt_map_inverse)
  exact hi.clm_apply (hg.fderiv.clm (koszulPair v w))

private theorem covUpdate_sum {d : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin d => Cart) ℝ)
    (v : Fin d → Cart) (j : Fin d) (w : Cart) :
    T (Function.update v j w) =
      ∑ a : Fin 4, ⟪e₄ a, w⟫_ℝ * T (Function.update v j (e₄ a)) := by
  let Q := T.toMultilinearMap.toLinearMap v j
  change Q w = ∑ a : Fin 4, ⟪e₄ a, w⟫_ℝ * Q (e₄ a)
  calc Q w = Q (∑ a, ⟪e₄ a, w⟫_ℝ • e₄ a) := congrArg Q ((e₄).sum_repr' w).symm
       _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- In Cartesian coordinates a covariant step differentiates the component and subtracts
one connection term for each existing slot. -/
theorem modelCovComponent_succ {r : ℕ} (g : Metric₄) (A : Cov r) (k : ℕ)
    (w : Cart) (v : Fin (r + k) → Cart) (x : Cart) :
    modelCovComponent g A (k + 1) (Fin.cons w v) x =
      fderiv ℝ (modelCovComponent g A k v) x w -
        ∑ j, ∑ a : Fin 4, ⟪e₄ a,coordinateConnection (euclideanGram g) w (v j) x⟫_ℝ *
          modelCovComponent g A k (Function.update v j (e₄ a)) x := by
  rw [fderiv_modelCovComponent]
  have he (j : Fin (r + k)) := covUpdate_sum (iterCov g r A k x) v j
    (coordinateConnection (euclideanGram g) w (v j) x)
  have hh (j : Fin (r + k)) :
      modelCovComponent g A k (Function.update v j (coordinateConnection (euclideanGram g)
        w (v j) x)) x =
        ∑ a : Fin 4, ⟪e₄ a,coordinateConnection (euclideanGram g) w (v j) x⟫_ℝ *
          modelCovComponent g A k (Function.update v j (e₄ a)) x := he j
  simp_rw [hh]
  abel

/-- Convergence of all metric and tensor jets gives convergence of the
coordinate functions of every covariant derivative, including their
ordinary spatial derivatives of every order. -/
theorem modelCovComponent_jetsConverge {r : ℕ} {A : ι → Cov r} {U : Cov r}
    (hg : JetsConverge L p x (fun i => euclideanGram (g i)) (euclideanGram G))
    (hA : ∀ v : Fin r → Cart, JetsConverge L p x (fun i z => A i z v) (fun z => U z v))
    (k : ℕ) (v : Fin (r + k) → Cart) :
    JetsConverge L p x (fun i => modelCovComponent (g i) (A i) k v)
      (modelCovComponent G U k v) := by
  induction k with
  | zero => exact hA v
  | succ k ih =>
    let w := v 0
    let vs : Fin (r + k) → Cart := Fin.tail v
    have hv : Fin.cons w vs = v := Fin.cons_self_tail _
    have conn (j : Fin (r + k)) (a : Fin 4) :=
      (hg.connection w (vs j)).clm (innerSL ℝ (e₄ a))
    have hh := (ih vs).fderiv.clm (ContinuousLinearMap.apply ℝ ℝ w)
    have ht := JetsConverge.sum Finset.univ (fun j _ =>
      JetsConverge.sum Finset.univ (fun a _ => (conn j a).smul (ih (Function.update vs j (e₄ a)))))
    rw [← hv]
    apply (hh.sub ht).congr
    · exact .of_forall fun i => .of_forall fun y =>
        (modelCovComponent_succ (g i) (A i) k w vs y).symm
    · exact .of_forall fun y => (modelCovComponent_succ G U k w vs y).symm

end BryantLaw
