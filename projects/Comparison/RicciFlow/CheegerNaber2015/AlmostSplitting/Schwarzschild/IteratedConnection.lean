/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.NativeConnection
import DifferentialGeometry.Geometry.Connection.Realization.ConcreteConnection

/-! # Second covariant derivatives in the native polar coordinate frame -/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Connection.Realization
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild.Polar

abbrev Sections (m : ℝ) :=
  Cₛ^∞⟮𝓘(ℝ,Coordinates); Coordinates, (TangentSpace 𝓘(ℝ,Coordinates) : regular m → Type _)⟯

def basisSection (m : ℝ) (i : Fin 5) : Sections m := ⟨field m i,contMDiff_field m i⟩

def gammaFn {m : ℝ} (hm : 0 < m) (k i j : Fin 5) : C^∞⟮𝓘(ℝ,Coordinates), regular m; ℝ⟯ :=
  ⟨fun w => liftField (gamma m k i j) w.val,
   (contDiffOn_lift_gamma hm k i j).contMDiffOn.comp_contMDiff
    (contMDiff_subtype_val (U := regular m)) (fun w => w.property)⟩

def nabla {m : ℝ} (hm : 0 < m) (i : Fin 5) : Sections m →+ Sections m :=
  AddMonoidHom.mk' (concreteConn 𝓘(ℝ,Coordinates) (regular m)
    (LeviCivita (polarMetric hm)) (basisSection m i)) (concreteConn_add_right _ _ _ _)

private theorem section_sum_coord {m : ℝ} {ι : Type*} (s : Finset ι) (F : ι → Sections m)
    (w : regular m) (k : Fin 5) :
    (show Coordinates from (∑ l ∈ s, F l) w) k = ∑ l ∈ s, (show Coordinates from F l w) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert l s hl ih =>
    rw [Finset.sum_insert hl,Finset.sum_insert hl,← ih]
    rfl

theorem nabla_basis_eq {m : ℝ} (hm : 0 < m) (i j : Fin 5) :
    nabla hm i (basisSection m j) = ∑ l, gammaFn hm l i j • basisSection m l := by
  apply ContMDiffSection.ext
  intro w
  change (show Coordinates from (nabla hm i (basisSection m j)) w) = _
  ext k
  rw [section_sum_coord]
  change (show Coordinates from (LeviCivita (polarMetric hm) (field m j) w) (field m i w)) k =
    ∑ l, liftField (gamma m l i j) w.val * (show Coordinates from field m l w) k
  rw [leviCivita_field_coord]
  simp [field_apply,axis_apply,liftField,mul_ite]

theorem iterated_nabla_coord {m : ℝ} (hm : 0 < m) (w : regular m) (d i j k : Fin 5) :
    (show Coordinates from nabla hm d (nabla hm i (basisSection m j)) w) k =
      coordDeriv d (gamma m k i j) (w.val 0) (w.val 2) +
        ∑ l, gamma m l i j (w.val 0) (w.val 2) * gamma m k d l (w.val 0) (w.val 2) := by
  rw [nabla_basis_eq,map_sum,section_sum_coord]
  have he (l : Fin 5) := concreteConn_leibniz 𝓘(ℝ,Coordinates) (regular m)
    (LeviCivita (polarMetric hm)) (basisSection m d) (gammaFn hm l i j) (basisSection m l)
  change (∑ l, (show Coordinates from
    (concreteConn 𝓘(ℝ,Coordinates) (regular m) (LeviCivita (polarMetric hm))
      (basisSection m d) (gammaFn hm l i j • basisSection m l)) w) k) = _
  simp_rw [he]
  change (∑ l, ((mvfderiv (I := 𝓘(ℝ,Coordinates)) (fun w : regular m =>
      liftField (gamma m l i j) w.val) w (field m d w)) * (show Coordinates from field m l w) k +
    liftField (gamma m l i j) w.val * (show Coordinates from
      (LeviCivita (polarMetric hm) (field m l) w) (field m d w)) k)) = _
  rw [show field m d w = axis d from field_apply m d w]
  have hD (l : Fin 5) := mvfderiv_liftField (gamma m l i j) w
    (((contDiffOn_lift_gamma hm l i j).contDiffAt
      ((regular m).isOpen.mem_nhds w.property)).differentiableAt (by simp)) d
  simp only [field_apply,hD,axis_apply,mul_ite,mul_zero,mul_one,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  simpa only [field_apply,liftField] using congrArg (fun b => gamma m l i j (w.val 0) (w.val 2) * b)
    (leviCivita_field_coord hm w d l k)

end DifferentialGeometry.Schwarzschild.Polar
