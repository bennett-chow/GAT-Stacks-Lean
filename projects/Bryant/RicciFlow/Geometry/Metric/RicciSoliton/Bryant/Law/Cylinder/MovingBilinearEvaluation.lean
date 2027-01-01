/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingGramBounds

/-! # Varying test vectors in the derivative estimates for moving bilinear forms -/

noncomputable section
open Filter Set
open scoped Topology ContDiff InnerProductSpace
open DifferentialGeometry BryantBlueprint
namespace BryantLaw
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_of_finite_scalar_components {α : Type*} [Finite α]
    (A : α → E →L[ℝ] ℝ) (hA : ∀ v : E, (∀ a, A a v = 0) → v = 0)
    {u : D → E} {x : D} (h : ∀ a, ContDiffAt ℝ ∞ (A a ∘ u) x) : ContDiffAt ℝ ∞ u x := by
  classical
  let _ := Fintype.ofFinite α
  let B := ContinuousLinearMap.pi A
  have hi : B.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun v hv => hA v (fun a => congrFun hv a)
  let K := B.toLinearMap.leftInverse.toContinuousLinearMap
  have he : u = K ∘ (B ∘ u) := funext fun y =>
    (B.toLinearMap.leftInverse_apply_of_inj hi (u y)).symm
  have hs : ContDiffAt ℝ ∞ (B ∘ u) x := contDiffAt_pi.mpr h
  rw [he]
  exact K.contDiff.contDiffAt.comp x hs

theorem contDiffAt_bilinear_of_pairs {H : D → CartesianBilinear} {x : D}
    (h : ∀ v w : Cart, ContDiffAt ℝ ∞ (fun y => H y v w) x) : ContDiffAt ℝ ∞ H x := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let A (j : Fin 4 × Fin 4) : CartesianBilinear →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (e j.2)).comp
      (ContinuousLinearMap.apply ℝ CartesianCovector (e j.1))
  apply contDiffAt_of_finite_scalar_components A _ (fun j => h (e j.1) (e j.2))
  intro Q hzero
  have he (i j : Fin 4) : Q (e i) (e j) = 0 := hzero (i,j)
  ext v w
  change Q v w = 0
  conv_lhs => rw [← e.sum_repr' v, ← e.sum_repr' w]
  simp [map_sum, map_smul, he]

/-- Evaluate a bounded moving tensor family on a pair of bounded moving vector fields. -/
theorem MovingJetBound.apply_pair {ι : Type*} {L : Filter ι} {p : ι → D} {n : ℕ}
    {H : ι → D → CartesianBilinear} {a b : ι → D → Cart} (hH : MovingJetBound L p n H)
    (ha : MovingJetBound L p n a) (hb : MovingJetBound L p n b)
    (hsH : ∀ᶠ i in L, ContDiffAt ℝ ∞ (H i) (p i))
    (hsa : ∀ᶠ i in L, ContDiffAt ℝ ∞ (a i) (p i))
    (hsb : ∀ᶠ i in L, ContDiffAt ℝ ∞ (b i) (p i)) :
    MovingJetBound L p n (fun i x => H i x (a i x) (b i x)) := by
  have h := hH.bilinear ha
    (ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ CartesianCovector)) (hsH.and hsa)
  apply h.bilinear hb (ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ ℝ))
  exact ((hsH.and hsa).mono fun i hi => hi.1.clm_apply hi.2).and hsb

end BryantLaw
