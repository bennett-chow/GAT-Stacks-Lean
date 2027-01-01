/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.JetAlgebra
import DifferentialGeometry.Analysis.Calculus.Inverse.RingBounds

/-! # Finite jets of the inverse Cartesian metric

The order of the derivatives of the metric is kept fixed during inversion. Only an
order-zero estimate of the inverse is needed, even if the metric degenerates at infinity.
-/

noncomputable section
open Filter Set Topology
open scoped ContDiff
open DifferentialGeometry
namespace BryantBlueprint.JetBoundAlong

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : Cart → D} {n : ℕ}
local notation "L∞" => comap (norm : Cart → ℝ) atTop

theorem ringInverse {A : D → E →L[ℝ] E} (h : JetBoundAlong p n A)
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ A (p x) ∧ IsUnit (A (p x)))
    (hp : PolynomialSize (fun x => Ring.inverse (A (p x)))) :
    JetBoundAlong p n (fun y => Ring.inverse (A y)) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := (zero_iff (p := p) (u := fun y => Ring.inverse (A y))).mpr hp
  apply of_orders
  intro k hk
  refine ⟨(k.factorial : ℝ) ^ 2, by positivity, b * (k + 1) + a * k, ?_⟩
  filter_upwards [ha, hb, hs, tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x hax hbx hx hr
  have hri : ‖Ring.inverse (A (p x))‖ ≤ ‖x‖ ^ b := by simpa using hbx 0 le_rfl
  have hu := hx.1.continuousAt (Units.isOpen.mem_nhds hx.2)
  have hle := Analysis.norm_iteratedFDeriv_inverse_comp_le A (p x) k (‖x‖ ^ b) (‖x‖ ^ a)
    (hx.1.of_le (by simp)) hu hri (fun i hi hij =>
      (hax i (hij.trans hk)).trans (le_self_pow₀ (one_le_pow₀ hr) (by omega)))
  rw [max_eq_left (one_le_pow₀ hr)] at hle
  apply hle.trans_eq
  rw [pow_add ‖x‖, pow_mul ‖x‖ b, pow_mul ‖x‖ a]
  ring

theorem inverseGram {G : Cart → CartesianBilinear} (h : JetBoundAlong id n G)
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ G x ∧ (G x).IsInvertible)
    (hp : PolynomialSize (fun x => (G x).inverse)) :
    JetBoundAlong id n (fun x => (G x).inverse) := by
  let e : Cart ≃L[ℝ] CartesianCovector := (InnerProductSpace.toDual ℝ Cart).toContinuousLinearEquiv
  let d := e.symm.toContinuousLinearMap
  let L := (ContinuousLinearMap.compL ℝ Cart CartesianCovector Cart) d
  let K := (ContinuousLinearMap.compL ℝ CartesianCovector Cart Cart).flip d
  let A : Cart → Cart →L[ℝ] Cart := L ∘ G
  have hAs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ A x ∧ IsUnit (A x) := by
    filter_upwards [hs] with x hx
    refine ⟨L.contDiff.contDiffAt.comp _ hx.1, ?_⟩
    obtain ⟨q, hq⟩ := hx.2
    change IsUnit (d.comp (G x))
    rw [← hq]
    exact ((ContinuousLinearEquiv.unitsEquiv ℝ Cart).symm (q.trans e.symm)).isUnit
  have hA : JetBoundAlong id n A := h.clm _ (hs.mono fun _ hx => hx.1)
  have hI : PolynomialSize (fun x => Ring.inverse (A x)) := by
    apply hp.of_product (PolynomialSize.const e.toContinuousLinearMap)
    apply Eventually.of_forall
    intro x
    rw [ContinuousLinearMap.ringInverse_eq_inverse]
    change ‖(d.comp (G x)).inverse‖ ≤ _
    have hd : d.IsInvertible := ⟨e.symm, rfl⟩
    rw [hd.inverse_comp_of_left]
    simpa [d] using ((G x).inverse.opNorm_comp_le e.toContinuousLinearMap)
  have h := (hA.ringInverse hAs hI).clm K (hs.mono fun x hx => by
    have ht : (A x).IsInvertible := by
      obtain ⟨q, hq⟩ := hx.2
      exact ⟨q.trans e.symm, congrArg (fun B : CartesianBilinear => d.comp B) hq⟩
    change ContDiffAt ℝ ∞ (Ring.inverse ∘ A) x
    rw [ContinuousLinearMap.ringInverse_eq_inverse]
    exact ht.contDiffAt_map_inverse.comp x (L.contDiff.contDiffAt.comp _ hx.1))
  exact h.congr (.of_forall fun _ => .of_forall fun x => (ContinuousLinearMap.inverse_eq_ringInverse
    e (G x)).symm)

end BryantBlueprint.JetBoundAlong
