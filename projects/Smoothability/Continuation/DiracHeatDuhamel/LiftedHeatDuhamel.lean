import Continuation.DiracHeatDuhamel.HeatDuhamelDerivative
import Continuation.DiracHeatH3.HeatRegularityLift

/-!
# Duhamel differentiation in a genuine regularity space

A faithful inclusion and an actual bounded resolvent-power lift transport the
Hilbert derivative into G. This does not differentiate an unbounded point
evaluation on L². A fixed positive heat interval gives a bounded map into G
throughout a neighborhood of the differentiation point.
-/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace IndexTheory.SpinCIndex

variable {ι H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- If an actual G-valued curve has the original backwards-heat Hilbert image,
its derivative in G is the actual lifted heat of the original residual.
No differentiability of the inverse of the inclusion is presumed. -/
theorem hasDerivAt_liftedHeat_backward_apply
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = (((rate j + 1 : ℝ) : ℂ)⁻¹) • b j)
    (J : G →L[ℂ] H) (hJ : Function.Injective J) (Q : H →L[ℂ] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p)
    (u : ℝ → H) (u' w : H) (Φ : ℝ → G) {s T : ℝ} (hs : s ∈ Ioo 0 T)
    (hu : HasDerivAt u u' s)
    (hw : ∀ j, b.repr w j = (rate j : ℂ) * b.repr (u s) j)
    (hΦ : ∀ a ∈ Ioo 0 T, J (Φ a) = b.spectralHeat rate hrate (T - a).toNNReal (u a)) :
    HasDerivAt Φ
      (resolventHeatLift b rate hrate Q p (T - s) (sub_pos.mpr hs.2) (u' + w)) s := by
  let δ : ℝ := (T - s) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hs.2]
  have hsδ : s < T - δ := by dsimp [δ]; linarith [hs.2]
  let L : H →L[ℂ] G := resolventHeatLift b rate hrate Q p δ hδ
  have hL (v : H) : J (L v) = b.spectralHeat rate hrate δ.toNNReal v :=
    resolventHeatLift_inclusion b rate hrate R hR J Q p hQ δ hδ v
  have htime (a : ℝ) (ha : a < T - δ) :
      δ.toNNReal + (T - δ - a).toNNReal = (T - a).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal δ hδ.le,
      Real.coe_toNNReal (T - δ - a) (by linarith),
      Real.coe_toNNReal (T - a) (by linarith)]
    ring
  have hfactor (a : ℝ) (ha : a < T - δ) (v : H) :
      J (L (b.spectralHeat rate hrate (T - δ - a).toNNReal v)) =
        b.spectralHeat rate hrate (T - a).toNNReal v := by
    rw [hL, ← ContinuousLinearMap.comp_apply, ← b.spectralHeat_add, htime a ha]
  have hh := b.hasDerivAt_spectralHeat_backward_apply rate hrate u u' w hsδ hu hw
  have hh' := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hh
  have hderiv : L (b.spectralHeat rate hrate (T - δ - s).toNNReal (u' + w)) =
      resolventHeatLift b rate hrate Q p (T - s) (sub_pos.mpr hs.2) (u' + w) := by
    apply hJ
    rw [hfactor s hsδ, resolventHeatLift_inclusion b rate hrate R hR J Q p hQ]
  change HasDerivAt (fun a => L (b.spectralHeat rate hrate (T - δ - a).toNNReal (u a)))
    (L (b.spectralHeat rate hrate (T - δ - s).toNNReal (u' + w))) s at hh'
  rw [hderiv] at hh'
  apply hh'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hsδ] with a ha
  apply hJ
  rw [hΦ a ⟨ha.1, by linarith [ha.2]⟩, hfactor a ha.2]

end IndexTheory.SpinCIndex
