import IndexTheory.SpinCIndex.HeatDuhamelDerivative
import IndexTheory.SpinCIndex.DuhamelRemainder

/-!
# Uniqueness for the original spectral graph heat equation

The equation is an actual strong Hilbert derivative with an actual graph
vector, not an assumed equality to heat. Both one-sided endpoint limits are
retained, so an initial-value comparison cannot be omitted.
-/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any actual solution with the original graph derivative and stated endpoint
limits equals the constructed heat evolution of its original initial value. -/
theorem eq_spectralHeat_of_graph_heat_equation
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (u w : ℝ → H) (u₀ uT : H) {T : ℝ} (hT : 0 < T)
    (hu : ∀ s ∈ Ioo 0 T, HasDerivAt u (-w s) s)
    (hw : ∀ s ∈ Ioo 0 T, ∀ j, b.repr (w s) j = (rate j : ℂ) * b.repr (u s) j)
    (h0 : Tendsto u (𝓝[>] 0) (𝓝 u₀))
    (h1 : Tendsto u (𝓝[<] T) (𝓝 uT)) :
    uT = b.spectralHeat rate hrate T.toNNReal u₀ := by
  let Φ (s : ℝ) : H := b.spectralHeat rate hrate (T - s).toNNReal (u s)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt Φ 0 s := by
    simpa only [neg_add_cancel, map_zero, Φ] using
      b.hasDerivAt_spectralHeat_backward_apply rate hrate u (-w s) (w s)
        hs.2 (hu s hs) (hw s hs)
  have ht0 : Tendsto (fun s : ℝ => (T - s).toNNReal) (𝓝[>] 0) (𝓝 T.toNNReal) := by
    have hc : Continuous (fun s : ℝ => (T - s).toNNReal) := by fun_prop
    simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun s : ℝ => (T - s).toNNReal) (𝓝[<] T) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => (T - s).toNNReal) := by fun_prop
    simpa only [sub_self, Real.toNNReal_zero] using
      (hc.tendsto T).mono_left nhdsWithin_le_nhds
  have hΦ0 := b.tendsto_spectralHeat_apply rate hrate ht0 h0
  have hΦ1 := b.tendsto_spectralHeat_apply rate hrate ht1 h1
  rw [b.spectralHeat_zero] at hΦ1
  have hn := IndexTheory.SpinCIndex.norm_sub_le_of_deriv_bound_endpoints
    (Φ := Φ) (Φ' := fun _ => 0) (B := 0) hd (fun _ _ => by simp) hT hΦ0 hΦ1
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, ContinuousLinearMap.id_apply] using hn

end HilbertBasis
