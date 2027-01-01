import Continuation.DiracHeatH3.HeatRegularityLift

/-!
# Joint strong continuity and graph-controlled heat endpoints

Contraction and strong continuity give simultaneous variation of time and
input, including time zero. The original resolvent lift transports this to
a geometric regularity space when the actual graph input converges there.
No eigenvalue count or heat-trace summability is needed.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace HilbertBasis

variable {ι 𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Strong heat continuity also allows the original Hilbert input to vary. -/
theorem tendsto_spectralHeat_apply {α : Type*} {l : Filter α}
    (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    {t : α → ℝ≥0} {t₀ : ℝ≥0} {u : α → H} {u₀ : H}
    (ht : Tendsto t l (𝓝 t₀)) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun a => b.spectralHeat rate hrate (t a) (u a)) l
      (𝓝 (b.spectralHeat rate hrate t₀ u₀)) := by
  have hn : Tendsto (fun a => ‖u a - u₀‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu.sub_const u₀).norm
  have hd : Tendsto (fun a =>
      b.spectralHeat rate hrate (t a) (u a) - b.spectralHeat rate hrate (t a) u₀)
      l (𝓝 0) := by
    apply squeeze_zero_norm (fun a => ?_) hn
    rw [← map_sub]
    simpa only [one_mul] using (b.spectralHeat rate hrate (t a)).le_of_opNorm_le
      (b.spectralHeat_norm_le rate hrate (t a)) (u a - u₀)
  have hc := ((b.spectralHeat_continuous rate hrate u₀).tendsto t₀).comp ht
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hd.add hc

/-- Joint strong continuity includes time zero; operator-norm continuity at
zero is neither required nor asserted. -/
theorem spectralHeat_continuous_uncurry (b : HilbertBasis ι 𝕜 H)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) :
    Continuous (fun z : ℝ≥0 × H => b.spectralHeat rate hrate z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact b.tendsto_spectralHeat_apply rate hrate continuous_fst.continuousAt
    continuous_snd.continuousAt

end HilbertBasis

namespace IndexTheory.SpinCIndex

variable {ι 𝕜 H G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Graph-controlled input convergence supplies the terminal zero-time limit
in the SAME geometric regularity space. The graph vector is linked to the
original input through the SAME resolvent power. -/
theorem resolventHeatLift_tendsto_zero_of_graph_input
    {α : Type*} {l : Filter α}
    (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[𝕜] H) (hR : ∀ j, R (b j) = (((rate j + 1 : ℝ) : 𝕜)⁻¹) • b j)
    (J : G →L[𝕜] H) (hJ : Function.Injective J) (Q : H →L[𝕜] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p)
    (t : α → ℝ) (ht : ∀ a, 0 < t a) (ht0 : Tendsto t l (𝓝 0))
    (u w : α → H) (w₀ : H) (hw : ∀ a, (R ^ p) (w a) = u a)
    (hw0 : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun a => resolventHeatLift b rate hrate Q p (t a) (ht a) (u a))
      l (𝓝 (Q w₀)) := by
  have ht' : Tendsto (fun a => (t a).toNNReal) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.toNNReal_zero] using
      (continuous_real_toNNReal.tendsto 0).comp ht0
  have hh := b.tendsto_spectralHeat_apply rate hrate ht' hw0
  rw [b.spectralHeat_zero] at hh
  have hq := Q.continuous.continuousAt.tendsto.comp hh
  apply hq.congr'
  exact Filter.Eventually.of_forall (fun a =>
    (resolventHeatLift_eq_of_graph_input b rate hrate R hR J hJ Q p hQ (t a) (ht a)
      (u a) (w a) (hw a)).symm)

end IndexTheory.SpinCIndex
