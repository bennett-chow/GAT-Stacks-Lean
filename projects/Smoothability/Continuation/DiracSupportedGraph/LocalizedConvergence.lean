import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.DenseEmbedding

/-! Generic adapters for actual localized reconstruction.
The real reverse estimate and localization map remain explicit obligations;
these lemmas do not manufacture either geometric producer. -/
noncomputable section
namespace Smoothability.DiracSupportedGraph
open Filter Set
open scoped Topology

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A reverse coordinate estimate proved on an actual dense smooth embedding
extends to the unchanged original completion. -/
theorem norm_localization_le_of_dense {S : Type*} (e : S → X) (he : DenseRange e)
    (P : X →L[𝕜] X) (Q : X →L[𝕜] Y) (C : ℝ)
    (hs : ∀ s, ‖P (e s)‖ ≤ C * ‖Q (e s)‖) (u : X) :
    ‖P u‖ ≤ C * ‖Q u‖ := by
  exact isClosed_property he
    (isClosed_le P.continuous.norm (continuous_const.mul Q.continuous.norm)) hs u

/-- A genuine smooth nested-cutoff identity extends to all original completed
sections. This avoids assuming the fixed-point property of the localized target. -/
theorem fixed_after_localization_of_dense {S : Type*} (e : S → X) (he : DenseRange e)
    (P T : X →L[𝕜] X) (hs : ∀ s, P (T (e s)) = T (e s)) (u : X) :
    P (T u) = T u := by
  exact isClosed_property he
    (isClosed_eq (P.continuous.comp T.continuous) T.continuous) hs u

/-- The actual coordinate map is faithful on elements fixed by the localization,
provided the reverse norm estimate has been proved. No global injectivity is asserted. -/
theorem eq_of_fixed_of_chart_eq (P : X →L[𝕜] X) (Q : X →L[𝕜] Y) (C : ℝ)
    (hb : ∀ z, ‖P z‖ ≤ C * ‖Q z‖)
    {u v : X} (hu : P u = u) (hv : P v = v) (hQ : Q u = Q v) : u = v := by
  have h := hb (u - v)
  simp only [map_sub, hu, hv, hQ, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- Actual chart convergence detects convergence to zero on the fixed local part. -/
theorem tendsto_zero_of_fixed_chart_tendsto_zero
    (P : X →L[𝕜] X) (Q : X →L[𝕜] Y) (C : ℝ)
    (hb : ∀ z, ‖P z‖ ≤ C * ‖Q z‖)
    {α : Type*} {l : Filter α} (u : α → X)
    (hu : ∀ᶠ n in l, P (u n) = u n)
    (hQ : Tendsto (fun n => Q (u n)) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hz := hQ.norm.const_mul C
  simp only [norm_zero, mul_zero] at hz
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (u n)) _ hz
  filter_upwards [hu] with n hn
  simpa only [hn] using hb (u n)

/-- Same original local part and actual coordinate limit imply the actual
completed L2 limit. The fixed-point hypotheses are essential. -/
theorem tendsto_of_fixed_chart_tendsto
    (P : X →L[𝕜] X) (Q : X →L[𝕜] Y) (C : ℝ)
    (hb : ∀ z, ‖P z‖ ≤ C * ‖Q z‖)
    {α : Type*} {l : Filter α} (u : α → X) (v : X)
    (hu : ∀ᶠ n in l, P (u n) = u n) (hv : P v = v)
    (hQ : Tendsto (fun n => Q (u n)) l (𝓝 (Q v))) :
    Tendsto u l (𝓝 v) := by
  have hz : Tendsto (fun n => u n - v) l (𝓝 0) := by
    apply tendsto_zero_of_fixed_chart_tendsto_zero P Q C hb (fun n => u n - v)
    · filter_upwards [hu] with n hn
      rw [map_sub, hn, hv]
    · simpa only [map_sub, sub_self] using hQ.sub_const (Q v)
  simpa only [sub_add_cancel, zero_add] using hz.add_const v

end Smoothability.DiracSupportedGraph
