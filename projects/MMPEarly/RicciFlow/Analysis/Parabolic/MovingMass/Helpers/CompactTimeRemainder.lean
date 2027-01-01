/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! SOURCE proof candidates for the compact-parameter remainder needed by the actual
geometric coefficient. Joint continuity of its derivative must be established in native
charts; pointwise differentiability alone is deliberately not used as a substitute. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Pro.MovingMass
variable {X G : Type*} [TopologicalSpace X]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A jointly continuous derivative on a compact spatial parameter set yields the
uniform little-o remainder. This helper requires no metric on the base space X. -/
theorem compact_parameter_first_remainder
    (B dB : ℝ → X → G) {K : Set X} (hK : IsCompact K)
    {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (hd : ∀ r ∈ J, ∀ x ∈ K, HasDerivAt (fun q => B q x) (dB r x) r)
    (hc : ContinuousOn (Function.uncurry dB) (J ×ˢ K)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ q : ℝ, |q-t| < δ → ∀ x ∈ K,
        ‖B q x - B t x - (q-t) • dB t x‖ ≤ ε * |q-t| := by
  intro ε hε
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod hc ht
    (Metric.dist_mem_uniformity hε)
  have hvn : v ∈ 𝓝 t := by
    rwa [nhdsWithin_eq_nhds.mpr (hJ.mem_nhds ht)] at hv
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hvn (hJ.mem_nhds ht))
  refine ⟨δ,hδ,?_⟩
  intro q hq x hx
  have hrball : ∀ r ∈ uIcc t q, r ∈ Metric.ball t δ := by
    intro r hr
    have hh := Real.dist_left_le_of_mem_uIcc hr
    rw [dist_comm t r, Real.dist_eq, dist_comm t q, Real.dist_eq] at hh
    exact lt_of_le_of_lt hh hq
  have hder : ∀ r ∈ uIcc t q,
      HasDerivWithinAt (fun s => B s x - B t x - (s-t) • dB t x)
        (dB r x - dB t x) (uIcc t q) r := by
    intro r hr
    have hrJ := (hball (hrball r hr)).2
    have hs := (((hd r hrJ x hx).sub_const (B t x)).fun_sub
      (((hasDerivAt_id r).sub_const t).smul_const (dB t x)))
    simpa only [id_eq, one_smul] using hs.hasDerivWithinAt
  have hb : ∀ r ∈ uIcc t q, ‖dB r x - dB t x‖ ≤ ε := by
    intro r hr
    have he := hvu r (hball (hrball r hr)).1 x hx
    exact le_of_lt (by simpa only [Set.mem_ofPred_eq, dist_eq_norm] using he)
  have he := (convex_uIcc t q).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hb (left_mem_uIcc) (right_mem_uIcc)
  simpa only [sub_self, zero_smul, sub_zero, Real.norm_eq_abs] using he

omit [NormedSpace ℝ G] in
/-- A scalar upper bound for the derivative variation follows by the same compact
parameter argument; it is independent of a chosen potential or section. -/
theorem compact_parameter_uniform_derivative
    (dB : ℝ → X → G) {K : Set X} (hK : IsCompact K)
    {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (hc : ContinuousOn (Function.uncurry dB) (J ×ˢ K)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 t, ∀ x ∈ K, ‖dB q x - dB t x‖ < ε := by
  intro ε hε
  obtain ⟨v,hv,hbound⟩ := hK.mem_uniformity_of_prod hc ht
    (Metric.dist_mem_uniformity hε)
  have hvn : v ∈ 𝓝 t := by
    rwa [nhdsWithin_eq_nhds.mpr (hJ.mem_nhds ht)] at hv
  filter_upwards [hvn] with q hq
  intro x hx
  simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hbound q hq x hx
end Pro.MovingMass
