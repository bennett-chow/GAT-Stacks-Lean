/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConsistency
import RicciFlow.Bamler.Structure.LimitRowGlueChartGramSymmPos

/-! # Uniform slice balls and metric bounds in one chart

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps.

`lrgccSliceBounds_of_gramSymmPos` proves child 1 of `LimitRowGlueCenterConsistency.lean`,
`LrgccSliceBoundsStatement E`, from `LimitRowGlueChartGramSymmPosStatement` (child 2 of
`LimitRowGlueCenterConstruct.lean`); `lrgccSliceBounds` applies it to the proved
`limitRowGlueChartGramSymmPos`.

The proof is a generic compactness argument (`lrgccsb_bounds`): the chart region `Ω` is open,
so a closed `r`-thickening `K_r` of the compact `K` lies in `Ω`; the limit bilinear form is
continuous and positive definite on `Ω`, so on the compact `K_r × S¹` it is bounded below by
some `m₀ > 0`, and its norm is bounded by `C` on `K_r`; the `C⁰` part of the Gram convergence
`T.gram` makes the forms `m₀ / 2`-close in operator norm on `K_r` for large `k`, giving the
bounds `m₀ / 2` and `C + m₀ / 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The generic compactness argument -/

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Uniform balls and two-sided bounds.** For bilinear forms `B k → Binf` in `C⁰` on compacta
of an open `Ω ⊆ ℝ × V`, with `Binf` continuous and positive definite on `Ω`, a compact `K ⊆ Ω`
has a uniform radius `r` of slice balls in `Ω` and uniform bounds `m ‖v‖² ≤ B k v v ≤ L ‖v‖²`
on them for large `k`. -/
private theorem lrgccsb_bounds {Ω : Set (ℝ × V)} (hΩ : IsOpen Ω)
    {B : ℕ → ℝ × V → V →L[ℝ] V →L[ℝ] ℝ} {Binf : ℝ × V → V →L[ℝ] V →L[ℝ] ℝ}
    (hcont : ContinuousOn Binf Ω) (hpos : ∀ q ∈ Ω, ∀ v : V, v ≠ 0 → 0 < Binf q v v)
    (hconv : MapCInfConvergenceOnCompacts Ω B Binf) {K : Set (ℝ × V)} (hKΩ : K ⊆ Ω)
    (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∃ m : ℝ, 0 < m ∧ ∃ L : ℝ, ∀ᶠ k in atTop, ∀ q ∈ K,
      (∀ x ∈ Metric.ball q.2 r, ((q.1, x) : ℝ × V) ∈ Ω) ∧
      ∀ x ∈ Metric.ball q.2 r, ∀ v : V,
        m * ‖v‖ ^ 2 ≤ B k (q.1, x) v v ∧ B k (q.1, x) v v ≤ L * ‖v‖ ^ 2 := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hK' : IsCompact (Metric.cthickening r K) := hK.cthickening
  have hmem : ∀ q ∈ K, ∀ x ∈ Metric.ball q.2 r,
      ((q.1, x) : ℝ × V) ∈ Metric.cthickening r K := by
    intro q hq x hx
    refine Metric.mem_cthickening_of_dist_le _ q r K hq ?_
    rw [Prod.dist_eq, dist_self]
    exact max_le hr.le (Metric.mem_ball.mp hx).le
  have hS : IsCompact (Metric.cthickening r K ×ˢ Metric.sphere (0 : V) 1) :=
    hK'.prod (isCompact_sphere 0 1)
  have hc1 : ContinuousOn (fun p : (ℝ × V) × V => Binf p.1)
      (Metric.cthickening r K ×ˢ Metric.sphere (0 : V) 1) :=
    (hcont.mono hrΩ).comp continuous_fst.continuousOn fun p hp => hp.1
  have hfc : ContinuousOn (fun p : (ℝ × V) × V => Binf p.1 p.2 p.2)
      (Metric.cthickening r K ×ˢ Metric.sphere (0 : V) 1) :=
    (hc1.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  obtain ⟨m₀, hm₀, hm₀le⟩ := hS.exists_forall_le' hfc (a := 0) fun p hp => by
    refine hpos p.1 (hrΩ hp.1) p.2 fun h0 => ?_
    have h1 := mem_sphere_zero_iff_norm.mp hp.2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (hcont.mono hrΩ)
  obtain ⟨k0, hk0⟩ := hconv _ hK' hrΩ 0 (m₀ / 2) (half_pos hm₀)
  refine ⟨r, hr, m₀ / 2, half_pos hm₀, C + m₀ / 2, eventually_atTop.2 ⟨k0, fun k hk q hq =>
    ⟨fun x hx => hrΩ (hmem q hq x hx), fun x hx v => ?_⟩⟩⟩
  have hp := hmem q hq x hx
  have hd := hk0 k hk 0 le_rfl _ hp
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hd
  have hd' : ‖B k (q.1, x) - Binf (q.1, x)‖ ≤ m₀ / 2 := hd
  have hD : ‖(B k (q.1, x) - Binf (q.1, x)) v v‖ ≤ m₀ / 2 * ‖v‖ ^ 2 := by
    calc ‖(B k (q.1, x) - Binf (q.1, x)) v v‖
        ≤ ‖B k (q.1, x) - Binf (q.1, x)‖ * ‖v‖ * ‖v‖ :=
          (B k (q.1, x) - Binf (q.1, x)).le_opNorm₂ v v
      _ ≤ m₀ / 2 * ‖v‖ * ‖v‖ := by gcongr
      _ = m₀ / 2 * ‖v‖ ^ 2 := by ring
  have hU : ‖Binf (q.1, x) v v‖ ≤ C * ‖v‖ ^ 2 := by
    calc ‖Binf (q.1, x) v v‖ ≤ ‖Binf (q.1, x)‖ * ‖v‖ * ‖v‖ := (Binf (q.1, x)).le_opNorm₂ v v
      _ ≤ C * ‖v‖ * ‖v‖ := by gcongr; exact hC _ hp
      _ = C * ‖v‖ ^ 2 := by ring
  have hlow : m₀ * ‖v‖ ^ 2 ≤ Binf (q.1, x) v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsph : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h := hm₀le ((q.1, x), ‖v‖⁻¹ • v) ⟨hp, hsph⟩
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    calc m₀ * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * Binf (q.1, x) v v) * ‖v‖ ^ 2 := by gcongr
      _ = Binf (q.1, x) v v := by field_simp
  have hsub : (B k (q.1, x) - Binf (q.1, x)) v v = B k (q.1, x) v v - Binf (q.1, x) v v := by
    simp only [sub_apply]
  rw [hsub, Real.norm_eq_abs] at hD
  rw [Real.norm_eq_abs] at hU
  have h1 := abs_le.mp hD
  have h2 := abs_le.mp hU
  constructor <;> linarith

end Generic

/-- The chart region over an open set of space-time is open (a copy of the private
`lrgcc_isOpen_region` of `LimitRowGlueCenterConstruct.lean`). -/
private theorem lrgccsb_isOpen_region {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 1 of the chart consistency, over the chart Gram positivity.** Uniform slice balls
inside the chart region and uniform two-sided bounds for the slice metrics `(ψ^α_k)^* g_k`,
eventually on compacta of the chart region over `W_α`. -/
theorem lrgccSliceBounds_of_gramSymmPos (hgram : LimitRowGlueChartGramSymmPosStatement.{u}) :
    LrgccSliceBoundsStatement.{u} E := by
  intro _ Y Z φ R C M a hI hIn hcompat hR κ A T α c c' hc' K hKΩ hK
  have hΩ : IsOpen (lrstChartRegion₀ c c' (A.dom α)) :=
    lrgccsb_isOpen_region c c' (A.dom_open α)
  have hcont : ContinuousOn
      (fun q => gramToBilin (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)))
        (lrstChartGram c c' q)) (lrstChartRegion₀ c c' (A.dom α)) :=
    (contDiffOn_gramToBilin _ (T.gram_limit_smooth α c c' hc')).continuousOn
  have hpos : ∀ q ∈ lrstChartRegion₀ c c' (A.dom α), ∀ v : EuclideanSpace ℝ (Fin c.dim),
      v ≠ 0 → 0 < gramToBilin (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)))
        (lrstChartGram c c' q) v v := by
    intro q hq v hv
    rw [gramToBilin_apply]
    refine (hgram R.flow c c' hc' q hq.2.1).2
      (fun i => (chartModelBasis (EuclideanSpace ℝ (Fin c.dim))).repr v i) fun h0 => hv ?_
    have hr : (chartModelBasis (EuclideanSpace ℝ (Fin c.dim))).repr v = 0 := by
      ext i
      exact congrFun h0 i
    simpa using hr
  obtain ⟨r, hr, m, hm, L, hev⟩ := lrgccsb_bounds hΩ hcont hpos
    (mapCInfConvergenceOnCompacts_gramToBilin _ (T.gram α c c' hc')) hKΩ hK
  exact ⟨r, hr, m, hm, L, hev.mono fun k hk q hq => ⟨fun x hx => (hk q hq).1 x hx,
    fun x hx v => (hk q hq).2 x hx v⟩⟩

/-- **Child 1 of the chart consistency.** `lrgccSliceBounds_of_gramSymmPos` with the proved
chart Gram positivity `limitRowGlueChartGramSymmPos`. -/
theorem lrgccSliceBounds : LrgccSliceBoundsStatement.{u} E :=
  lrgccSliceBounds_of_gramSymmPos limitRowGlueChartGramSymmPos

end RicciFlow.Bamler.Structure
