/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.WeightedIntegrability
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.LawIntegrability

/-! # Law's decay barrier on the orbifold and its smooth end

On a compact potential band, a maximum lifts to a maximum at the center of
a uniformizer, including at a singular point. When the exterior representative
is specified, one can instead test the differential inequality on that same
smooth representative. The compact-band and shell integrals are taken on the
whole orbifold in both cases.
-/

noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X} {g : RiemannianMetric A}
  {f : SmoothFunction A}

/-- Exterior exponential comparison by the drift equation at lifted chart centers. -/
theorem SolitonEquations.le_exp_neg_of_subharmonic_lifts (hs : SolitonEquations g f)
    (hproper : IsProperMap (f : X → ℝ)) (u : X → ℝ)
    (U : ∀ y, C^∞⟮model, (A.chart y).Domain; ℝ⟯)
    (hU : ∀ y z, U y z = u ((A.chart y).project z)) (S : ℝ)
    (hsub : ∀ y, S < f y → 0 ≤ weightedLaplacian (g.lift y) (-(f.lift y))
      (U y) (A.chart y).origin) (hlim : Tendsto u (comap (f : X → ℝ) atTop) (𝓝 0)) :
    ∃ C > 0, ∀ y, S ≤ f y → u y ≤ C * Real.exp (-f y) := by
  have hu := A.continuous_of_charts u fun y => (U y).contMDiff.continuous.congr (hU y)
  apply exists_exp_neg_bound f.continuous hu S (hs.compact_sublevels hproper) hlim
  intro C hC y hy hm
  apply (hs y).not_isLocalMax_sub_exp_neg (U y) hC _ (hsub y hy)
  let G (z : X) := u z - C * Real.exp (-f z)
  have hv : ∀ᶠ z in 𝓝 y, G z ≤ G y := hm
  have hloc := ((A.chart y).eventually_project_iff (A.chart y).origin
    (fun z => G z ≤ G y)).mp (by simpa only [A.center] using hv)
  filter_upwards [hloc] with z hz
  simpa only [hU, SmoothFunction.lift_apply, A.center, G] using hz

variable [SecondCountableTopology X] [T2Space X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [T2Space X] [SecondCountableTopology X] [T3Space N] [SigmaCompactSpace N] in
/-- A limit along the smooth normal end also holds on the orbifold potential tail. -/
theorem SmoothExterior.tendsto_of_normal_chart {Y : Type*} {l : Filter Y}
    (E : SmoothExterior g f N) (C : NormalEndChart E.metric E.potential) {u : X → Y}
    (hu : Tendsto (fun x => u (E.project (C.chart x)))
      (comap (norm : V → ℝ) atTop) l) : Tendsto u (comap (f : X → ℝ) atTop) l := by
  intro S hS
  have he := C.tendsto_of_chart (u := fun y => u (E.project y)) hu hS
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp he)
  apply eventually_comap.mpr
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop E.threshold] with t hr ht p hp
  have hx : p ∈ E.project.target := by
    rw [E.target_eq]
    exact ht.trans_eq hp.symm
  simpa only [E.project.right_inv hx] using
    hR t hr (E.project.symm p) ((E.potential_symm hx).trans hp)

/-- Law's weighted estimate for a global orbifold tensor whose smooth end
representative is stable and rapidly decreasing on the cylindrical end. -/
theorem SmoothExterior.integrable_stable_tensor_of_rapid_decay (E : SmoothExterior g f N)
    (hs : SolitonEquations g f) (hproper : IsProperMap (f : X → ℝ))
    (C : NormalEndChart E.metric E.potential) (hcurv : C.ScaledCurvatureEstimates)
    (H : TensorField A) (U : E.TensorRepresentative H)
    (hh : SteadyStabilityEquation E.metric (-E.potential) U.field)
    {D : ℕ} {V₀ : ℝ} (hV₀ : 0 ≤ V₀) (hvol : ∀ᶠ n : ℕ in atTop,
      (riemannianVolumeMeasure model N E.metric).real {y | E.potential y ≤ n + 1} ≤
        V₀ * (n + 1 : ℝ) ^ D)
    (hrapid : ∀ k : ℕ, Tendsto (fun x => ‖x‖ ^ k * normSq0S E.metric (C.chart x) 2
      (U.field (C.chart x))) (comap (norm : V → ℝ) atTop) (𝓝 0)) :
    Integrable (fun x => Real.exp (f x) * H.normSq g x) g.volume := by
  obtain ⟨V₁, hV₁, hvol'⟩ := E.global_sublevel_volume hs hproper hV₀ hvol
  obtain ⟨K, S, hR⟩ := hcurv.potential_curvature_bound
  obtain ⟨m, hm⟩ := exists_nat_gt (1024 * K)
  let n := max D m
  have hN : 1024 * K + 1 ≤ (n : ℝ) + 2 := by
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast le_max_right D m
    linarith
  let T := max E.threshold (max S (2 * ((n : ℝ) + 2) ^ 2))
  let u (x : X) := f x ^ (n + 2) * H.normSq g x
  let w := E.potential ^ (n + 2) * tensorSquare E.metric U.field
  have hw (y : N) : w y = u (E.project y) := by
    change E.potential y ^ (n + 2) * normSq0S E.metric y 2 (U.field y) = _
    simp only [u, E.potential_project, (U.trace_norm_project y).2]
  have hlim : Tendsto u (comap (f : X → ℝ) atTop) (𝓝 0) := by
    apply E.tendsto_of_normal_chart C
    apply (hrapid (n + 2)).congr'
    filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
    simp only [u, E.potential_project, C.potential_eq x ((C.source_iff x).mpr hx),
      (U.trace_norm_project (C.chart x)).2]
  have hb := exists_exp_neg_bound f.continuous
    ((f.continuous.pow (n + 2)).mul (H.normSq g).continuous)
    T (hs.compact_sublevels hproper) hlim
  obtain ⟨B, hB, hbound⟩ := hb (by
    intro B hB x hx hm
    have hxT : x ∈ E.project.target := E.target_eq ▸ (le_max_left ..).trans_lt hx
    let y := E.project.symm x
    have hy : E.project y = x := E.project.right_inv hxT
    have hr : T < E.potential y := (E.potential_symm hxT).symm ▸ hx
    have hsub := (E.soliton hs).weighted_tensorSquare_subharmonic hh n y
      (hR y ((le_max_left ..).trans ((le_max_right ..).trans hr.le))) hN
      ((le_max_right ..).trans ((le_max_right ..).trans hr.le))
    apply (E.soliton hs).not_isLocalMax_sub_exp_neg w hB y hsub
    have hg : IsLocalMax (fun z => u z - B * Real.exp (-f z)) (E.project y) := hy ▸ hm
    have hl := hg.comp_continuous (E.project.isOpenEmbedding E.full_source).continuous.continuousAt
    simpa only [Function.comp_def, ← hw, E.potential_project] using hl)
  let _ : IsLocallyFiniteMeasure g.volume := g.hasVolume_volume.locallyFinite
  have hpos x : 0 ≤ H.normSq g x := by
    rw [← A.center x, H.normSq_project]
    exact normSq0S_nonneg ..
  exact integrable_exp_mul_of_polynomial_exp_bound g.volume f.continuous (H.normSq g).continuous
    hs.potential_nonneg hpos (hs.compact_sublevels hproper)
    (Nat.add_le_add_right (le_max_left D m) 2) hV₁ hB.le hvol' hbound

end BryantOrbifold
