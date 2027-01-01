/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionRegularPiece
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Analysis.Manifold.ParamLocalInverse

/-! # Smoothness of the transitions of a local atlas (inverse function theorem)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a)), gluing of the chartwise maps.

`limitRowGlueTransitionSmooth_of_child` proves `LimitRowGlueTransitionSmoothStatement E` over
one child, `RegularChartMetricCoordContinuousStatement` (joint continuity in time and space of
the coordinate expression of the metrics of a regular chart; used only for the joint part),
proved as `regularChartMetricCoordContinuous` in `LimitRowGlueTransitionSmoothChart.lean`.

*Slice part* (`LimitRowGlueLocalAtlas.transitionSliceSmooth_of_c0`, no child). Fix a chart time
`s` and a compact `Q` of coordinates over `W_α ∩ W_β`; take compact `Q ⊆ int Q₁`,
`Q₁ ⊆ int Q₂` over `W_α ∩ W_β` and `W_α`, with images `K₁`, `K₂`. Locally uniformly
`τ_k → id`, so for large `k` `τ_k` maps `K₁` into the open set of chart points with coordinates
in `int Q₂`; there the read `F_k` of `τ_k` satisfies `f^α_k ∘ F_k = f^β_k` (`map_eq`) with
`f^γ_k = ψ^γ_k ∘ c(c'⁻¹ ·, s)`. For large `k`, `f^α_k` is smooth near `Q₂`, injective on `Q₂`
(`eventually_injOn`) and has injective derivative on `Q₂`: the pulled back metric
`(f^α_k)^* g_k` is uniformly close to the positive definite coordinate metric of `g^∞_s`
(`slice_metric`, `sliceMetricCoord_pos`). The dimension is `dim E` (`limitRowStarDim`). The
generic local inverse `contDiffAt_of_comp_eq` gives smoothness of `F_k`.

*Joint part* (`LimitRowGlueLocalAtlas.transitionJointSmooth_of_c0`). The same argument with
the parameter `σ` (`contDiffAt_of_param_comp_eq`) and `joint_metric` in place of
`slice_metric`; the uniform positivity of the limit on compacta uses the child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Manifold.ParamLocalInverse
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Child (joint continuity of the chart metric coefficients).** For a regular chart `c` of a
metric flow and a chart `c'` of its atlas, `((σ, z), v) ↦ g'_σ(dc'⁻¹ v, dc'⁻¹ v)(c'⁻¹ z)` is
continuous on `(int I' × c'.target) × ℝⁿ`.

*Why true.* The chart's metrics form a smooth Ricci flow on the chart times
(`isRicciFlowOn`), so on every closed subinterval `[a, b]` of the times they are a smooth
solution, whose chart Gram coefficients in the charts `chartAt x₀` are jointly continuous
(`RegularChart.continuousOn_lrstChartMetricCoord`). Near `z₀ ∈ c'.target` write
`c'⁻¹ = (chartAt x₀)⁻¹ ∘ θ` with the smooth transition `θ = chartAt x₀ ∘ c'⁻¹`
(`x₀ = c'⁻¹ z₀`); the chain rule gives `dc'⁻¹ v = d(chartAt x₀)⁻¹ (dθ v)`, so the quadratic form
is `Σᵢⱼ Gᵢⱼ(σ, θ z) (dθ_z v)ᵢ (dθ_z v)ⱼ`, a continuous function of `(σ, z, v)` near every point
with `σ` interior. -/
def RegularChartMetricCoordContinuousStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (c : F.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ (Fin c.dim)) × EuclideanSpace ℝ (Fin c.dim) =>
          lrstChartMetricCoord c c' (q.1.1, q.1.2, q.2, q.2))
        ((interior c.times ×ˢ c'.target) ×ˢ univ)

/-- A continuous linear map `D` with `0 < Q (D u)` on the unit sphere, for a function `Q` with
`Q 0 = 0`, is injective. -/
theorem injective_of_sphere_pos {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (D : V →L[ℝ] W) (Q : W → ℝ) (hQ : Q 0 = 0)
    (h : ∀ u ∈ Metric.sphere (0 : V) 1, 0 < Q (D u)) : Injective D := by
  refine (injective_iff_map_eq_zero D).mpr fun v hv => ?_
  by_contra hne
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h1 := h _ hu
  rw [map_smul, hv, smul_zero, hQ] at h1
  exact lt_irrefl _ h1

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Atlas

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **Smooth slice reads of a `C⁰` family of transitions.** See the module docstring. -/
theorem LimitRowGlueLocalAtlas.transitionSliceSmooth_of_c0
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) {α β : A.ι}
    {τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime} (hτ : LimitRowGlueTransitionC0 A α β τ)
    (hdim : ∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times),
      c.toSpaceTime p ∈ limitRowStar Z φ R C M a hI hIn hcompat → c.dim = Module.finrank ℝ E) :
    LimitRowGlueTransitionSliceSmooth A α β τ := by
  intro c s hs c' hc' Q hQc hQt hQ
  rcases Q.eq_empty_or_nonempty with hQe | ⟨z₀, hz₀⟩
  · exact Eventually.of_forall fun k z hz => absurd (hQe ▸ hz) (notMem_empty z)
  have hd : c.dim = Module.finrank ℝ E :=
    hdim c (c'.symm z₀, ⟨s, hs⟩) (A.dom_subset α (hQ z₀ hz₀).1)
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  set e : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun w => c.toSpaceTime (c'.symm w, ⟨s, hs⟩) with he
  have heC : ContinuousOn e c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  have hDo : ∀ W : Set R.flow.SpaceTime, IsOpen W → IsOpen (c'.target ∩ e ⁻¹' W) :=
    fun W hW => heC.isOpen_inter_preimage c'.open_target hW
  obtain ⟨Q₁, hQ₁c, hQQ₁, hQ₁D⟩ := exists_compact_between hQc
    (hDo _ ((A.dom_open α).inter (A.dom_open β))) (fun z hz => ⟨hQt hz, hQ z hz⟩)
  obtain ⟨Q₂, hQ₂c, hQ₁Q₂, hQ₂D⟩ := exists_compact_between hQ₁c (hDo _ (A.dom_open α))
    (fun z hz => ⟨(hQ₁D hz).1, (hQ₁D hz).2.1⟩)
  have hQ₁t : Q₁ ⊆ c'.target := fun z hz => (hQ₁D hz).1
  have hQ₂t : Q₂ ⊆ c'.target := fun z hz => (hQ₂D hz).1
  set K₁ := e '' Q₁ with hK₁
  set K₂ := e '' Q₂ with hK₂
  have hK₁c : IsCompact K₁ := hQ₁c.image_of_continuousOn (heC.mono hQ₁t)
  have hK₂c : IsCompact K₂ := hQ₂c.image_of_continuousOn (heC.mono hQ₂t)
  have hK₁s : K₁ ⊆ A.dom α ∩ A.dom β := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hQ₁D hz).2
  have hK₂s : K₂ ⊆ A.dom α := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hQ₂D hz).2
  -- the open set `N` of chart points with coordinates in `int Q₂`
  set O : Set (c.Carrier × c.times) :=
    (c'.source ×ˢ univ) ∩ (fun p => c' p.1) ⁻¹' interior Q₂ with hO
  have hOo : IsOpen O :=
    (c'.continuousOn.comp continuousOn_fst (fun p hp => hp.1)).isOpen_inter_preimage
      (c'.open_source.prod isOpen_univ) isOpen_interior
  set N := c.toSpaceTime '' O with hN
  have hNo : IsOpen N := c.isOpenEmbedding_toSpaceTime.isOpenMap O hOo
  have hK₁N : K₁ ⊆ N := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(c'.symm w, ⟨s, hs⟩), ⟨⟨c'.map_target (hQ₁t hw), mem_univ _⟩, ?_⟩, rfl⟩
    change c' (c'.symm w) ∈ interior Q₂
    rw [c'.right_inv (hQ₁t hw)]
    exact hQ₁Q₂ hw
  have hτN : ∀ᶠ k in atTop, ∀ y ∈ K₁, τ k y ∈ N :=
    eventually_forall_mem_of_forall_nhds hK₁c fun x hx =>
      hτ.2.2 x (hK₁s hx) N (hNo.mem_nhds (hK₁N hx))
  obtain ⟨K', -, -, hmap⟩ := hτ.2.1 K₁ hK₁c hK₁s
  have hinj := A.eventually_injOn α K₂ hK₂c hK₂s
  have hsα := A.eventually_slice_smooth α K₂ hK₂c hK₂s
  have hsβ := A.eventually_slice_smooth β K₁ hK₁c (fun x hx => (hK₁s hx).2)
  -- positivity of the pulled back metrics, hence injective slice derivatives
  have hpos : ∀ᶠ k in atTop, ∀ w ∈ Q₂,
      ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin c.dim)) 1,
      0 < rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
        (fun y => A.map α k (c.toSpaceTime (y, ⟨s, hs⟩))) c' (w, v, v) := by
    have hm := A.slice_metric α c s hs c' hc' Q₂ hQ₂t hQ₂c (fun z hz => (hQ₂D hz).2) 0
    refine eventually_pos_of_uniform_approx hQ₂c
      (Φ := fun w v => sliceMetricCoord (c.metric s) c' (w, v, v)) ?_ ?_ ?_
    · intro ε hε
      obtain ⟨k0, hk0⟩ := hm ε hε
      refine eventually_atTop.mpr ⟨k0, fun k hk w hw v hv => ?_⟩
      have hvB := Metric.sphere_subset_closedBall hv
      have h := hk0 k hk 0 le_rfl (w, v, v) ⟨hw, hvB, hvB⟩
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h
    · have h := (sliceMetricCoord_contDiffOn (c.metric s) hc').continuousOn
      exact h.comp (f := fun q : EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) =>
        (q.1, q.2, q.2)) (by fun_prop) (fun q hq => ⟨hQ₂t hq.1, mem_univ _⟩)
    · intro w hw v hv
      refine sliceMetricCoord_pos (c.metric s) hc' (hQ₂t hw) fun h0 => ?_
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv
      exact zero_ne_one hv
  have hder : ∀ᶠ k in atTop, ∀ w ∈ Q₂, Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
      ((fun y => A.map α k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm) w) := by
    filter_upwards [hpos] with k hk w hw
    exact injective_of_sphere_pos _
      (fun u => ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner
        (A.map α k (c.toSpaceTime (c'.symm w, ⟨s, hs⟩))) u u) (by simp)
      (fun u hu => hk w hw u hu)
  filter_upwards [hτN, hmap, hinj, hsα, hsβ, hder] with k hkN hkmap hkinj hkα hkβ hkder
  intro z hz
  -- the read of `τ_k` on `Q₁`
  have hread : ∀ w ∈ Q₁, lrgcRead (τ k) c c' (s, w) ∈ interior Q₂ ∧
      e (lrgcRead (τ k) c c' (s, w)) = τ k (e w) := by
    intro w hw
    obtain ⟨p, hpO, hp⟩ := hkN (e w) ⟨w, hw, rfl⟩
    have hpt : p.2 = ⟨s, hs⟩ := by
      apply Subtype.ext
      have h1 := hτ.1 k (e w)
      rw [← hp] at h1
      exact h1
    have hF : lrgcRead (τ k) c c' (s, w) = c' p.1 := by
      have h2 : lrgcRead (τ k) c c' (s, w) = c' (lrgcChartInv c (c'.symm w) (τ k (e w))) := by
        simp only [lrgcRead, hs, ↓reduceDIte, he]
      rw [h2, ← hp, lrgcChartInv_toSpaceTime]
    rw [hF]
    refine ⟨hpO.2, ?_⟩
    rw [← hp]
    change c.toSpaceTime (c'.symm (c' p.1), ⟨s, hs⟩) = c.toSpaceTime p
    rw [c'.left_inv hpO.1.1, ← hpt]
  -- smoothness of the slice maps in coordinates
  have hsm : ∀ (Qi : Set (EuclideanSpace ℝ (Fin c.dim))), Qi ⊆ c'.target →
      ∀ ψ : c.Carrier → (Z (φ (κ k))).M,
      ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ ψ {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ e '' Qi} →
      ∀ w₁ ∈ interior Qi, ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, E) ∞ (ψ ∘ c'.symm) w₁ := by
    intro Qi hQi ψ hψ w₁ hw₁
    have hw₁t := hQi (interior_subset hw₁)
    have hnhds : {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ e '' Qi} ∈ 𝓝 (c'.symm w₁) := by
      refine mem_of_superset ((c'.isOpen_inter_preimage (isOpen_interior (s := Qi))).mem_nhds
        ⟨c'.map_target hw₁t, ?_⟩) ?_
      · rw [mem_preimage, c'.right_inv hw₁t]
        exact hw₁
      · rintro y ⟨hys, hyQ⟩
        refine ⟨c' y, interior_subset hyQ, ?_⟩
        change c.toSpaceTime (c'.symm (c' y), ⟨s, hs⟩) = c.toSpaceTime (y, ⟨s, hs⟩)
        rw [c'.left_inv hys]
    exact (hψ.contMDiffAt hnhds).comp w₁
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') hw₁t)
  have hzF := (hread z (interior_subset (hQQ₁ hz))).1
  refine contDiffAt_of_comp_eq hfr (f := fun w => A.map α k (e w))
    (g := fun w => A.map β k (e w)) (T := interior Q₂) ?_ ?_ ?_
    (isOpen_interior.mem_nhds hzF) ?_ ?_
  · exact hsm Q₂ hQ₂t _ (hkα c s hs) _ hzF
  · exact hsm Q₁ hQ₁t _ (hkβ c s hs) _ (hQQ₁ hz)
  · exact hkder _ (interior_subset hzF)
  · intro w hw w' hw' hww
    have h1 := hkinj (e w) ⟨w, interior_subset hw, rfl⟩ (e w') ⟨w', interior_subset hw', rfl⟩
      rfl hww
    have h2 := congrArg Prod.fst (c.injective_toSpaceTime h1)
    exact c'.symm.injOn (hQ₂t (interior_subset hw)) (hQ₂t (interior_subset hw')) h2
  · filter_upwards [isOpen_interior.mem_nhds (hQQ₁ hz)] with w hw
    obtain ⟨h1, h2⟩ := hread w (interior_subset hw)
    refine ⟨h1, ?_⟩
    rw [h2]
    exact (hkmap (e w) ⟨w, interior_subset hw, rfl⟩).2

/-- **Smooth joint reads of a `C⁰` family of transitions**, over the continuity child
`RegularChartMetricCoordContinuousStatement`. See the module docstring. -/
theorem LimitRowGlueLocalAtlas.transitionJointSmooth_of_c0
    (hcont : RegularChartMetricCoordContinuousStatement.{u})
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) {α β : A.ι}
    {τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime} (hτ : LimitRowGlueTransitionC0 A α β τ)
    (hdim : ∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times),
      c.toSpaceTime p ∈ limitRowStar Z φ R C M a hI hIn hcompat → c.dim = Module.finrank ℝ E) :
    LimitRowGlueTransitionJointSmooth A α β τ := by
  classical
  intro c c' hc' Q hQc hQs
  rcases Q.eq_empty_or_nonempty with hQe | ⟨q₀, hq₀⟩
  · exact Eventually.of_forall fun k q hq => absurd (hQe ▸ hq) (notMem_empty q)
  have hq₀t : q₀.1 ∈ c.times := interior_subset (hQs hq₀).1
  have hd : c.dim = Module.finrank ℝ E :=
    hdim c (c'.symm q₀.2, ⟨q₀.1, hq₀t⟩) (A.dom_subset α ((hQs hq₀).2.2 hq₀t).1)
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  -- the chart map `e (σ, z) = c(c'⁻¹ z, σ)`, with a default time off the chart times
  set cT : ℝ → c.times := fun σ => if h : σ ∈ c.times then ⟨σ, h⟩ else ⟨q₀.1, hq₀t⟩ with hcTdef
  have hcTv : ∀ σ (h : σ ∈ c.times), cT σ = ⟨σ, h⟩ := fun σ h => by
    simp only [hcTdef, h, ↓reduceDIte]
  have hcT : ∀ σ ∈ interior c.times, ContinuousAt cT σ := by
    intro σ hσ
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine continuousAt_id.congr ?_
    filter_upwards [isOpen_interior.mem_nhds hσ] with σ' h'
    simp only [comp_apply, hcTv σ' (interior_subset h'), id]
  set e : ℝ × EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun q => c.toSpaceTime (c'.symm q.2, cT q.1) with he
  have heq : ∀ q : ℝ × EuclideanSpace ℝ (Fin c.dim), ∀ h : q.1 ∈ c.times,
      c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) = e q := fun q h => by
    simp only [he, hcTv q.1 h]
  have heC : ContinuousOn e (interior c.times ×ˢ c'.target) := by
    intro q hq
    exact (c.isOpenEmbedding_toSpaceTime.continuous.continuousAt.comp
      (((c'.continuousAt_symm hq.2).comp continuousAt_snd).prodMk
        ((hcT q.1 hq.1).comp continuousAt_fst))).continuousWithinAt
  have hreg : ∀ W : Set R.flow.SpaceTime,
      lrstChartRegion₀ c c' W = (interior c.times ×ˢ c'.target) ∩ e ⁻¹' W := by
    intro W
    ext q
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [mem_preimage, ← heq q (interior_subset h1)]
      exact h3 _
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun h => by rw [heq q h]; exact h3⟩
  have hmemR : ∀ {W : Set R.flow.SpaceTime} {q : ℝ × EuclideanSpace ℝ (Fin c.dim)},
      q ∈ lrstChartRegion₀ c c' W → q.1 ∈ interior c.times ∧ q.2 ∈ c'.target ∧ e q ∈ W := by
    intro W q hq
    rw [hreg] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2⟩
  have hDo : ∀ W : Set R.flow.SpaceTime, IsOpen W → IsOpen (lrstChartRegion₀ c c' W) := by
    intro W hW
    rw [hreg]
    exact heC.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hW
  obtain ⟨Q₁, hQ₁c, hQQ₁, hQ₁D⟩ := exists_compact_between hQc
    (hDo _ ((A.dom_open α).inter (A.dom_open β))) hQs
  have hQ₁α : Q₁ ⊆ lrstChartRegion₀ c c' (A.dom α) := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hQ₁D hq
    exact ⟨h1, h2, fun h => (h3 h).1⟩
  obtain ⟨Q₂, hQ₂c, hQ₁Q₂, hQ₂D⟩ := exists_compact_between hQ₁c (hDo _ (A.dom_open α)) hQ₁α
  have hQ₁b : Q₁ ⊆ interior c.times ×ˢ c'.target := fun q hq =>
    ⟨(hmemR (hQ₁D hq)).1, (hmemR (hQ₁D hq)).2.1⟩
  have hQ₂b : Q₂ ⊆ interior c.times ×ˢ c'.target := fun q hq =>
    ⟨(hmemR (hQ₂D hq)).1, (hmemR (hQ₂D hq)).2.1⟩
  set K₁ := e '' Q₁ with hK₁
  set K₂ := e '' Q₂ with hK₂
  have hK₁c : IsCompact K₁ := hQ₁c.image_of_continuousOn (heC.mono hQ₁b)
  have hK₂c : IsCompact K₂ := hQ₂c.image_of_continuousOn (heC.mono hQ₂b)
  have hK₁s : K₁ ⊆ A.dom α ∩ A.dom β := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hmemR (hQ₁D hq)).2.2
  have hK₂s : K₂ ⊆ A.dom α := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hmemR (hQ₂D hq)).2.2
  -- the open set `N` of chart points with coordinates in `int Q₂`
  set O : Set (c.Carrier × c.times) :=
    (c'.source ×ˢ univ) ∩ (fun p => ((p.2 : ℝ), c' p.1)) ⁻¹' interior Q₂ with hO
  have hOo : IsOpen O :=
    ((continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
      (c'.continuousOn.comp continuousOn_fst (fun p hp => hp.1))).isOpen_inter_preimage
      (c'.open_source.prod isOpen_univ) isOpen_interior
  set N := c.toSpaceTime '' O with hN
  have hNo : IsOpen N := c.isOpenEmbedding_toSpaceTime.isOpenMap O hOo
  have hK₁N : K₁ ⊆ N := by
    rintro _ ⟨q, hq, rfl⟩
    have hqt : q.1 ∈ c.times := interior_subset (hQ₁b hq).1
    refine ⟨(c'.symm q.2, ⟨q.1, hqt⟩),
      ⟨⟨c'.map_target (hQ₁b hq).2, mem_univ _⟩, ?_⟩, heq q hqt⟩
    change (q.1, c' (c'.symm q.2)) ∈ interior Q₂
    rw [c'.right_inv (hQ₁b hq).2]
    exact hQ₁Q₂ hq
  have hτN : ∀ᶠ k in atTop, ∀ y ∈ K₁, τ k y ∈ N :=
    eventually_forall_mem_of_forall_nhds hK₁c fun x hx =>
      hτ.2.2 x (hK₁s hx) N (hNo.mem_nhds (hK₁N hx))
  obtain ⟨K', -, -, hmap⟩ := hτ.2.1 K₁ hK₁c hK₁s
  have hinj := A.eventually_injOn α K₂ hK₂c hK₂s
  have hjα := A.eventually_joint_smooth α K₂ hK₂c hK₂s
  have hjβ := A.eventually_joint_smooth β K₁ hK₁c (fun x hx => (hK₁s hx).2)
  -- positivity of the pulled back metrics, hence injective slice derivatives
  have hpos : ∀ᶠ k in atTop, ∀ y ∈ Q₂,
      ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin c.dim)) 1,
      0 < lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c'
        (y.1, y.2, v, v) := by
    set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 with hB
    set S := (fun x : (ℝ × EuclideanSpace ℝ (Fin c.dim)) ×
        (EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) =>
        (x.1.1, x.1.2, x.2)) '' (Q₂ ×ˢ (B ×ˢ B)) with hS
    have hSc : IsCompact S :=
      (hQ₂c.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
        (by fun_prop)
    have hSs : S ⊆ lrstChartRegion c c' (A.dom α) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hQ₂D hx.1
      exact ⟨h1, h2, h3⟩
    have hm := A.joint_metric α c c' hc' S hSc hSs 0
    refine eventually_pos_of_uniform_approx hQ₂c
      (Φ := fun y v => lrstChartMetricCoord c c' (y.1, y.2, v, v)) ?_ ?_ ?_
    · intro ε hε
      obtain ⟨k0, hk0⟩ := hm ε hε
      refine eventually_atTop.mpr ⟨k0, fun k hk y hy v hv => ?_⟩
      have hvB := Metric.sphere_subset_closedBall hv
      have h := hk0 k hk 0 le_rfl (y.1, y.2, v, v) ⟨(y, (v, v)), ⟨hy, hvB, hvB⟩, rfl⟩
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h
    · exact (hcont R.flow c c' hc').mono fun q hq => ⟨hQ₂b hq.1, mem_univ _⟩
    · intro y hy v hv
      refine sliceMetricCoord_pos (c.metric y.1) hc' (hQ₂b hy).2 fun h0 => ?_
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv
      exact zero_ne_one hv
  have hder : ∀ᶠ k in atTop, ∀ y ∈ Q₂, ∀ hyt : y.1 ∈ c.times, Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E)
        (lrstSliceRead (A.map α k) c c' y.1 hyt) y.2) := by
    filter_upwards [hpos] with k hk y hy hyt
    refine injective_of_sphere_pos _
      (fun u => ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + y.1)).inner
        (lrstSliceRead (A.map α k) c c' y.1 hyt y.2) u u) (by simp) (fun u hu => ?_)
    have h := hk y hy u hu
    simp only [lrstRowMetricCoord, hyt, ↓reduceDIte] at h
    exact h
  filter_upwards [hτN, hmap, hinj, hjα, hjβ, hder] with k hkN hkmap hkinj hkα hkβ hkder
  intro q hq
  -- the read of `τ_k` on `Q₁`
  have hread : ∀ r ∈ Q₁, (r.1, lrgcRead (τ k) c c' r) ∈ interior Q₂ ∧
      e (r.1, lrgcRead (τ k) c c' r) = τ k (e r) := by
    intro r hr
    have hrt : r.1 ∈ c.times := interior_subset (hQ₁b hr).1
    obtain ⟨p, hpO, hp⟩ := hkN (e r) ⟨r, hr, rfl⟩
    have hpt : (p.2 : ℝ) = r.1 := by
      have h1 := hτ.1 k (e r)
      rw [← hp, ← heq r hrt] at h1
      exact h1
    have hF : lrgcRead (τ k) c c' r = c' p.1 := by
      have h2 : lrgcRead (τ k) c c' r = c' (lrgcChartInv c (c'.symm r.2) (τ k (e r))) := by
        simp only [lrgcRead, hrt, ↓reduceDIte, heq r hrt]
      rw [h2, ← hp, lrgcChartInv_toSpaceTime]
    rw [hF]
    have hcp : cT r.1 = p.2 := by
      rw [hcTv r.1 hrt]
      exact Subtype.ext hpt.symm
    refine ⟨?_, ?_⟩
    · have h3 : ((p.2 : ℝ), c' p.1) ∈ interior Q₂ := hpO.2
      rw [hpt] at h3
      exact h3
    · rw [← hp]
      change c.toSpaceTime (c'.symm (c' p.1), cT r.1) = c.toSpaceTime p
      rw [c'.left_inv hpO.1.1, hcp]
  -- the reads of the local maps
  have hrd : ∀ (ψ : R.flow.SpaceTime → (Z (φ (κ k))).M) (r : ℝ × EuclideanSpace ℝ (Fin c.dim)),
      r.1 ∈ c.times → lrstRead ψ (Z (φ (κ k))).p c c' r = ψ (e r) := by
    intro ψ r hr
    simp only [lrstRead, lrstSliceRead, hr, ↓reduceDIte, heq r hr]
  have hsm : ∀ (Qi : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))),
      Qi ⊆ interior c.times ×ˢ c'.target → ∀ ψ : R.flow.SpaceTime → (Z (φ (κ k))).M,
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead ψ (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' (e '' Qi)) →
      ∀ r ∈ interior Qi, ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead ψ (Z (φ (κ k))).p c c') r := by
    intro Qi hQi ψ hψ r hr
    refine hψ.contMDiffAt (mem_of_superset (isOpen_interior.mem_nhds hr) fun r' hr' => ?_)
    have hb := hQi (interior_subset hr')
    exact ⟨hb.1, hb.2, fun h => by rw [heq r' h]; exact ⟨r', interior_subset hr', rfl⟩⟩
  have hqF := (hread q (interior_subset (hQQ₁ hq))).1
  refine contDiffAt_of_param_comp_eq hfr (f := lrstRead (A.map α k) (Z (φ (κ k))).p c c')
    (g := lrstRead (A.map β k) (Z (φ (κ k))).p c c') (F := lrgcRead (τ k) c c') (q₀ := q)
    (T := interior Q₂) ?_ ?_ ?_ (isOpen_interior.mem_nhds hqF) ?_ ?_
  · exact hsm Q₂ hQ₂b _ (hkα c c' hc') _ hqF
  · exact hsm Q₁ hQ₁b _ (hkβ c c' hc') _ (hQQ₁ hq)
  · have hqt : q.1 ∈ c.times := interior_subset (hQ₂b (interior_subset hqF)).1
    have hfun : (fun x => lrstRead (A.map α k) (Z (φ (κ k))).p c c' (q.1, x)) =
        lrstSliceRead (A.map α k) c c' q.1 hqt := by
      funext x
      simp only [lrstRead, hqt, ↓reduceDIte]
    rw [hfun]
    exact hkder _ (interior_subset hqF) hqt
  · intro σ x y hx hy hxy
    have hσ : σ ∈ c.times := interior_subset (hQ₂b (interior_subset hx)).1
    rw [hrd (A.map α k) (σ, x) hσ, hrd (A.map α k) (σ, y) hσ] at hxy
    have h1 := hkinj (e (σ, x)) ⟨_, interior_subset hx, rfl⟩ (e (σ, y))
      ⟨_, interior_subset hy, rfl⟩ rfl hxy
    have h2 := congrArg Prod.fst (c.injective_toSpaceTime h1)
    exact c'.symm.injOn (hQ₂b (interior_subset hx)).2 (hQ₂b (interior_subset hy)).2 h2
  · filter_upwards [isOpen_interior.mem_nhds (hQQ₁ hq)] with r hr
    obtain ⟨h1, h2⟩ := hread r (interior_subset hr)
    have hrt : r.1 ∈ c.times := interior_subset (hQ₁b (interior_subset hr)).1
    refine ⟨h1, ?_⟩
    rw [hrd (A.map α k) (r.1, lrgcRead (τ k) c c' r) hrt, hrd (A.map β k) r hrt, h2]
    exact (hkmap (e r) ⟨r, interior_subset hr, rfl⟩).2

end Atlas

/-- **Smoothness of the transitions** (`LimitRowGlueTransitionSmoothStatement E`) over the
continuity child `RegularChartMetricCoordContinuousStatement`: the slice part needs no child,
the joint part uses it for the uniform positivity of the limit chart metrics. -/
theorem limitRowGlueTransitionSmooth_of_child
    (hcont : RegularChartMetricCoordContinuousStatement.{u}) :
    LimitRowGlueTransitionSmoothStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β τ hτ
  have hdim : ∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times),
      c.toSpaceTime p ∈ limitRowStar Z φ R C M a hI hIn hcompat →
        c.dim = Module.finrank ℝ E := fun c p hp =>
    limitRowStarDim (E := E) Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat c p hp
  exact ⟨A.transitionJointSmooth_of_c0 hcont hτ hdim, A.transitionSliceSmooth_of_c0 hτ hdim⟩

end RicciFlow.Bamler.Structure
