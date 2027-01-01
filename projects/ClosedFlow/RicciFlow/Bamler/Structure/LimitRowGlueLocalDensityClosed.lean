/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowLimitDensity
import RicciFlow.Bamler.Structure.LimitRowWindowStageDensity

/-! # Density convergence of the local maps of an atlas member, closed

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a), density line), proof l.6018–6186.

* `limitRowGlueLocalDensity_of_initial`: `LimitRowGlueLocalDensityStatement E` from
  `limitRowGlueLocalDensity_of_children`, with the limit child `limitRowWindowLimitDensity` and
  the stage child `limitRowWindowStageDensity_of_initial`, over the initial-time child
  `LimitRowWindowStageDensityInitialStatement E`.
* `limitRowGlueLocalDensity`: `LimitRowGlueLocalDensityStatement E` outright. The statement
  carries `shiftStart < a` for every slab of the tail, so no chart time of a window reaches a
  slab start and the stage densities are `limitRowWindowStageDensity_of_lt`; the assembly is the
  one of `limitRowGlueLocalDensity_of_children` (`LimitRowGlueLocalDensityProof.lean`), whose
  frozen stage child quantifies over all `a` and so also covers the slab start.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`LimitRowGlueLocalDensityStatement E` over the initial-time stage child**, from
`limitRowGlueLocalDensity_of_children`. -/
theorem limitRowGlueLocalDensity_of_initial
    (h0 : LimitRowWindowStageDensityInitialStatement.{u} E) :
    LimitRowGlueLocalDensityStatement.{u} E :=
  limitRowGlueLocalDensity_of_children (limitRowWindowStageDensity_of_initial h0)
    (limitRowWindowLimitDensity E)

variable (E) in
/-- **`LimitRowGlueLocalDensityStatement E`.** The assembly of
`limitRowGlueLocalDensity_of_children`, with the stage densities past the slab starts
(`limitRowWindowStageDensity_of_lt`) and the limit densities (`limitRowWindowLimitDensity`). -/
theorem limitRowGlueLocalDensity : LimitRowGlueLocalDensityStatement.{u} E := by
  classical
  intro _ Y Z hlim φ R C hZ a M hlt hS τ hτ K c c' hc'
  have hR : R.times = Iic 0 := hZ.2.1
  -- the densities of the reindexed window family
  let v : ∀ o : Option ℕ, (limitRowWindow Z φ R M a (o.map τ)).flow.SpaceTime → ℝ :=
    fun o => Option.rec (motive := fun o : Option ℕ =>
        (limitRowWindow Z φ R M a (o.map τ)).flow.SpaceTime → ℝ)
      (fun x => limitRowStarDensity R hR (R.flow.restrictSpaceTimeEquiv inter_subset_right x).val)
      (fun k x => (Z (φ (τ k + M))).K (Z (φ (τ k + M))).p (Z (φ (τ k + M))).T x.point.val
        ((Z (φ (τ k + M))).T + (x.time : ℝ))) o
  have hv : ∀ o, ∀ t₀ ∈ interior K.lim.times,
      IsChartDensityBefore (limitRowWindow Z φ R M a (o.map τ)).flow t₀
        ((limitRowWindow Z φ R M a (o.map τ)).conjugate.restrict
          (limitRowWindow Z φ R M a (o.map τ)).flow inter_subset_left) (v o) := by
    rintro (_ | k) t₀ -
    · exact limitRowWindowLimitDensity E Y Z φ R hR M a t₀
    · exact limitRowWindowStageDensity_of_lt Z φ R M a hlt (τ k) t₀
  have hconv := ConvergenceChart.density_tendsto_before (hS.comp_strictMono hτ) K v hv
  have hWo : IsOpen (lrglChartDom K) := isOpen_lrglDom hR K.lim.isOpen_range_toSpaceTime
  apply MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact
    (isOpen_lrstChartRegion₀ c c' hWo)
  rintro ⟨σ₀, z₀⟩ ⟨hσint, hz₀, hx⟩
  obtain ⟨hdim, χ, U, O, hUo, hy₀U, hOo, hσO, hOc, hOK, hOw, hχd, hχ, -⟩ :=
    lrgl_static_transition hlim hZ K c hσint hx
  obtain ⟨Φ, hy₀Φ, hχΦ⟩ := hχd ⟨c'.symm z₀, hy₀U⟩
  -- the chart `(σ, p) ↦ (σ, L (c' (Φ⁻¹ p)))` of `ℝ × K.lim.Carrier`
  let L : EuclideanSpace ℝ (Fin c.dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin K.lim.dim) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)
  let e2 : OpenPartialHomeomorph K.lim.Carrier (EuclideanSpace ℝ (Fin K.lim.dim)) :=
    (Φ.toOpenPartialHomeomorph.symm.trans c').trans L.toHomeomorph.toOpenPartialHomeomorph
  let ch : OpenPartialHomeomorph (ℝ × K.lim.Carrier) (ℝ × EuclideanSpace ℝ (Fin K.lim.dim)) :=
    (OpenPartialHomeomorph.refl ℝ).prod e2
  have he2t : ∀ w ∈ e2.target, L.symm w ∈ c'.target ∧ c'.symm (L.symm w) ∈ Φ.source :=
    fun w hw => hw.2
  have he2s : ∀ w, e2.symm w = Φ (c'.symm (L.symm w)) := fun w => rfl
  have he2m : ∀ w ∈ e2.target, ContMDiffAt (𝓡 K.lim.dim) (𝓡 K.lim.dim) ∞ e2.symm w := by
    intro w hw
    obtain ⟨h1, h2⟩ := he2t w hw
    have hΦm : ContMDiffAt (𝓡 c.dim) (𝓡 K.lim.dim) ∞ Φ (c'.symm (L.symm w)) :=
      Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds h2)
    have hsym : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm (L.symm w) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') h1
    have hL : ContMDiffAt (𝓡 K.lim.dim) (𝓡 c.dim) ∞ L.symm w :=
      L.symm.contDiff.contMDiff.contMDiffAt
    have h := hΦm.comp w (hsym.comp w hL)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' => he2s w')
  have hch : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin K.lim.dim)) (𝓘(ℝ, ℝ).prod (𝓡 K.lim.dim))
      ∞ ch.symm ch.target := by
    intro q hq
    have hfst : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin K.lim.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin K.lim.dim) => q.1) q :=
      contDiff_fst.contMDiff.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin K.lim.dim)) (𝓡 K.lim.dim) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin K.lim.dim) => e2.symm q.2) q :=
      (he2m q.2 hq.2).comp q contDiff_snd.contMDiff.contMDiffAt
    exact (hfst.prodMk hsnd).contMDiffWithinAt
  have hconvch := hconv.2 ch hch
  -- the linear isometry `(σ, z) ↦ (σ, L z)`
  let Λ : (ℝ × EuclideanSpace ℝ (Fin c.dim)) ≃ₗᵢ[ℝ] (ℝ × EuclideanSpace ℝ (Fin K.lim.dim)) :=
    { toLinearEquiv := (LinearEquiv.refl ℝ ℝ).prodCongr L.toLinearEquiv
      norm_map' := fun q => by
        change max ‖q.1‖ ‖L q.2‖ = max ‖q.1‖ ‖q.2‖
        rw [L.norm_map] }
  have hconvΛ := mapCInf_comp_linearIsometryEquiv Λ hconvch
  have hsymΛ : ∀ q : ℝ × EuclideanSpace ℝ (Fin c.dim),
      ch.symm (Λ q) = (q.1, Φ (c'.symm q.2)) := by
    intro q
    change (q.1, Φ (c'.symm (L.symm (L q.2)))) = _
    rw [L.symm_apply_apply]
  -- the neighbourhood `W` of `(σ₀, z₀)`
  set W : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) :=
    O ×ˢ (c'.target ∩ c'.symm ⁻¹' (Φ.source ∩ U)) with hWdef
  have hWo' : IsOpen W := hOo.prod
    (c'.continuousOn_symm.isOpen_inter_preimage c'.open_target (Φ.open_source.inter hUo))
  have hq₀W : ((σ₀, z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ W :=
    ⟨hσO, hz₀, hy₀Φ, hy₀U⟩
  have hOint : O ⊆ interior K.lim.times := interior_maximal hOK hOo
  have hWsub : W ⊆ Λ ⁻¹' (ch.target ∩ ch.symm ⁻¹' {z | z.1 ∈ interior K.lim.times}) := by
    rintro ⟨σ, z⟩ ⟨hσ, hz, hyΦ, -⟩
    refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩
    · change L.symm (L z) ∈ c'.target ∧ c'.symm (L.symm (L z)) ∈ Φ.source
      rw [L.symm_apply_apply]
      exact ⟨hz, hyΦ⟩
    · change (ch.symm (Λ (σ, z))).1 ∈ interior K.lim.times
      rw [hsymΛ]
      exact hOint hσ
  refine ⟨W, fun k q => pullFun (K.chart k) (K.toCarrier k) (v (some k)) (ch.symm (Λ q)),
    hWo', hq₀W, ?_, ?_⟩
  · -- the convergence on `W`, with the limit read of the statement
    refine MapCInfConvergenceOnCompacts.congr (fun Kc hKc hKW => hconvΛ Kc hKc
      (hKW.trans hWsub)) hWo' (fun _ _ _ => rfl) ?_
    rintro ⟨σ, z⟩ ⟨hσ, hz, hyΦ, hyU⟩
    have h1 : σ ∈ c.times := hOc hσ
    have h2 : σ ∈ K.lim.times := hOK hσ
    change lrstChartFun c (limitRowStarDensity R hZ.2.1) σ (c'.symm z) =
      pullFun K.lim id (v none) (ch.symm (Λ (σ, z)))
    rw [hsymΛ]
    simp only [lrstChartFun, SmoothConvergence.pullFun, dite_eq_left h1, dite_eq_left h2, id]
    rw [← hχΦ hyΦ]
    exact congrArg (limitRowStarDensity R hZ.2.1) (hχ _ hyU σ hσ h1 h2).symm
  · -- the row reads, past the embedding threshold
    intro Kc _ hKc
    filter_upwards [K.eventually_embedding] with k hk
    rintro ⟨σ, z⟩ hq
    obtain ⟨hσ, hz, hyΦ, hyU⟩ := (hKc hq).2
    have h1 : σ ∈ c.times := hOc hσ
    have h2 : σ ∈ K.lim.times := hOK hσ
    have h3 : σ ∈ (K.chart k).times := hk.1 h2
    change (if h : σ ∈ c.times then
        (Z (φ (τ k + M))).K (Z (φ (τ k + M))).p (Z (φ (τ k + M))).T
          (lrstSliceRead (lrglMap K k) c c' σ h z) ((Z (φ (τ k + M))).T + σ) else 0) =
      pullFun (K.chart k) (K.toCarrier k) (v (some k)) (ch.symm (Λ (σ, z)))
    rw [hsymΛ]
    simp only [SmoothConvergence.pullFun, lrstSliceRead, dite_eq_left h1, dite_eq_left h3]
    rw [← hχΦ hyΦ]
    have hsw : ((c.toSpaceTime (c'.symm z, ⟨σ, h1⟩)).time : ℝ) ∈ Ioo a 0 := hOw hσ
    have hw : K.lim.toSpaceTime (χ (c'.symm z), ⟨σ, h2⟩) =
        limitRowWindowPoint Z φ R M a (c.toSpaceTime (c'.symm z, ⟨σ, h1⟩)).time.2 hsw
          (c.toSpaceTime (c'.symm z, ⟨σ, h1⟩)).point :=
      limitRowWindowPoint_eq_of_restrict hsw _ (hχ _ hyU σ hσ h1 h2)
    have hxd : c.toSpaceTime (c'.symm z, ⟨σ, h1⟩) ∈ lrglChartDom K := ⟨hsw, _, hw⟩
    rw [lrglMap_eq K k hxd (χ (c'.symm z), ⟨σ, h2⟩) hw h3]
    rfl

end RicciFlow.Bamler.Structure
