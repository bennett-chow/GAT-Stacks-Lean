/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocal
import RicciFlow.Bamler.Structure.LimitRowGlueLocalDensityProofStatic
import RicciFlow.Bamler.Structure.LimitRowGlueSliceMetric
import RicciFlow.Bamler.Structure.Thm1560RicciEnergyFloorsProof

/-! # Joint metric convergence of the local maps of an atlas member, over two chart children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a), metric line in space-time), proof l.6018–6186; Hamilton 1995, §4.

`limitRowGlueLocalJointMetric_of_children` proves `LimitRowGlueLocalJointMetricStatement E` from
two statements about one atlas member `K` of an arbitrary family (`ConvergenceChart`), read in
the chart of `K.lim.Carrier` at a point `p₀`, with `G_k(σ)` the pull-back of the stage metric
`(K.chart k).metric σ` by `toCarrier k` (`ccjmPull`):

* `ConvergenceChartJointFormStatement`: the coordinate forms `(σ, x) ↦ G_k(σ)(x)` converge to
  those of `K.lim.metric σ` in `C^∞` on compacta of `interior K.lim.times × chart target`,
  jointly in `(σ, x)`;
* `ConvergenceChartJointFormSmoothStatement`: these coordinate forms are jointly smooth there,
  for the limit and for all large `k`.

*Proof.* Near a point `(σ₀, z₀, v₀, w₀)` of the chart region of `W_K`, the chart `c` of `R` is
`(y, σ) ↦ K'(χ y, σ)` for one smooth local diffeomorphism `χ`, isometric at every nearby time
(`lrgl_static_transition`). With `θ = e ∘ χ ∘ c'⁻¹` for the chart `e` of `K.lim.Carrier` at
`p₀ = χ(c'⁻¹ z₀)`, both coordinate metrics are `(σ, z, v, w) ↦ h(σ, θ z)(Dθ v, Dθ w)`, for the
limit by the isometry of `χ` (`sliceMetricCoord_eq_lrsmForm`) and for large `k` through the stage
slices, isometric immersions into the row (`rowSliceMetricCoord_eq_lrsmForm`). The joint
convergence of these reads is that of the coordinate forms composed with the fixed smooth map
`(σ, z, v, w) ↦ (σ, θ z, Dθ v, Dθ w)` (`mapCInf_form_comp`); the finitely many early terms are
replaced by the limit to make every term smooth.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

/-! ## Composition of coordinate forms with a fixed static map -/

/-- **Coordinate forms read through a fixed static map.** If `H k → H∞` in `C^∞` on compacta of
an open `D ⊆ ℝ × F₂`, all smooth on `D`, and `θ` is smooth on an open `W₀` with
`(σ, θ z) ∈ D` for `σ ∈ O`, `z ∈ W₀`, then `(σ, z, v, w) ↦ H k (σ, θ z) (Dθ v) (Dθ w)` converges
in `C^∞` on compacta of `O × W₀ × F₁ × F₁`. -/
theorem mapCInf_form_comp {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {D : Set (ℝ × F₂)} (hD : IsOpen D) {H : ℕ → ℝ × F₂ → F₂ →L[ℝ] F₂ →L[ℝ] ℝ}
    {Hinf : ℝ × F₂ → F₂ →L[ℝ] F₂ →L[ℝ] ℝ} (hH : MapCInfConvergenceOnCompacts D H Hinf)
    (hHc : ∀ k, ContDiffOn ℝ ∞ (H k) D) (hHinf : ContDiffOn ℝ ∞ Hinf D)
    {O : Set ℝ} (hO : IsOpen O) {W0 : Set F₁} (hW0 : IsOpen W0) {θ : F₁ → F₂}
    (hθ : ContDiffOn ℝ ∞ θ W0) (hmap : ∀ σ ∈ O, ∀ z ∈ W0, (σ, θ z) ∈ D) :
    MapCInfConvergenceOnCompacts (O ×ˢ (W0 ×ˢ (univ ×ˢ univ)))
      (fun k (q : ℝ × F₁ × F₁ × F₁) => H k (q.1, θ q.2.1) (fderiv ℝ θ q.2.1 q.2.2.1)
        (fderiv ℝ θ q.2.1 q.2.2.2))
      (fun q => Hinf (q.1, θ q.2.1) (fderiv ℝ θ q.2.1 q.2.2.1) (fderiv ℝ θ q.2.1 q.2.2.2)) := by
  set V : Set (ℝ × F₁ × F₁ × F₁) := O ×ˢ (W0 ×ˢ (univ ×ˢ univ)) with hVdef
  have hV : IsOpen V := hO.prod (hW0.prod (isOpen_univ.prod isOpen_univ))
  set Θ : ℝ × F₁ × F₁ × F₁ → ℝ × F₂ := fun q => (q.1, θ q.2.1) with hΘdef
  have hπ : ContDiffOn ℝ ∞ (fun q : ℝ × F₁ × F₁ × F₁ => q.2.1) V :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hπmap : MapsTo (fun q : ℝ × F₁ × F₁ × F₁ => q.2.1) V W0 := fun q hq => hq.2.1
  have hΘ : ContDiffOn ℝ ∞ Θ V := contDiffOn_fst.prodMk (hθ.comp hπ hπmap)
  have hΘmap : MapsTo Θ V D := fun q hq => hmap q.1 hq.1 q.2.1 hq.2.1
  have : ProperSpace (ℝ × F₂) := FiniteDimensional.proper ℝ _
  have h1 : MapCInfConvergenceOnCompacts V (fun k q => H k (Θ q)) (fun q => Hinf (Θ q)) :=
    MapCInfConvergenceOnCompacts.precomp (A := H) (Ainf := Hinf) (f := Θ) hV hD hH hΘ hΘmap
      hHc hHinf
  set δ : ℝ × F₁ × F₁ × F₁ → (F₁ →L[ℝ] F₂) × F₁ × F₁ :=
    fun q => (fderiv ℝ θ q.2.1, q.2.2) with hδdef
  have hdθ : ContDiffOn ℝ ∞ (fderiv ℝ θ) W0 := hθ.fderiv_of_isOpen hW0 (by simp)
  have hδ : ContDiffOn ℝ ∞ δ V :=
    (hdθ.comp hπ hπmap).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn
  have hHΘ : ∀ k, ContDiffOn ℝ ∞ (fun q => H k (Θ q)) V := fun k => (hHc k).comp hΘ hΘmap
  have hHΘinf : ContDiffOn ℝ ∞ (fun q => Hinf (Θ q)) V := hHinf.comp hΘ hΘmap
  have h2 : MapCInfConvergenceOnCompacts V (fun k q => (H k (Θ q), δ q))
      (fun q => (Hinf (Θ q), δ q)) :=
    mapCInfConvergence_prodMk (u := fun k q => H k (Θ q)) (uinf := fun q => Hinf (Θ q))
      (v := fun _ => δ) (vinf := δ) hV h1 (mapCInfConvergence_const (U := V) δ) hHΘ hHΘinf
      (fun _ => hδ) hδ
  set ev : (F₂ →L[ℝ] F₂ →L[ℝ] ℝ) × (F₁ →L[ℝ] F₂) × F₁ × F₁ → ℝ :=
    fun r => r.1 (r.2.1 r.2.2.1) (r.2.1 r.2.2.2) with hevdef
  have hev : ContDiff ℝ ∞ ev := by
    have hD' : ContDiff ℝ ∞
        (fun r : (F₂ →L[ℝ] F₂ →L[ℝ] ℝ) × (F₁ →L[ℝ] F₂) × F₁ × F₁ => r.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hv1 : ContDiff ℝ ∞
        (fun r : (F₂ →L[ℝ] F₂ →L[ℝ] ℝ) × (F₁ →L[ℝ] F₂) × F₁ × F₁ => r.2.1 r.2.2.1) :=
      hD'.clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    have hv2 : ContDiff ℝ ∞
        (fun r : (F₂ →L[ℝ] F₂ →L[ℝ] ℝ) × (F₁ →L[ℝ] F₂) × F₁ × F₁ => r.2.1 r.2.2.2) :=
      hD'.clm_apply (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact (contDiff_fst.clm_apply hv1).clm_apply hv2
  have h3 : MapCInfConvergenceOnCompacts V (fun k q => ev (H k (Θ q), δ q))
      (fun q => ev (Hinf (Θ q), δ q)) :=
    MapCInfConvergenceOnCompacts.comp_of_finiteDimensional
      (B := fun k q => (H k (Θ q), δ q)) (Binf := fun q => (Hinf (Θ q), δ q))
      (A := fun _ => ev) (Ainf := ev) hV isOpen_univ h2 (mapCInfConvergence_const (U := univ) ev)
      (fun k => (hHΘ k).prodMk hδ) (hHΘinf.prodMk hδ) (fun _ => hev.contDiffOn) hev.contDiffOn
      (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  exact h3

/-! ## The two chart children -/

section Chart

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

open scoped Classical in
/-- **The pulled-back stage metrics of an atlas member**: `G_k(σ) = (toCarrier k)^* g^k_σ` where
`toCarrier k` is a local diffeomorphism, and the limit metric `K.lim.metric σ` otherwise. -/
def ccjmPull (K : ConvergenceChart P C J) (k : ℕ) (σ : ℝ) :
    SmoothRiemannianMetric (𝓡 K.lim.dim) K.lim.Carrier :=
  if h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) ∞ (K.toCarrier k) then
    localPullMetric ((K.chart k).metric σ) (K.toCarrier k) h
  else K.lim.metric σ

end Chart

/-- **Child (joint convergence of the coordinate forms).** For an atlas member `K` of any family
and `p₀ ∈ K.lim.Carrier`, the coordinate forms `(σ, x) ↦ G_k(σ)(x)` of the pulled-back stage
metrics in the chart at `p₀` converge to those of `K.lim.metric σ` in `C^∞` on compacta of
`interior K.lim.times × (extChartAt p₀).target`, jointly in `(σ, x)`.

*Why true.* `MetricTendsto` (`K.metric_tendsto`) gives, on compacta of the chart and compact time
windows of `K.lim.times`, `C^m` convergence of `G_k(σ)` to `K.lim.metric σ` uniformly in `σ`,
hence uniform convergence of all spatial derivatives of the Gram matrices. The stage charts and
the limit chart are smooth Ricci flows (`RegularChart.isRicciFlowOn`), and for large `k` the
pull-back by the local diffeomorphism `toCarrier k` is again a Ricci flow on `K.lim.times`
(naturality of `Ric`), so in the chart the Gram matrices solve `∂_σ G = -2 Ric(G)`. Spatial
convergence uniform in time of Ricci flows is joint `C^∞` convergence
(`JointConvergence.mapCInfConvergenceOnCompacts_of_ricciFlow_spatial`, after replacing the
finitely many early terms); the coordinate forms are linear in the Gram entries. -/
def ConvergenceChartJointFormStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ)
    (K : ConvergenceChart P C J) (p₀ : K.lim.Carrier),
    MapCInfConvergenceOnCompacts
      (interior K.lim.times ×ˢ (extChartAt (𝓡 K.lim.dim) p₀).target)
      (fun k q => lrsmForm (ccjmPull K k q.1) p₀ q.2)
      (fun q => lrsmForm (K.lim.metric q.1) p₀ q.2)

/-- **Child (joint smoothness of the coordinate forms).** For an atlas member `K` of any family
and `p₀ ∈ K.lim.Carrier`, the coordinate forms of `K.lim.metric σ` and, for all large `k`, of
the pulled-back stage metrics `G_k(σ)` in the chart at `p₀` are jointly smooth in `(σ, x)` on
`interior K.lim.times × (extChartAt p₀).target`.

*Why true.* Smooth Ricci flows are jointly smooth at interior times
(`IsRicciFlowOn.locallySmooth`), so the Gram entries of `K.lim.metric σ` in the chart at `p₀`
are smooth in `(σ, x)`. For large `k`, `K.lim.times ⊆ (K.chart k).times` and `toCarrier k` is a
smooth local diffeomorphism (`ConvergenceChart.eventually_embedding`), so the Gram entries of
`G_k(σ)` are those of the stage metric composed with the smooth map `toCarrier k` and its
differential, smooth at interior times of `K.lim.times`. -/
def ConvergenceChartJointFormSmoothStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ)
    (K : ConvergenceChart P C J) (p₀ : K.lim.Carrier),
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin K.lim.dim) =>
        lrsmForm (K.lim.metric q.1) p₀ q.2)
      (interior K.lim.times ×ˢ (extChartAt (𝓡 K.lim.dim) p₀).target) ∧
    ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin K.lim.dim) =>
        lrsmForm (ccjmPull K k q.1) p₀ q.2)
      (interior K.lim.times ×ˢ (extChartAt (𝓡 K.lim.dim) p₀).target)

/-! ## The transfer -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`LimitRowGlueLocalJointMetricStatement E` over the two chart children.** See the module
docstring. -/
theorem limitRowGlueLocalJointMetric_of_children
    (hJ1 : ConvergenceChartJointFormStatement.{u, u})
    (hJ2 : ConvergenceChartJointFormSmoothStatement.{u, u}) :
    LimitRowGlueLocalJointMetricStatement.{u} E := by
  classical
  intro _ Y Z hlim φ R C hZ a M hlt hS τ hτ K c c' hc'
  have hR : R.times = Iic 0 := hZ.2.1
  have hWo : IsOpen (lrglChartDom K) := isOpen_lrglDom hR K.lim.isOpen_range_toSpaceTime
  have hreg : IsOpen (lrstChartRegion c c' (lrglChartDom K) : Set (ℝ ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim))) :=
    (isOpen_lrstChartRegion₀ c c' hWo).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  apply MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact hreg
  rintro ⟨σ₀, z₀, v₀, w₀⟩ ⟨hσint, hz₀, hx⟩
  obtain ⟨-, χ, U, O, hUo, hy₀U, hOo, hσO, hOc, hOK, hOw, hχd, hχ, hiso⟩ :=
    lrgl_static_transition hlim hZ K c hσint hx
  have hχm : ∀ y ∈ U, ContMDiffAt (𝓡 c.dim) (𝓡 K.lim.dim) ∞ χ y := fun y hy =>
    (hχd ⟨y, hy⟩).contMDiffAt
  have hχcont : ContinuousOn χ U := fun y hy => (hχm y hy).continuousAt.continuousWithinAt
  have hsymm : ∀ z ∈ c'.target, ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm z := fun z hz =>
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
      (c'.open_target.mem_nhds hz)
  set p0 : K.lim.Carrier := χ (c'.symm z₀) with hp0
  -- the neighbourhood `W₀` and the coordinate transition `θ`
  set O1 : Set (EuclideanSpace ℝ (Fin c.dim)) := c'.target ∩ c'.symm ⁻¹' U with hO1def
  have hO1 : IsOpen O1 := c'.continuousOn_symm.isOpen_inter_preimage c'.open_target hUo
  have hχc : ContinuousOn (fun z => χ (c'.symm z)) O1 :=
    hχcont.comp (c'.continuousOn_symm.mono inter_subset_left) fun z hz => hz.2
  set W0 : Set (EuclideanSpace ℝ (Fin c.dim)) :=
    O1 ∩ (fun z => χ (c'.symm z)) ⁻¹' (extChartAt (𝓡 K.lim.dim) p0).source with hW0def
  have hW0 : IsOpen W0 := hχc.isOpen_inter_preimage hO1 (isOpen_extChartAt_source p0)
  have hz0W : z₀ ∈ W0 := ⟨⟨hz₀, hy₀U⟩, mem_extChartAt_source p0⟩
  set θ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin K.lim.dim) :=
    fun z => extChartAt (𝓡 K.lim.dim) p0 (χ (c'.symm z)) with hθdef
  have hθc : ContDiffOn ℝ ∞ θ W0 := by
    intro z hz
    have hsrc : χ (c'.symm z) ∈ (chartAt (EuclideanSpace ℝ (Fin K.lim.dim)) p0).source := by
      rw [← extChartAt_source (𝓡 K.lim.dim)]
      exact hz.2
    have hθm : ContMDiffAt (𝓡 c.dim) (𝓡 K.lim.dim) ∞ θ z :=
      (contMDiffAt_extChartAt' hsrc).comp z ((hχm _ hz.1.2).comp z (hsymm z hz.1.1))
    exact (contMDiffAt_iff_contDiffAt.1 hθm).contDiffWithinAt
  have hθmap : MapsTo θ W0 (extChartAt (𝓡 K.lim.dim) p0).target := fun z hz =>
    (extChartAt (𝓡 K.lim.dim) p0).map_source hz.2
  have hθinv : ∀ z ∈ W0, (extChartAt (𝓡 K.lim.dim) p0).symm (θ z) = χ (c'.symm z) :=
    fun z hz => (extChartAt (𝓡 K.lim.dim) p0).left_inv hz.2
  have hEv : ∀ z ∈ W0, (fun z' => χ (c'.symm z')) =ᶠ[𝓝 z]
      fun z' => (extChartAt (𝓡 K.lim.dim) p0).symm (θ z') := fun z hz =>
    Filter.eventually_of_mem (hW0.mem_nhds hz) fun z' hz' => (hθinv z' hz').symm
  have hθd : ∀ z ∈ W0, DifferentiableAt ℝ θ z := fun z hz =>
    (hθc.contDiffAt (hW0.mem_nhds hz)).differentiableAt (by simp)
  have hfm : ∀ z ∈ W0, MDifferentiableAt (𝓡 c.dim) (𝓡 K.lim.dim) (fun z' => χ (c'.symm z')) z :=
    fun z hz => ((hχm _ hz.1.2).comp z (hsymm z hz.1.1)).mdifferentiableAt (by simp)
  -- the coordinate forms, with the early terms replaced by the limit
  set D : Set (ℝ × EuclideanSpace ℝ (Fin K.lim.dim)) :=
    interior K.lim.times ×ˢ (extChartAt (𝓡 K.lim.dim) p0).target with hDdef
  have hD : IsOpen D := isOpen_interior.prod (isOpen_extChartAt_target p0)
  have hOint : O ⊆ interior K.lim.times := interior_maximal hOK hOo
  have hmapD : ∀ σ ∈ O, ∀ z ∈ W0, (σ, θ z) ∈ D := fun σ hσ z hz => ⟨hOint hσ, hθmap hz⟩
  obtain ⟨hJinf, hJev⟩ := hJ2 _ _ _ K p0
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hJev
  let Hk : ℕ → ℝ × EuclideanSpace ℝ (Fin K.lim.dim) →
      EuclideanSpace ℝ (Fin K.lim.dim) →L[ℝ] EuclideanSpace ℝ (Fin K.lim.dim) →L[ℝ] ℝ :=
    fun k q => lrsmForm (ccjmPull K k q.1) p0 q.2
  let Hinf : ℝ × EuclideanSpace ℝ (Fin K.lim.dim) →
      EuclideanSpace ℝ (Fin K.lim.dim) →L[ℝ] EuclideanSpace ℝ (Fin K.lim.dim) →L[ℝ] ℝ :=
    fun q => lrsmForm (K.lim.metric q.1) p0 q.2
  let H' : ℕ → ℝ × EuclideanSpace ℝ (Fin K.lim.dim) →
      EuclideanSpace ℝ (Fin K.lim.dim) →L[ℝ] EuclideanSpace ℝ (Fin K.lim.dim) →L[ℝ] ℝ :=
    fun k => if k₁ ≤ k then Hk k else Hinf
  have hH' : MapCInfConvergenceOnCompacts D H' Hinf :=
    (hJ1 _ _ _ K p0).congr_eventually hD
      (eventually_atTop.2 ⟨k₁, fun k hk q _ => by simp only [H', Hk, ite_eq_left hk]⟩)
      fun _ _ => rfl
  have hH'c : ∀ k, ContDiffOn ℝ ∞ (H' k) D := by
    intro k
    by_cases hk : k₁ ≤ k
    · simp only [H', ite_eq_left hk]
      exact hk₁ k hk
    · simp only [H', ite_eq_right hk]
      exact hJinf
  have hconv := mapCInf_form_comp hD hH' hH'c hJinf hOo hW0 hθc hmapD
  have hWo' : IsOpen (O ×ˢ (W0 ×ˢ (univ ×ˢ univ)) : Set (ℝ ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim))) :=
    hOo.prod (hW0.prod (isOpen_univ.prod isOpen_univ))
  refine ⟨O ×ˢ (W0 ×ˢ (univ ×ˢ univ)), fun k q => H' k (q.1, θ q.2.1)
      (fderiv ℝ θ q.2.1 q.2.2.1) (fderiv ℝ θ q.2.1 q.2.2.2), hWo',
    ⟨hσO, hz0W, trivial, trivial⟩, hconv.congr hWo' (fun _ _ _ => rfl) ?_, ?_⟩
  · -- the limit coordinate metric
    rintro ⟨σ, z, v, w⟩ ⟨hσ, hz, -, -⟩
    change sliceMetricCoord (c.metric σ) c' (z, v, w) =
      lrsmForm (K.lim.metric σ) p0 (θ z) (fderiv ℝ θ z v) (fderiv ℝ θ z w)
    exact sliceMetricCoord_eq_lrsmForm (c.metric σ) c' (K.lim.metric σ) χ
      (hiso _ hz.1.2 σ hσ) ((hχm _ hz.1.2).mdifferentiableAt (by simp))
      ((hsymm z hz.1.1).mdifferentiableAt (by simp)) p0 θ (hEv z hz) (hθd z hz) (hθmap hz) v w
  · -- the row coordinate metrics, for large `k`
    intro Kc _ hKc
    filter_upwards [K.eventually_embedding, eventually_ge_atTop k₁] with k hk hkk
    rintro ⟨σ, z, v, w⟩ hq
    obtain ⟨hσ, hz, -, -⟩ := (hKc hq).2
    have h1 : σ ∈ c.times := hOc hσ
    have h2 : σ ∈ K.lim.times := hOK hσ
    have h3 : σ ∈ (K.chart k).times := hk.1 h2
    let ι : (K.chart k).Carrier → (Z (φ (τ k + M))).M :=
      fun y => ((K.chart k).slice ⟨σ, h3⟩ y).val
    have hΨ : ∀ z' ∈ W0, lrglMap K k (c.toSpaceTime (c'.symm z', ⟨σ, h1⟩)) =
        ι (K.toCarrier k (χ (c'.symm z'))) := by
      intro z' hz'
      have hsw : ((c.toSpaceTime (c'.symm z', ⟨σ, h1⟩)).time : ℝ) ∈ Ioo a 0 := hOw hσ
      have hw : K.lim.toSpaceTime (χ (c'.symm z'), ⟨σ, h2⟩) =
          limitRowWindowPoint Z φ R M a (c.toSpaceTime (c'.symm z', ⟨σ, h1⟩)).time.2 hsw
            (c.toSpaceTime (c'.symm z', ⟨σ, h1⟩)).point :=
        limitRowWindowPoint_eq_of_restrict hsw _ (hχ _ hz'.1.2 σ hσ h1 h2)
      have hxd : c.toSpaceTime (c'.symm z', ⟨σ, h1⟩) ∈ lrglChartDom K := ⟨hsw, _, hw⟩
      exact lrglMap_eq K k hxd (χ (c'.symm z'), ⟨σ, h2⟩) hw h3
    have hrow : ∀ (y : (K.chart k).Carrier) (V W : TangentSpace (𝓡 (K.chart k).dim) y),
        ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + σ)).inner (ι y)
          (mfderiv (𝓡 (K.chart k).dim) 𝓘(ℝ, E) ι y V)
          (mfderiv (𝓡 (K.chart k).dim) 𝓘(ℝ, E) ι y W) = ((K.chart k).metric σ).inner y V W :=
      fun y V W => LimitRow.windowRegularChart_slice_inner (Z (φ (τ k + M))) a (hlt (τ k))
        (K.chart k) ⟨σ, h3⟩ y V W
    have hιm : ∀ y, MDifferentiableAt (𝓡 (K.chart k).dim) 𝓘(ℝ, E) ι y := fun y =>
      ((LimitRow.contMDiff_windowRegularChart_slice (Z (φ (τ k + M))) a (hlt (τ k))
        (K.chart k) ⟨σ, h3⟩).contMDiffAt).mdifferentiableAt (by simp)
    have hL : lrstRowMetricCoord (Z (φ (τ k + M))).S.base.metric (Z (φ (τ k + M))).T
        (lrglMap K k) c c' (σ, z, v, w) =
        rowSliceMetricCoord ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + σ))
          (fun y => lrglMap K k (c.toSpaceTime (y, ⟨σ, h1⟩))) c' (z, v, w) :=
      dite_eq_left h1
    have hHk : H' k = Hk k := ite_eq_left hkk
    have hpull : ccjmPull K k σ = localPullMetric ((K.chart k).metric σ) (K.toCarrier k) hk.2.2 :=
      dite_eq_left hk.2.2
    refine hL.trans ((rowSliceMetricCoord_eq_lrsmForm _ _ c' ι (K.toCarrier k) χ
      ((K.chart k).metric σ) hk.2.2 hrow hιm p0 θ
      (Filter.eventually_of_mem (hW0.mem_nhds hz) hΨ) (hfm z hz) (hEv z hz) (hθd z hz)
      (hθmap hz) v w).trans ?_)
    change _ = H' k (σ, θ z) (fderiv ℝ θ z v) (fderiv ℝ θ z w)
    rw [hHk]
    change _ = lrsmForm (ccjmPull K k σ) p0 (θ z) (fderiv ℝ θ z v) (fderiv ℝ θ z w)
    rw [hpull]

end RicciFlow.Bamler.Structure
