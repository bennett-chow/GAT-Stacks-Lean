/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConsistency
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional

/-! # One side of the chart change at a matched point

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps; Claim 9.12.1 (time independence of the slice
transitions).

Two ingredients of child 3 of `LimitRowGlueCenterConsistency.lean`
(`LrgccChartChangeStatement`), proved here:

* `lrgccChartTransition_exists`: for a flow with time-independent slice transitions and two
  regular charts `(c, c')`, `(c₂, c₂')` through a common space-time point at an interior time
  `σ₀`, a `C¹` map `θ` of chart coordinates near `z₀` with `c(c'⁻¹ z, s) = c₂(c₂'⁻¹ (θ z), s)`
  for all nearby times `s` (the slice transition, smooth by `exists_sliceTransition_isometry`
  and time independent by `TransitionsTimeIndependent`).
* `lrgccChartChange_oneSide`: over a local atlas with transition data, at a matched point over
  `W_α ∩ W_{α₂}`, the map `z ↦ θ (lrgcRead τ^{α₂α}_k (s, z))` is, for large `k` and all nearby
  times `s`, `C¹` near `z₀` and satisfies `ψ^α_k ∘ c ∘ c'⁻¹ = ψ^{α₂}_k ∘ c₂ ∘ c₂'⁻¹ ∘ χ`, the
  chart read of `τ^{α₂α}_k` is uniformly close to the identity, and the slice read of `ψ^α_k` is
  differentiable and injective near `z₀`.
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

/-! ## The chart transition -/

section Transition

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The chart transition near a common point.** If slice transitions are time independent and
two regular charts meet at `c(c'⁻¹ z₀, σ₀) = c₂(c₂'⁻¹ w₀, σ₀)` with `σ₀` interior to both chart
intervals, there is a `C¹` map `θ` near `z₀` with `θ z₀ = w₀`, values in `c₂'.target` and
`c(c'⁻¹ z, s) = c₂(c₂'⁻¹ (θ z), s)` for all chart times `s` near `σ₀`. -/
theorem lrgccChartTransition_exists (hTI : F.TransitionsTimeIndependent)
    (c c₂ : F.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim))}
    (hc₂' : c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier) {σ₀ : ℝ}
    (hσ₁ : σ₀ ∈ interior c.times) (hσ₂ : σ₀ ∈ interior c₂.times)
    {z₀ : EuclideanSpace ℝ (Fin c.dim)} {w₀ : EuclideanSpace ℝ (Fin c₂.dim)}
    (hz₀ : z₀ ∈ c'.target) (hw₀ : w₀ ∈ c₂'.target)
    (hm : c.toSpaceTime (c'.symm z₀, ⟨σ₀, interior_subset hσ₁⟩) =
      c₂.toSpaceTime (c₂'.symm w₀, ⟨σ₀, interior_subset hσ₂⟩)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₂.dim),
      θ z₀ = w₀ ∧ ContDiffOn ℝ 1 θ (Metric.ball z₀ ρ) ∧ Metric.ball z₀ ρ ⊆ c'.target ∧
      ∀ z ∈ Metric.ball z₀ ρ, θ z ∈ c₂'.target ∧ ∀ (s : ℝ) (hs₁ : s ∈ c.times)
        (hs₂ : s ∈ c₂.times), |s - σ₀| < ρ →
        c.toSpaceTime (c'.symm z, ⟨s, hs₁⟩) = c₂.toSpaceTime (c₂'.symm (θ z), ⟨s, hs₂⟩) := by
  have h₁ : σ₀ ∈ c.times := interior_subset hσ₁
  have h₂ : σ₀ ∈ c₂.times := interior_subset hσ₂
  obtain ⟨χ, U, hU, J, hJ, hχ⟩ := hTI c c₂ (c'.symm z₀) (c₂'.symm w₀) σ₀
    ⟨h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hσ₁)⟩
    ⟨h₂, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hσ₂)⟩ hm
  obtain ⟨-, χ', U', hU', hy₀U', hχ'y, hχ', hχ'd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c c₂ h₁ h₂ hm
  have hJ0 : {s : ℝ | s ∈ I → s ∈ J} ∈ 𝓝 σ₀ := by
    rw [mem_nhdsWithin_iff_eventually] at hJ
    exact hJ
  have hσJ : σ₀ ∈ J := mem_of_mem_nhds hJ0 (c.times_subset h₁)
  have hw₀s : c₂'.symm w₀ ∈ c₂'.source := c₂'.map_target hw₀
  have hχ'c : ∀ y ∈ U', ContMDiffAt (𝓡 c.dim) (𝓡 c₂.dim) ∞ χ' y := fun y hy =>
    (hχ'd ⟨y, hy⟩).contMDiffAt
  have hN : {z | z ∈ c'.target ∧ c'.symm z ∈ U ∩ U' ∧ χ' (c'.symm z) ∈ c₂'.source} ∈
      𝓝 z₀ := by
    have hcs : ContinuousAt c'.symm z₀ := c'.continuousAt_symm hz₀
    have e1 := c'.open_target.mem_nhds hz₀
    have e2 := hcs.preimage_mem_nhds (inter_mem hU (hU'.mem_nhds hy₀U'))
    have e3 := ContinuousAt.preimage_mem_nhds (ContinuousAt.comp (g := χ') (x := z₀)
      (hχ'c _ hy₀U').continuousAt hcs) (c₂'.open_source.mem_nhds (by
        rw [Function.comp_apply, hχ'y]
        exact hw₀s))
    filter_upwards [e1, e2, e3] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hJ0
  have hsub : ∀ z ∈ Metric.ball z₀ (min ρ₁ ρ₂),
      z ∈ c'.target ∧ c'.symm z ∈ U ∩ U' ∧ χ' (c'.symm z) ∈ c₂'.source := fun z hz =>
    hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun z => c₂' (χ' (c'.symm z)), ?_, ?_, ?_, ?_⟩
  · simp only [hχ'y, c₂'.right_inv hw₀]
  · intro z hz
    have hz' := hsub z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have hc₂ : ContMDiffAt (𝓡 c₂.dim) (𝓡 c₂.dim) ∞ c₂' (χ' (c'.symm z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₂') hz'.2.2
    have hsym : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') hz'.1
    have h := hc₂.comp z ((hχ'c _ hz'.2.1.2).comp z hsym)
    exact (contMDiffAt_iff_contDiffAt.1 h).of_le (by simp)
  · exact fun z hz => (hsub z hz).1
  · intro z hz
    have hz' := hsub z hz
    refine ⟨c₂'.map_source hz'.2.2, fun s hs₁ hs₂ hs => ?_⟩
    have hsb : s ∈ Metric.ball σ₀ ρ₂ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hs.trans_le (min_le_right _ _)
    have hsJ : s ∈ J := hball₂ hsb (c.times_subset hs₁)
    have e1 := hχ _ hz'.2.1.1 s hs₁ hs₂ hsJ
    have e0 := hχ _ hz'.2.1.1 σ₀ h₁ h₂ hσJ
    have hχχ : χ (c'.symm z) = χ' (c'.symm z) :=
      congrArg Prod.fst (c₂.injective_toSpaceTime (e0.symm.trans (hχ' _ hz'.2.1.2)))
    rw [e1, hχχ, c₂'.left_inv hz'.2.2]

end Transition

/-! ## One side of the chart change -/

section Reads

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The chart region over an open set is open (as `lrgcc_isOpen_region` in
`LimitRowGlueCenterConstruct`). -/
private theorem lrgccChg_isOpen_region (c : F.RegularChart)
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

end Reads

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Core

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- **The transition points on a compact set over `W_α ∩ W_β`** (the argument of `lrgccap_core`
in `LimitRowGlueCenterConsistencyActivePoints`). For large `k`, at every `q ∈ Q` the chart read
of `τ^{αβ}_k` is `ε`-close to `q.2`, and
`ψ^α_k (c(c'⁻¹ (lrgcRead τ^{αβ}_k q), σ)) = ψ^β_k (c(c'⁻¹ q.2, σ))`. -/
private theorem lrgccChg_core (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (T : LimitRowGlueTransition A) (α β : A.ι) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQsub : Q ⊆ lrstChartRegion₀ c c' (A.dom α ∩ A.dom β)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ q ∈ Q,
      lrgcRead ((T.trans α β).map k) c c' q ∈ Metric.ball q.2 ε ∧
      ∀ h : q.1 ∈ c.times,
        A.map α k (c.toSpaceTime (c'.symm (lrgcRead ((T.trans α β).map k) c c' q), ⟨q.1, h⟩)) =
          A.map β k (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact Eventually.of_forall fun _ q hq => by simp at hq
  have hq₀t : q₀.1 ∈ c.times := interior_subset (hQsub hq₀).1
  let d : R.flow.SpaceTime := c.toSpaceTime (c'.symm q₀.2, ⟨q₀.1, hq₀t⟩)
  let X : Set R.flow.SpaceTime := lrstRead (fun x : R.flow.SpaceTime => x) d c c' '' Q
  have hX : IsCompact X := hQ.image_of_continuousOn
    ((continuousOn_lrstRead_id c c' d).mono fun q hq =>
      ⟨interior_subset (hQsub hq).1, (hQsub hq).2.1⟩)
  have hxX : ∀ q ∈ Q, ∀ h : q.1 ∈ c.times, c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) ∈ X :=
    fun q hq h => ⟨q, hq, lrstRead_id_of_mem c c' d h⟩
  have hXsub : X ⊆ A.dom α ∩ A.dom β := by
    rintro _ ⟨q, hq, rfl⟩
    rw [lrstRead_id_of_mem c c' d (interior_subset (hQsub hq).1)]
    exact (hQsub hq).2.2 _
  let O : Set R.flow.SpaceTime := c.toSpaceTime '' (c'.source ×ˢ (univ : Set c.times))
  have hO : IsOpen O :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (c'.open_source.prod isOpen_univ)
  have hXO : X ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    rw [lrstRead_id_of_mem c c' d (interior_subset (hQsub hq).1)]
    exact ⟨_, ⟨c'.map_target (hQsub hq).2.1, mem_univ _⟩, rfl⟩
  have hτO : ∀ᶠ k in atTop, ∀ x ∈ X, (T.trans α β).map k x ∈ O := by
    refine hX.induction_on (p := fun S => ∀ᶠ k in atTop, ∀ x ∈ S, (T.trans α β).map k x ∈ O)
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun _ x hx => by simp at hx
    · intro s t hst ht
      exact ht.mono fun k hk x hx => hk x (hst hx)
    · intro s t hs ht
      filter_upwards [hs, ht] with k h1 h2 x hx
      exact hx.elim (h1 x) (h2 x)
    · intro x hx
      obtain ⟨N', hN', hev⟩ := (T.trans α β).tendsto x (hXsub hx) O (hO.mem_nhds (hXO hx))
      exact ⟨N', mem_nhdsWithin_of_mem_nhds hN', hev⟩
  obtain ⟨K', -, -, hK'ev⟩ := (T.trans α β).map_eq X hX hXsub
  obtain ⟨k0, hk0⟩ := (T.trans α β).joint c c' hc' Q hQ hQsub 0 (ε / 2) (half_pos hε)
  filter_upwards [hτO, hK'ev, eventually_ge_atTop k0] with k hkO hkeq hk q hq
  refine ⟨?_, fun h => ?_⟩
  · have hb := hk0 k hk 0 le_rfl q hq
    rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hb
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hb (half_lt_self hε)
  · obtain ⟨⟨y, s⟩, ⟨hy, -⟩, hys⟩ := hkO _ (hxX q hq h)
    have h1 : ((c.toSpaceTime (y, s)).time : ℝ) =
        ((c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)).time : ℝ) := by
      rw [hys, (T.trans α β).map_time]
    have hs : s = ⟨q.1, h⟩ := Subtype.ext h1
    subst hs
    have hread : lrgcRead ((T.trans α β).map k) c c' q = c' y := by
      unfold lrgcRead
      simp only [h, ↓reduceDIte]
      rw [← hys, lrgcChartInv_toSpaceTime]
    rw [hread, c'.left_inv hy, hys]
    exact (hkeq _ (hxX q hq h)).2

/-- **One side of the chart change at a matched point.** Over a local atlas with transition data,
at a point `(σ₀, z₀)` of the chart region over `W_{α₂} ∩ W_α` matched with `(σ₀, w₀)` in a second
chart, there are `ρ > 0` and the chart transition `θ` (`lrgccChartTransition_exists`) such that,
for every `η > 0`, for large `k`, at every chart time `s` with `|s - σ₀| < ρ` and every
`z ∈ B(z₀, ρ)`: the read of `τ^{α₂α}_k` is `η`-close to `z`, `χ = θ ∘ lrgcRead τ^{α₂α}_k (s, ·)`
is `C¹` at `z`, `ψ^α_k ∘ c ∘ c'⁻¹ = ψ^{α₂}_k ∘ c₂ ∘ c₂'⁻¹ ∘ χ` at `z`, and the slice read of
`ψ^α_k` is differentiable at `z` and injective on `B(z₀, ρ)`. -/
theorem lrgccChartChange_oneSide
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (T : LimitRowGlueTransition A) (hTI : R.flow.TransitionsTimeIndependent)
    (α : A.ι) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (α₂ : A.ι)
    (c₂ : R.flow.RegularChart)
    {c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim))}
    (hc₂' : c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier) {σ₀ : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin c.dim)} {w₀ : EuclideanSpace ℝ (Fin c₂.dim)}
    (hreg : (σ₀, z₀) ∈ lrstChartRegion₀ c c' (A.dom α₂ ∩ A.dom α))
    (hσ₂ : σ₀ ∈ interior c₂.times) (hw₀ : w₀ ∈ c₂'.target)
    (hm : c.toSpaceTime (c'.symm z₀, ⟨σ₀, interior_subset hreg.1⟩) =
      c₂.toSpaceTime (c₂'.symm w₀, ⟨σ₀, interior_subset hσ₂⟩)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₂.dim),
      θ z₀ = w₀ ∧ ContinuousOn θ (Metric.ball z₀ ρ) ∧
      (∀ z ∈ Metric.ball z₀ ρ, ∀ (s : ℝ) (hs₁ : s ∈ c.times) (hs₂ : s ∈ c₂.times),
        |s - σ₀| < ρ → z ∈ c'.target ∧ θ z ∈ c₂'.target ∧
          c.toSpaceTime (c'.symm z, ⟨s, hs₁⟩) = c₂.toSpaceTime (c₂'.symm (θ z), ⟨s, hs₂⟩)) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ (s : ℝ) (hs₁ : s ∈ c.times) (hs₂ : s ∈ c₂.times),
        |s - σ₀| < ρ → ∀ z ∈ Metric.ball z₀ ρ,
          dist (lrgcRead ((T.trans α₂ α).map k) c c' (s, z)) z < η ∧
          ContDiffAt ℝ 1 (fun y => θ (lrgcRead ((T.trans α₂ α).map k) c c' (s, y))) z ∧
          lrstSliceRead (A.map α k) c c' s hs₁ z =
            lrstSliceRead (A.map α₂ k) c₂ c₂' s hs₂
              (θ (lrgcRead ((T.trans α₂ α).map k) c c' (s, z))) ∧
          MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (A.map α k) c c' s hs₁) z ∧
          ∀ z' ∈ Metric.ball z₀ ρ, lrstSliceRead (A.map α k) c c' s hs₁ z =
            lrstSliceRead (A.map α k) c c' s hs₁ z' → z = z' := by
  have hσ₁ : σ₀ ∈ interior c.times := hreg.1
  have hz₀ : z₀ ∈ c'.target := hreg.2.1
  obtain ⟨ρ₀, hρ₀, θ, hθ0, hθd, -, hθ⟩ :=
    lrgccChartTransition_exists hTI c c₂ hc' hc₂' hσ₁ hσ₂ hz₀ hw₀ hm
  have hO : IsOpen (lrstChartRegion₀ c c' (A.dom α₂ ∩ A.dom α)) :=
    lrgccChg_isOpen_region c c' ((A.dom_open α₂).inter (A.dom_open α))
  obtain ⟨ρb, hρb, hballb⟩ := Metric.isOpen_iff.1 hO _ hreg
  set ρ := min ρ₀ ρb / 2 with hρdef
  have hρ : 0 < ρ := half_pos (lt_min hρ₀ hρb)
  have hρρ₀ : ρ + ρ ≤ ρ₀ := by
    have := min_le_left ρ₀ ρb
    rw [hρdef]
    linarith
  have hρρb : ρ < ρb := by
    have := min_le_right ρ₀ ρb
    rw [hρdef]
    linarith
  set B : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall (σ₀, z₀) ρ with hBdef
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBsub : B ⊆ lrstChartRegion₀ c c' (A.dom α₂ ∩ A.dom α) :=
    (Metric.closedBall_subset_ball hρρb).trans hballb
  have hmemB : ∀ s : ℝ, |s - σ₀| < ρ → ∀ z ∈ Metric.ball z₀ ρ, (s, z) ∈ B := by
    intro s hs z hz
    rw [hBdef, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq]
    exact max_le hs.le (Metric.mem_ball.1 hz).le
  have hballT : Metric.ball z₀ ρ ⊆ c'.target := fun z hz =>
    (hBsub (hmemB σ₀ (by simp [hρ]) z hz)).2.1
  let d : R.flow.SpaceTime := c.toSpaceTime (c'.symm z₀, ⟨σ₀, interior_subset hσ₁⟩)
  let K : Set R.flow.SpaceTime := lrstRead (fun x : R.flow.SpaceTime => x) d c c' '' B
  have hK : IsCompact K := hB.image_of_continuousOn
    ((continuousOn_lrstRead_id c c' d).mono fun q hq =>
      ⟨interior_subset (hBsub hq).1, (hBsub hq).2.1⟩)
  have hKsub : K ⊆ A.dom α := by
    rintro _ ⟨q, hq, rfl⟩
    rw [lrstRead_id_of_mem c c' d (interior_subset (hBsub hq).1)]
    exact ((hBsub hq).2.2 _).2
  have hxK : ∀ q ∈ B, ∀ h : q.1 ∈ c.times, c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) ∈ K :=
    fun q hq h => ⟨q, hq, lrstRead_id_of_mem c c' d h⟩
  refine ⟨ρ, hρ, θ, hθ0, hθd.continuousOn.mono (Metric.ball_subset_ball (by linarith)), ?_, ?_⟩
  · intro z hz s hs₁ hs₂ hs
    have hz' : z ∈ Metric.ball z₀ ρ₀ := Metric.ball_subset_ball (by linarith) hz
    exact ⟨hballT hz, (hθ z hz').1, (hθ z hz').2 s hs₁ hs₂ (by linarith)⟩
  intro η hη
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  filter_upwards [lrgccChg_core A T α₂ α c hc' hB hBsub (lt_min hη hρ),
    (T.trans α₂ α).joint_smooth c c' hc' B hB hBsub, A.eventually_injOn α K hK hKsub,
    A.eventually_slice_smooth α K hK hKsub] with k h1 h2 h3 h4
  intro s hs₁ hs₂ hs z hz
  have hq := hmemB s hs z hz
  obtain ⟨hread, hid⟩ := h1 (s, z) hq
  have hread' : dist (lrgcRead ((T.trans α₂ α).map k) c c' (s, z)) z < min η ρ := hread
  have hT : lrgcRead ((T.trans α₂ α).map k) c c' (s, z) ∈ Metric.ball z₀ ρ₀ := by
    rw [Metric.mem_ball]
    have := dist_triangle (lrgcRead ((T.trans α₂ α).map k) c c' (s, z)) z z₀
    have := Metric.mem_ball.1 hz
    have := min_le_right η ρ
    linarith
  refine ⟨hread'.trans_le (min_le_left _ _), ?_, ?_, ?_, ?_⟩
  · have hθa : ContDiffAt ℝ 1 θ (lrgcRead ((T.trans α₂ α).map k) c c' (s, z)) :=
      hθd.contDiffAt (Metric.isOpen_ball.mem_nhds hT)
    have hTa : ContDiffAt ℝ 1
        (fun y => lrgcRead ((T.trans α₂ α).map k) c c' (s, y)) z :=
      ((h2 (s, z) hq).of_le (by simp)).comp z (contDiffAt_const.prodMk contDiffAt_id)
    exact hθa.comp z hTa
  · have hid' : A.map α₂ k (c.toSpaceTime
        (c'.symm (lrgcRead ((T.trans α₂ α).map k) c c' (s, z)), ⟨s, hs₁⟩)) =
        A.map α k (c.toSpaceTime (c'.symm z, ⟨s, hs₁⟩)) := hid hs₁
    have he := (hθ _ hT).2 s hs₁ hs₂ (by linarith)
    simp only [lrstSliceRead]
    rw [← hid', he]
  · have hcomp := (h4 c s hs₁).comp (hcs.mono hballT) (fun y hy => hxK (s, y) (hmemB s hs y hy) hs₁)
    exact (hcomp.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  · intro z' hz' heq
    have hx := h3 _ (hxK (s, z) hq hs₁) _ (hxK (s, z') (hmemB s hs z' hz') hs₁) rfl heq
    have hy : c'.symm z = c'.symm z' := congrArg Prod.fst (c.injective_toSpaceTime hx)
    rw [← c'.right_inv (hballT hz), ← c'.right_inv (hballT hz'), hy]

end Core

end RicciFlow.Bamler.Structure
