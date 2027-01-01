/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueSmoothSlice
import RicciFlow.Bamler.Structure.LimitRowGlueJointRow
import RicciFlow.Bamler.Structure.LimitRowChartTimesNhd

/-! # Joint smoothness of the local maps of an atlas member

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21), proof l.6018–6186.

`limitRowGlueLocalJointSmooth` proves `LimitRowGlueLocalJointSmoothStatement E`. Take `k` so
large that `toCarrier k` is a local diffeomorphism and the stage chart times contain those of
`K.lim` (`ConvergenceChart.eventually_embedding`). Fix a point `(σ₀, z₀)` of the chart region,
`y₀ = c'⁻¹ z₀`, so that `c(y₀, σ₀)` lies in `W_K` and equals `K'(p₀, σ₀)` for the lift `K'` of
`K.lim` to `R`. Then:

* `σ₀` is interior to the times of `c` and of `K'` (`limitRowChartTimesNhd`), and `R` is
  `H`-concentrated, so the transitions from `c` to `K'` are time independent
  (`IsHConcentrated.transitionsTimeIndependent`): `c(y, σ) = K'(χ y, σ)` near `(y₀, σ₀)`, with
  `χ` the smooth slice transition at `σ₀` (`RegularChart.exists_sliceTransition_isometry`);
* the stage chart `D = K.chart k` is static in the row manifold
  (`LimitRow.eventually_windowRegularChart_slice_eq`): `D_σ(w) = D_{σ₀}(w)` near
  `(toCarrier k (χ y₀), σ₀)`.

Hence near `(σ₀, z₀)` the space-time read is `(σ, z) ↦ D_{σ₀}(toCarrier k (χ (c'⁻¹ z)))`
(`lrglMap_eq`), a smooth function of `z` alone (`LimitRow.contMDiff_windowRegularChart_slice`).
The compact `L` is not needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The space-time read of a local map is locally static**: for `k` past the embedding
threshold of `K`, near a chart point `(σ₀, z₀)` of a regular chart `c` of `R` with `σ₀` interior to
the chart times, `z₀ ∈ c'.target` and `c(c'⁻¹ z₀, σ₀) ∈ W_K`, the read
`(σ, z) ↦ ψ^K_k(c(c'⁻¹ z, σ))` is a function `G` of `z` alone, smooth at `z₀`. -/
theorem lrglRead_eventuallyEq_static [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E))) {τ : ℕ → ℕ}
    (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
      ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0))
    {k : ℕ} (hk : K.lim.times ⊆ (K.chart k).times ∧ Function.Injective (K.toCarrier k) ∧
      IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) ∞ (K.toCarrier k))
    (c : R.flow.RegularChart) {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) {σ₀ : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin c.dim)} (hσint : σ₀ ∈ interior c.times) (hz₀ : z₀ ∈ c'.target)
    (hx : ∀ h : σ₀ ∈ c.times, c.toSpaceTime (c'.symm z₀, ⟨σ₀, h⟩) ∈ lrglChartDom K) :
    ∃ G : EuclideanSpace ℝ (Fin c.dim) → (Z (φ (τ k + M))).M,
      ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, E) ∞ G z₀ ∧
      lrstRead (lrglMap K k) (Z (φ (τ k + M))).p c c' =ᶠ[𝓝 (σ₀, z₀)] G ∘ Prod.snd := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  let K' : R.flow.RegularChart :=
    RegularChart.liftTimeRestrictionOfLeftAccumulation (F := R.flow)
      (hJI := inter_subset_right) K.lim hopen hleft
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  have hσ₀ : σ₀ ∈ c.times := interior_subset hσint
  obtain ⟨hsw, p₀, hp₀⟩ := hx hσ₀
  have hp₀s : ((p₀.2 : K.lim.times) : ℝ) = σ₀ := congrArg (fun w => (w.time : ℝ)) hp₀
  have htK : σ₀ ∈ K.lim.times := hp₀s ▸ p₀.2.2
  have hK'0 : K'.toSpaceTime (p₀.1, ⟨σ₀, htK⟩) = c.toSpaceTime (c'.symm z₀, ⟨σ₀, hσ₀⟩) := by
    have hq : (p₀.1, (⟨σ₀, htK⟩ : K.lim.times)) = p₀ := Prod.ext rfl (Subtype.ext hp₀s.symm)
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right
      (K.lim.toSpaceTime (p₀.1, ⟨σ₀, htK⟩))).val = _
    rw [hq, hp₀]
    rfl
  -- the times of `K'` are a neighbourhood of `σ₀`
  have hσneg : σ₀ < 0 := hsw.2
  have hIic : R.times ∈ 𝓝 σ₀ := by rw [hR]; exact Iic_mem_nhds hσneg
  have hK'w : K'.times ∈ 𝓝[R.times] σ₀ :=
    limitRowChartTimesNhd Y Z hlim φ R C hZ K' σ₀ htK hσneg ⟨p₀.1⟩
  have hKn : K.lim.times ∈ 𝓝 σ₀ := by
    rw [nhdsWithin_eq_nhds.2 hIic] at hK'w
    exact hK'w
  have hcn : c.times ∈ 𝓝 σ₀ := mem_interior_iff_mem_nhds.1 hσint
  -- time independence of the transitions from `c` to `K'`
  obtain ⟨χ, U, hU, J, hJ, hχ⟩ := hH.transitionsTimeIndependent c K' (c'.symm z₀) p₀.1 σ₀
    ⟨hσ₀, mem_nhdsWithin_of_mem_nhds hcn⟩ ⟨htK, mem_nhdsWithin_of_mem_nhds hKn⟩ hK'0.symm
  obtain ⟨-, χ', U', hU', hy₀U', -, hχ', hχ'd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c K' hσ₀ htK hK'0.symm
  have hJ0 : {s : ℝ | s ∈ R.times → s ∈ J} ∈ 𝓝 σ₀ := by
    rw [mem_nhdsWithin_iff_eventually] at hJ
    exact hJ
  -- the stage chart is static
  have hDn : (K.chart k).times ∈ 𝓝 σ₀ := mem_of_superset hKn hk.1
  have hrow := LimitRow.eventually_windowRegularChart_slice_eq (Z (φ (τ k + M))) a (hlt (τ k))
    (K.chart k) (hS.hConcentrated (some (τ k))) (hk.1 htK) hDn
    (K.toCarrier k (χ' (c'.symm z₀)))
  have hχ'0 : ContMDiffAt (𝓡 c.dim) (𝓡 K'.dim) ∞ χ' (c'.symm z₀) :=
    (hχ'd ⟨c'.symm z₀, hy₀U'⟩).contMDiffAt
  have hsym : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm z₀ :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') hz₀
  let f : ℝ × EuclideanSpace ℝ (Fin c.dim) → (K.chart k).Carrier × ℝ :=
    fun q => (K.toCarrier k (χ' (c'.symm q.2)), q.1)
  have hsnd : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => c'.symm q.2)
      (σ₀, z₀) := (c'.continuousAt_symm hz₀).comp continuousAt_snd
  have hχc : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => χ' (c'.symm q.2))
      (σ₀, z₀) :=
    ContinuousAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => c'.symm q.2)
      (x := (σ₀, z₀)) hχ'0.continuousAt hsnd
  have hfc : ContinuousAt f (σ₀, z₀) :=
    (hk.2.2.contMDiff.continuous.continuousAt.comp hχc).prodMk continuousAt_fst
  let G : EuclideanSpace ℝ (Fin c.dim) → (Z (φ (τ k + M))).M :=
    fun z => ((K.chart k).slice ⟨σ₀, hk.1 htK⟩ (K.toCarrier k (χ' (c'.symm z)))).val
  have hEq : lrstRead (lrglMap K k) (Z (φ (τ k + M))).p c c' =ᶠ[𝓝 (σ₀, z₀)] G ∘ Prod.snd := by
    have e1 := (continuousAt_fst (p := (σ₀, z₀))).preimage_mem_nhds (isOpen_interior.mem_nhds hσint)
    have e2 := (continuousAt_fst (p := (σ₀, z₀))).preimage_mem_nhds hKn
    have e3 := (continuousAt_fst (p := (σ₀, z₀))).preimage_mem_nhds (isOpen_Ioo.mem_nhds hsw)
    have e4 := (continuousAt_fst (p := (σ₀, z₀))).preimage_mem_nhds hJ0
    have e5 := hsnd.preimage_mem_nhds (inter_mem hU (hU'.mem_nhds hy₀U'))
    have e6 := hfc.tendsto.eventually hrow
    filter_upwards [e1, e2, e3, e4, e5, e6] with q hq1 hq2 hq3 hq4 hq5 hq6
    obtain ⟨σ, z⟩ := q
    have hσc : σ ∈ c.times := interior_subset hq1
    have hσJ : σ ∈ J := hq4 (c.times_subset hσc)
    have h1 := hχ (c'.symm z) hq5.1 σ hσc hq2 hσJ
    have h0 := hχ (c'.symm z) hq5.1 σ₀ hσ₀ htK (mem_of_mem_nhds hJ0 (c.times_subset hσ₀))
    have hχχ : χ (c'.symm z) = χ' (c'.symm z) :=
      congrArg Prod.fst (K'.injective_toSpaceTime (h0.symm.trans (hχ' _ hq5.2)))
    have hsw' : ((c.toSpaceTime (c'.symm z, ⟨σ, hσc⟩)).time : ℝ) ∈ Ioo a 0 := hq3
    have hw : K.lim.toSpaceTime (χ (c'.symm z), ⟨σ, hq2⟩) =
        limitRowWindowPoint Z φ R M a (c.toSpaceTime (c'.symm z, ⟨σ, hσc⟩)).time.2 hsw'
          (c.toSpaceTime (c'.symm z, ⟨σ, hσc⟩)).point :=
      limitRowWindowPoint_eq_of_restrict (x := c.toSpaceTime (c'.symm z, ⟨σ, hσc⟩)) hsw' _
        h1.symm
    have hx : c.toSpaceTime (c'.symm z, ⟨σ, hσc⟩) ∈ lrglChartDom K := ⟨hsw', _, hw⟩
    have hm := lrglMap_eq K k hx (χ (c'.symm z), ⟨σ, hq2⟩) hw (hk.1 hq2)
    simp only [lrstRead, lrstSliceRead, dite_eq_left hσc, Function.comp_apply]
    rw [hm]
    simp only [hχχ]
    exact hq6 (hk.1 hq2)
  have hg := LimitRow.contMDiff_windowRegularChart_slice (Z (φ (τ k + M))) a (hlt (τ k))
    (K.chart k) ⟨σ₀, hk.1 htK⟩
  have hG : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, E) ∞ G z₀ :=
    hg.contMDiffAt.comp z₀ (hk.2.2.contMDiff.contMDiffAt.comp z₀ (hχ'0.comp z₀ hsym))
  exact ⟨G, hG, hEq⟩

/-- **`LimitRowGlueLocalJointSmoothStatement E`**: the space-time reads of the local maps of an
atlas member, through every regular chart of `R`, are eventually smooth on the chart region of
`W_K`. -/
theorem limitRowGlueLocalJointSmooth : LimitRowGlueLocalJointSmoothStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS τ _ K L _ hLW
  filter_upwards [K.eventually_embedding] with k hk
  intro c c' hc' q₀ hq₀
  obtain ⟨σ₀, z₀⟩ := q₀
  obtain ⟨hσint, hz₀, hLq⟩ := hq₀
  obtain ⟨G, hG, hEq⟩ := lrglRead_eventuallyEq_static hlim hZ hlt hS K hk c hc' hσint hz₀
    fun h => hLW (hLq h)
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞ (G ∘ Prod.snd)
      (σ₀, z₀) :=
    ContMDiffAt.comp (f := Prod.snd) (σ₀, z₀) hG contDiff_snd.contMDiff.contMDiffAt
  exact (hF.congr_of_eventuallyEq hEq).contMDiffWithinAt

end RicciFlow.Bamler.Structure
