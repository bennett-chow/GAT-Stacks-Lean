/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueRicciDecayProof
import RicciFlow.Bamler.Structure.HamiltonChartAssembly

/-! # The interior bounds of the row Ricci coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561, with Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31) for the glued maps, and
Hamilton's compactness lemma with Shi's estimates.

`rowSliceGlueRicciBounds` proves `RowSliceGlueRicciBoundsStatementGen E n k Δ`
(`RowSliceGenGlueRicciDecayProof.lean`) with no new child.

*Proof.* Given a compact `K ⊆ c'.target`, take an open `U ⊇ K` with compact closure in
`c'.target` and the slice maps `Φ_i = ψ_i(φ(c'⁻¹ ·, -a))`. By `exhausts` the slice of
`closure U` eventually lies in the domains of `ψ_i`, so `Φ_i` is eventually smooth near
`closure U` (`slice_smooth`) and injective there (`injOn`); `slice_metric` gives the `C^∞`
convergence of `Φ_i^* g_i(-a)` to the chart metric of `g^∞_{-a}`, and `radius_lower` gives a
curvature radius floor `r₀` at the times `-a`, hence `|Rm| ≤ (r₀/2)⁻²` on
`Φ_i(closure U) × [-a - ρ², -a + ρ²]` for `ρ ≤ r₀/2`. The proved Shi-type chart bound
`ricciFlowChartMetricFamilyBound` then gives eventual uniform smoothness of the coordinate
metric family `H_i(σ, z, v, w) = g_i(-a + σ)(dΦ_i v, dΦ_i w)` on `(-ρ², ρ²) × U × ℝⁿ × ℝⁿ`.
By the Ricci flow equation `∂_σ H_i = -2 R_i` (`hasDerivAt_rowMetricCoord`), so
`R_i = ∂H_i · (-1/2, 0)`, and the generic `eventuallyUniformlySmoothOn_of_hasDerivAt_fst`
transfers eventual uniform smoothness from `H_i` to `R_i`. Take `η = ρ²/2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.ParabolicInterior
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic calculus -/

/-- **Uniform smoothness passes to a time derivative.** If `H_i` are eventually uniformly
smooth on an open `W ⊆ ℝ × V` and `∂_s H_i(s, q.2) = c R_i(q)` at every `q ∈ W` (`c ≠ 0`),
then the `R_i` are eventually uniformly smooth on `W`. -/
theorem eventuallyUniformlySmoothOn_of_hasDerivAt_fst {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W : Set (ℝ × V)} (hW : IsOpen W) {H Rf : ℕ → ℝ × V → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hH : EventuallyUniformlySmoothOn W H)
    (hd : ∀ᶠ i in atTop, ∀ q ∈ W, HasDerivAt (fun s => H i (s, q.2)) (c * Rf i q) q.1) :
    EventuallyUniformlySmoothOn W Rf := by
  set v : ℝ × V := c⁻¹ • ((1 : ℝ), (0 : V)) with hv
  have key : ∀ i, ContDiffOn ℝ ∞ (H i) W →
      (∀ q ∈ W, HasDerivAt (fun s => H i (s, q.2)) (c * Rf i q) q.1) →
      ∀ q ∈ W, Rf i q = fderiv ℝ (H i) q v := by
    intro i hHi hdi q hq
    have hdiff : DifferentiableAt ℝ (H i) q :=
      (hHi.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : V)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have h2 : HasDerivAt (fun s => H i (s, q.2)) (fderiv ℝ (H i) q ((1 : ℝ), (0 : V))) q.1 :=
      HasFDerivAt.comp_hasDerivAt (x := q.1) hdiff.hasFDerivAt hl
    have h3 := (hdi q hq).unique h2
    rw [hv, map_smul, smul_eq_mul, ← h3, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [hH.1, hd] with i hHi hdi
    have hfd := ((contDiffOn_infty_iff_fderiv_of_isOpen hW).1 hHi).2
    exact (hfd.clm_apply contDiffOn_const).congr fun q hq => key i hHi hdi q hq
  · obtain ⟨C, hC⟩ := hH.2 Q hQ hQW (m + 1)
    refine ⟨‖v‖ * C, ?_⟩
    filter_upwards [hH.1, hd, hC] with i hHi hdi hCi q hq
    have hfd := ((contDiffOn_infty_iff_fderiv_of_isOpen hW).1 hHi).2
    have heq : Rf i =ᶠ[𝓝 q] fun x => fderiv ℝ (H i) x v := by
      filter_upwards [hW.mem_nhds (hQW hq)] with x hx using key i hHi hdi x hx
    rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds]
    calc ‖iteratedFDeriv ℝ m (fun x => fderiv ℝ (H i) x v) q‖
        ≤ ‖v‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ (H i)) q‖ :=
          norm_iteratedFDeriv_clm_apply_const (hfd.contDiffAt (hW.mem_nhds (hQW hq)))
            (by exact_mod_cast le_top)
      _ = ‖v‖ * ‖iteratedFDeriv ℝ (m + 1) (H i) q‖ := by rw [norm_iteratedFDeriv_fderiv]
      _ ≤ ‖v‖ * C := mul_le_mul_of_nonneg_left (hCi q hq) (norm_nonneg _)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The bounds child -/

/-- **`RowSliceGlueRicciBoundsStatementGen`, proved** (Hamilton/Shi through
`ricciFlowChartMetricFamilyBound`, and `∂_σ H_i = -2 R_i`). -/
theorem rowSliceGlueRicciBounds {n k Δ : ℕ} :
    RowSliceGlueRicciBoundsStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv a
    ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hdE : φc.dim = Module.finrank ℝ E := hn.trans hdim.symm
  obtain ⟨U, hUo, hKU, hUt, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK c'.open_target hKc
  have hcont : Continuous fun y : φc.Carrier => φc.toSpaceTime (y, ⟨-a, ht.1⟩) :=
    φc.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set Kst := (fun z => φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩)) '' closure U with hKstdef
  have hKst : IsCompact Kst :=
    hUc.image_of_continuousOn (hcont.comp_continuousOn (c'.continuousOn_symm.mono hUt))
  have hKstar : Kst ⊆ limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b
      hI hIn hcompat := by
    rintro _ ⟨z, _, rfl⟩
    exact hmem (φc.toSliceManifold ht hn (c'.symm z))
  have hdom := D.exhausts Kst hKst hKstar
  obtain ⟨r₀, hr₀, hrad⟩ := D.radius_lower Kst hKst hKstar
  set ρ : ℝ := min (r₀ / 2) (1 / 2) with hρdef
  have hρ : 0 < ρ := lt_min (half_pos hr₀) (by norm_num)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρsq : ρ ^ 2 ≤ 1 / 4 := by nlinarith
  set Φ : ∀ i, EuclideanSpace ℝ (Fin φc.dim) → (hrows.limitRow (φ (κ i))).M :=
    fun i w => D.map i (φc.toSpaceTime (c'.symm w, ⟨-a, ht.1⟩)) with hΦ
  -- the time window lies in the slab
  have hD : ∀ᶠ i in atTop, Icc (-a - ρ ^ 2) (-a + ρ ^ 2) ⊆
      (hrows.limitRow (φ (κ i))).D.carrier := by
    refine Eventually.of_forall fun i σ hσ => ?_
    have h4 := hrows.four_le_slab_length (φ (κ i))
    have h0 := htime (φ (κ i))
    change σ ∈ Icc (X (φ (κ i))).kernelStart (X (φ (κ i))).time
    rw [h0] at h4 ⊢
    exact ⟨by linarith [hσ.1, ha.2], by linarith [hσ.2, ha.1]⟩
  -- smoothness and injectivity of the slice maps
  have hsm : ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞ (Φ i) z := by
    filter_upwards [hdom] with i hi z hz
    have hzt : z ∈ c'.target := hUt hz
    have hO : IsOpen {y : φc.Carrier | φc.toSpaceTime (y, ⟨-a, ht.1⟩) ∈ D.domain i} :=
      (D.domain_open i).preimage hcont
    have hFat : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞
        (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) (c'.symm z) :=
      (D.slice_smooth φc i (-a) ht.1).contMDiffAt (hO.mem_nhds (hi (mem_image_of_mem _ hz)))
    have hsymm : ContMDiffAt (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm z :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
        (c'.open_target.mem_nhds hzt)
    exact hFat.comp z hsymm
  have hinj : ∀ᶠ i in atTop, InjOn (Φ i) (closure U) := by
    filter_upwards [hdom] with i hi z₁ hz₁ z₂ hz₂ he
    have h := D.injOn i (φc.toSpaceTime (c'.symm z₁, ⟨-a, ht.1⟩))
      (hi (mem_image_of_mem _ hz₁)) (φc.toSpaceTime (c'.symm z₂, ⟨-a, ht.1⟩))
      (hi (mem_image_of_mem _ hz₂)) rfl he
    have h2 := φc.isOpenEmbedding_toSpaceTime.injective h
    have h3 : c'.symm z₁ = c'.symm z₂ := congrArg Prod.fst h2
    rw [← c'.right_inv (hUt hz₁), ← c'.right_inv (hUt hz₂), h3]
  -- the curvature bound from the curvature radius floor
  have hcurv : ∃ A' : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ∀ σ ∈ Icc (-a - ρ ^ 2) (-a + ρ ^ 2),
        Real.sqrt (normSq0S ((hrows.limitRow (φ (κ i))).S.base.metric σ) (Φ i z) 4
          ((hrows.limitRow (φ (κ i))).S.base.rm04 σ (Φ i z))) ≤ A' := by
    refine ⟨(r₀ / 2)⁻¹ ^ 2, ?_⟩
    filter_upwards [hrad, hD] with i hi hiD z hz σ hσ
    have hle := hi (φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩)) (mem_image_of_mem _ hz)
    have h := isCurvatureRadius_of_lt (hrows.limitRow (φ (κ i))).S (half_pos hr₀)
      (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (half_lt_self hr₀)).trans_le hle)
    rw [show (X (φ (κ i))).time = 0 from htime (φ (κ i)), zero_add] at h
    have hcr : IsCurvatureRadius (hrows.limitRow (φ (κ i))).S (Φ i z) (-a) (r₀ / 2) := h
    have hρsqr : ρ ^ 2 ≤ (r₀ / 2) ^ 2 := pow_le_pow_left₀ hρ.le hρr 2
    have hσ2 : |σ - -a| ≤ (r₀ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    exact hcr.2 σ (hiD hσ) hσ2 _ ((le_of_eq (riemannianEDistOf_self _ _)).trans_lt
      (ENNReal.ofReal_pos.mpr (half_pos hr₀)))
  -- the metric convergence at the time `-a`
  have hmetconv : ∀ p : ℕ, MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1)) p
      (fun i q => ((hrows.limitRow (φ (κ i))).S.base.metric (-a)).inner (Φ i q.1)
        (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) q.1 q.2.1)
        (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      (sliceMetricCoord (φc.metric (-a)) c') := by
    intro p
    have h := D.slice_metric φc (-a) ht.1 c' hc' (closure U) hUt hUc
      (fun z hz => hKstar (mem_image_of_mem _ hz)) p
    simp only [htime, zero_add] at h
    exact h
  obtain ⟨hmet, -⟩ := ricciFlowChartMetricFamilyBound E A (fun i => hrows.limitRow (φ (κ i)))
    (fun _ => -a) ρ φc.dim Φ U c'.target (sliceMetricCoord (φc.metric (-a)) c') hdE hρ hUo
    hUc c'.open_target hUt hD hsm hinj (sliceMetricCoord_contDiffOn _ hc')
    (fun z hz v hv => sliceMetricCoord_pos _ hc' hz hv) hmetconv hcurv
  -- `∂_σ H_i = -2 R_i`
  set W : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim)) :=
    Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ (U ×ˢ univ) with hWdef
  have hWo : IsOpen W := isOpen_Ioo.prod (hUo.prod isOpen_univ)
  have hderiv : ∀ᶠ i in atTop, ∀ q ∈ W, HasDerivAt
      (fun s => chartMetricFamily (hrows.limitRow (φ (κ i))).S.base.metric (-a) (Φ i)
        (s, q.2))
      ((-2 : ℝ) * rowRicciCoord (X (φ (κ i))) (-a)
        (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c' q) q.1 := by
    refine Eventually.of_forall fun i q hq => ?_
    have h4 := hrows.four_le_slab_length (φ (κ i))
    have h0 := htime (φ (κ i))
    rw [h0] at h4
    have hq1 : q.1 ∈ Ioo (-ρ ^ 2) (ρ ^ 2) := hq.1
    have hslab : -a + q.1 ∈ Icc (X (φ (κ i))).kernelStart (X (φ (κ i))).time := by
      rw [h0]
      exact ⟨by linarith [hq1.1, ha.2], by linarith [hq1.2, ha.1]⟩
    have h := (X (φ (κ i))).hasDerivAt_rowMetricCoord (-a)
      (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c' q
      (hrows.regular (φ (κ i)) hslab)
    rw [smul_eq_mul] at h
    exact h
  have hRS := eventuallyUniformlySmoothOn_of_hasDerivAt_fst hWo
    (H := fun i => chartMetricFamily (hrows.limitRow (φ (κ i))).S.base.metric (-a) (Φ i))
    (Rf := fun i => rowRicciCoord (X (φ (κ i))) (-a)
      (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c')
    (c := -2) (by norm_num) hmet hderiv
  refine ⟨ρ ^ 2 / 2, by positivity, fun Q hQ hQsub => ?_⟩
  have hQW : Q ⊆ W := fun q hq => by
    obtain ⟨⟨h1, h2⟩, hz, -⟩ := hQsub hq
    exact ⟨⟨by linarith, by linarith⟩, hKU hz, mem_univ _⟩
  exact ⟨hRS.1.mono fun i hi q hq => hi.contDiffAt (hWo.mem_nhds (hQW hq)),
    fun r => hRS.2 Q hQ hQW r⟩

end RicciFlow.Bamler.Structure
