/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredRowPoleKernelBoundChildren
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowShiftChildrenProof

/-! # Child (α2b), the local shift of row kernels, over a map-distance child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Lemma 9.19(a) and Theorem 9.31(c) (`Thm_smooth_convergence`); Bamler I,
arXiv:2008.07093, Proposition 3.13 (`H_n`-concentration).

`centredRowKernelLocalShift_of_mapDistance` proves the frozen
`CentredRowKernelLocalShiftStatement` (`CentredRowPoleKernelBoundChildren.lean`) over one open
child and two proved row lemmas:

* (α2b-i) `CentredRowMapLocalDistanceStatement` (**open**): for `x ∈ ℛ*` and `ε > 0` there is a
  neighbourhood `U` of `x` such that eventually, for all `x' ∈ U`,
  `d_{Tᵢ + τ}(Dg.map i x, Dg.map i x') ≤ ε` at both times `τ ∈ {t(x), t(x')}`;
* (α2b-ii) `CentredPastRows.rowTwoPoint_wasserstein_le_ls` (**proved**): on one row, for
  `s ≤ t ≤ t' ≤ Tᵢ` in the regular slab,
  `d_{W₁}^{s}(ν_{q, t}, ν_{q', t'}) ≤ d_t(q, q') + d_{W₁}^{t}(ν_{q', t'; t}, δ_{q'})`
  (backward `W₁` contraction `conjugateKernelDistance_mono`, the triangle inequality, and the
  identification of the supplied and slab kernels `atRegularPole_kernel_eq`);
* the short-time drift `LimitRow.exists_wassersteinOne_drift_le` (proved, reused from
  `CodimTwoTdrrmRowShiftChildrenProof.lean`): under `r_Rm(q', t') > ρ` and `t' - t ≤ ρ²`,
  `d_{W₁}^{t}(ν_{q', t'; t}, δ_{q'}) ≤ (C + 2 √H_n) ρ`.

The assembly: `Dg.radius_lower` on the compact `S` gives a radius floor `r₀`; take
`ρ = min (r₀/2) (1/(4(C + 2√H_n)))`, `U = {|t(x') - t(x)| < ρ²} ∩ U₁` with `U₁` from (α2b-i) at
`ε = 1/4`; order the two times and apply (α2b-ii) with the drift bound at the later point.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The row lemma -/

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

variable [NeZero (Module.finrank ℝ E)]

/-- The kernel start of the limit row is the slab start `zᵢ - δᵢ⁻¹`. -/
theorem limitRow_splittingStart_eq_ls (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) :
    splittingStart (h.limitRow Y hent i).T (h.limitRow Y hent i).tolerance 1 =
      splittingStart (z i).time (δ i) 1 := by
  change splittingStart ((z i).time + 1 / 2)
      ((z i).time + 1 / 2 - splittingStart (z i).time (δ i) 1)⁻¹ 1 = _
  simp only [splittingStart, inv_inv, one_pow, mul_one]
  ring

/-- On the slab the supplied conjugate kernels of `X i` are those of the limit row. -/
theorem conjugateKernelProbability_eq_limitRow_ls (h : CentredPastRows A X e y w T₀ L z p B δ D)
    (Y : ℝ) (hent : h.PoleEntropy Y) (i : ℕ) {σ τ : ℝ}
    (has : (X i).kernelStart ≤ σ) (hστ : σ ≤ τ) (hτX : τ ≤ (X i).time)
    (hσ : splittingStart (h.limitRow Y hent i).T (h.limitRow Y hent i).tolerance 1 ≤ σ)
    (hτ : τ ≤ (h.limitRow Y hent i).T) (q : (X i).data.M) :
    conjugateKernelProbability (X i).data.S.base.metric (X i).kernel (X i).isKernel has hστ
        hτX q =
      conjugateKernelProbability (h.limitRow Y hent i).S.base.metric (h.limitRow Y hent i).K
        (h.limitRow Y hent i).heatKernel hσ hστ hτ q := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [coe_conjugateKernelProbability]
  rw [h.limitRow_splittingStart_eq_ls Y hent i] at hσ
  have hτ' : τ ≤ (z i).time + 1 / 2 := hτ
  symm
  rcases eq_or_lt_of_le hστ with rfl | hlt
  · exact (conjugateKernelMeasure_self _ _ _ _).trans (conjugateKernelMeasure_self _ _ _ _).symm
  · refine conjugateKernelMeasure_eq_of_kernel_row_eq _ fun y' => ?_
    exact (X i).atRegularPole_kernel_eq _ _ (h.start_lt i) (h.slab i) (h.kernelStart i)
      (by linarith [h.time i]) hσ hlt hτ' q y'

/-- **(α2b-ii), proved: two row kernels at nearby space-time points.** On the regular slab of
row `i`, for `s ≤ t ≤ t' ≤ Tᵢ`,
`d_{W₁}^{s}(ν_{q, t}, ν_{q', t'}) ≤ d_t(q, q') + d_{W₁}^{t}(ν_{q', t'; t}, δ_{q'})`, the first two
kernels the supplied ones of `X i`, the last one the limit-row kernel. Backward `W₁`
contraction from `s` to `t` (`conjugateKernelDistance_mono`), `ν_{q, t; t} = δ_q`, and the
triangle inequality through `δ_{q'}`. -/
theorem rowTwoPoint_wasserstein_le_ls (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) (q q' : (X i).data.M) {s t t' : ℝ}
    (hss : splittingStart (z i).time (δ i) 1 ≤ s) (htt' : t ≤ t')
    (ht'T : t' ≤ (h.limitRow Y hent i).T)
    (has : (X i).kernelStart ≤ s) (h₁ : s ≤ t) (h₂ : t ≤ (X i).time) (h₃ : s ≤ t')
    (h₄ : t' ≤ (X i).time) :
    (riemannianWassersteinOne ((X i).data.S.base.metric s)
      (conjugateKernelProbability (X i).data.S.base.metric (X i).kernel (X i).isKernel has h₁
        h₂ q)
      (conjugateKernelProbability (X i).data.S.base.metric (X i).kernel (X i).isKernel has h₃
        h₄ q')).toReal ≤
      (riemannianEDistOf ((X i).data.S.base.metric t) q q').toReal +
      (riemannianWassersteinOne ((h.limitRow Y hent i).S.base.metric t)
        (conjugateKernelProbability (h.limitRow Y hent i).S.base.metric (h.limitRow Y hent i).K
          (h.limitRow Y hent i).heatKernel
          ((h.limitRow_splittingStart_eq_ls Y hent i).trans_le (hss.trans h₁)) htt' ht'T q')
        (Measure.dirac q').toProbabilityMeasure).toReal := by
  have hσs : splittingStart (h.limitRow Y hent i).T (h.limitRow Y hent i).tolerance 1 ≤ s :=
    (h.limitRow_splittingStart_eq_ls Y hent i).trans_le hss
  have htT : t ≤ (h.limitRow Y hent i).T := htt'.trans ht'T
  have hσt := hσs.trans h₁
  rw [h.conjugateKernelProbability_eq_limitRow_ls Y hent i has h₁ h₂ hσs htT q,
    h.conjugateKernelProbability_eq_limitRow_ls Y hent i has h₃ h₄ hσs ht'T q']
  have hmono : (riemannianWassersteinOne ((h.limitRow Y hent i).S.base.metric s)
      (conjugateKernelProbability (h.limitRow Y hent i).S.base.metric (h.limitRow Y hent i).K
        (h.limitRow Y hent i).heatKernel hσs h₁ htT q)
      (conjugateKernelProbability (h.limitRow Y hent i).S.base.metric (h.limitRow Y hent i).K
        (h.limitRow Y hent i).heatKernel hσs h₃ ht'T q')).toReal ≤
      (riemannianWassersteinOne ((h.limitRow Y hent i).S.base.metric t)
      (conjugateKernelProbability (h.limitRow Y hent i).S.base.metric (h.limitRow Y hent i).K
        (h.limitRow Y hent i).heatKernel hσt le_rfl htT q)
      (conjugateKernelProbability (h.limitRow Y hent i).S.base.metric (h.limitRow Y hent i).K
        (h.limitRow Y hent i).heatKernel hσt htt' ht'T q')).toReal :=
    (h.limitRow Y hent i).heatKernel.conjugateKernelDistance_mono
      (h.limitRow Y hent i).locallySmooth hσs h₁ le_rfl htT htt' ht'T
      (fun r hr => (h.limitRow Y hent i).slab_superRicci' r
        ⟨hσs.trans_lt hr.1, hr.2.trans_le htT⟩) q q'
  rw [conjugateKernelProbability_self] at hmono
  have htri := riemannianWassersteinOne_toReal_triangle ((h.limitRow Y hent i).S.base.metric t)
    (Measure.dirac q).toProbabilityMeasure (Measure.dirac q').toProbabilityMeasure
    (conjugateKernelProbability (h.limitRow Y hent i).S.base.metric (h.limitRow Y hent i).K
      (h.limitRow Y hent i).heatKernel hσt htt' ht'T q')
  rw [riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm
    ((h.limitRow Y hent i).S.base.metric t) (Measure.dirac q').toProbabilityMeasure] at htri
  exact hmono.trans htri

end CentredPastRows

/-! ## The open child and the assembly -/

variable (E) in
/-- **Child (α2b-i), open: the glued maps are locally uniformly continuous into the rows.**
Bamler II, Theorem 9.31(c) (`joint_metric`, `time_vector`, `joint_smooth`, `exhausts` of the
glued maps), in the setting of `CentredRowKernelLocalShiftStatement`. For `x ∈ ℛ*` and `ε > 0`
there is a neighbourhood `U` of `x` such that eventually, for all `x' ∈ U`,
`d_{g(Tᵢ + τ)}(Dg.map i x, Dg.map i x') ≤ ε` for both `τ = t(x)` and `τ = t(x')`.

*Route.* `x ∈ ℛ* ⊆ ℛ` lies in a regular chart `(c, c')` of dimension `dim E`. Take `U` a
coordinate box `(t(x) - η, t(x) + η) × B(z(x), η)` with compact closure `K̄` in `ℛ*` (`ℛ*` is
open: the `Dg.domain k` are open and exhaust it). Eventually `K̄ ⊆ Dg.domain i`
(`Dg.exhausts`). Join `x` to `x'` by the coordinate segment `σ ↦ (σ(λ), z(λ))`; its image under
`Ψᵢ = lrstRead (Dg.map i)` is a smooth curve (`Dg.joint_smooth`). Its `g(Tᵢ + σ(λ))`-speed is
bounded by `|∂_σ Ψᵢ| |σ'| + |dΨᵢ ż|`: `dΨᵢ` is almost isometric from `g^∞` (`Dg.joint_metric`)
and `g(∂_σ Ψᵢ, dΨᵢ v) → 0` uniformly (`Dg.time_vector`), so `|∂_σ Ψᵢ| → 0` (since `dΨᵢ` is
onto, `dim = dim E`). The metrics `g(Tᵢ + τ)` and `g(Tᵢ + σ)` are uniformly comparable on the
image for `|σ - τ| ≤ 2η` (`|Ric| ≤ C` there, `Dg.radius_lower` on `K̄`). Hence the length is
`≤ C' η` eventually; choose `η` with `C' η ≤ ε`. Size: about 350 lines.

*Refute note.* Not vacuous (flat static rows, identity maps: `d = |x - x'|`). Without
`x ∈ ℛ*` it fails (no uniform modulus near a singular point). Only eventual statements are
made, and `U` is chosen in `ℛ*`, so junk values of `Dg.map i` off `Dg.domain i` do not
matter. -/
def CentredRowMapLocalDistanceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.limitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat id),
    ∀ x ∈ limitRowStar (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat, ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ x' ∈ U, ∀ τ : ℝ, (τ = (x.time : ℝ) ∨ τ = (x'.time : ℝ)) →
      riemannianEDistOf ((X (φ i)).data.S.base.metric ((h.limitRow Y hent (φ i)).T + τ))
        (Dg.map i x) (Dg.map i x') ≤ ENNReal.ofReal ε

/-- **`CentredRowKernelLocalShiftStatement` (α2b) over (α2b-i).** See the module docstring. -/
theorem centredRowKernelLocalShift_of_mapDistance
    (hd : CentredRowMapLocalDistanceStatement.{u} E) :
    CentredRowKernelLocalShiftStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn hcompat Dg S hSc
    hSsub x hx
  obtain ⟨r₀, hr₀, hrad⟩ := Dg.radius_lower S hSc hSsub
  obtain ⟨C₁, hC₁, hdrift⟩ := LimitRow.exists_wassersteinOne_drift_le.{u} (E := E)
  have hHn := Hn_pos (Module.finrank ℝ E)
  set K₀ : ℝ := C₁ + 2 * Real.sqrt (Hn (Module.finrank ℝ E)) with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  set ρ : ℝ := min (r₀ / 2) (1 / (4 * K₀)) with hρ
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hρK : K₀ * ρ ≤ 1 / 4 := by
    have h1 : ρ ≤ 1 / (4 * K₀) := min_le_right _ _
    calc K₀ * ρ ≤ K₀ * (1 / (4 * K₀)) := by gcongr
      _ = 1 / 4 := by field_simp
  obtain ⟨U₂, hU₂, hev⟩ := hd hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn
    hcompat Dg x (hSsub hx) (1 / 4) (by norm_num)
  have hU₁ : {x' : R.flow.SpaceTime | |(x'.time : ℝ) - x.time| < ρ ^ 2} ∈ 𝓝 x := by
    have hc : Continuous fun x' : R.flow.SpaceTime => |(x'.time : ℝ) - x.time| :=
      (R.flow.continuous_time.sub continuous_const).abs
    refine hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    simp only [sub_self, abs_zero]
    positivity
  refine ⟨_, inter_mem hU₁ hU₂, ?_⟩
  filter_upwards [hrad, hev] with i hi hdi x' hx' s t t' hs ht ht' has h₁ h₂ h₃ h₄
  obtain ⟨hsw, -⟩ := hSsub hx
  obtain ⟨hsw', -⟩ := hSsub hx'.2
  have hT : (h.limitRow Y hent (φ i)).T = (z (φ i)).time + 1 / 2 := rfl
  have hsa := h.start_add (φ i)
  have hss : splittingStart (z (φ i)).time (δ (φ i)) 1 ≤ s := by rw [hs]; linarith
  have hgap : |(x'.time : ℝ) - x.time| < ρ ^ 2 := hx'.1.1
  rw [abs_lt] at hgap
  -- the drift bound at a point of `S`, at its own time
  have hdr : ∀ (x₀ : R.flow.SpaceTime), x₀ ∈ S → ∀ (u u' : ℝ),
      u' = (h.limitRow Y hent (φ i)).T + (x₀.time : ℝ) → s < u → u ≤ u' → u' - u ≤ ρ ^ 2 →
      ∀ (hu₁ : splittingStart (h.limitRow Y hent (φ i)).T (h.limitRow Y hent (φ i)).tolerance 1
          ≤ u) (hu₂ : u ≤ u') (hu₃ : u' ≤ (h.limitRow Y hent (φ i)).T),
      (riemannianWassersteinOne ((h.limitRow Y hent (φ i)).S.base.metric u)
        (conjugateKernelProbability (h.limitRow Y hent (φ i)).S.base.metric
          (h.limitRow Y hent (φ i)).K (h.limitRow Y hent (φ i)).heatKernel hu₁ hu₂ hu₃
          (Dg.map i x₀))
        (Measure.dirac (Dg.map i x₀)).toProbabilityMeasure).toReal ≤ K₀ * ρ := by
    intro x₀ hx₀ u u' hu' hsu huu' hgu hu₁ hu₂ hu₃
    obtain ⟨hsw₀, -⟩ := hSsub hx₀
    have hst : splittingStart (h.limitRow Y hent (φ i)).T (h.limitRow Y hent (φ i)).tolerance 1
        < u := by
      rw [h.limitRow_splittingStart_eq_ls Y hent (φ i)]; linarith
    have hu'T : u' < (h.limitRow Y hent (φ i)).T := by rw [hu']; linarith [hsw₀.2]
    have hr : ENNReal.ofReal ρ < curvatureRadius (h.limitRow Y hent (φ i)).S (Dg.map i x₀) u' := by
      rw [hu']
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hρr).trans_le (hi x₀ hx₀)
    have := hdrift (h.limitRow Y hent (φ i)) (Dg.map i x₀) hρpos hu₁ hu₂ hu₃ hst hu'T hgu hr
    calc _ ≤ C₁ * ρ + 2 * (Real.sqrt (Hn (Module.finrank ℝ E)) * ρ) := this
      _ = K₀ * ρ := by rw [hK₀]; ring
  -- the symmetry of the Riemannian distance
  have hcomm : ∀ (τ : ℝ) (a b : (X (φ i)).data.M),
      riemannianEDistOf ((X (φ i)).data.S.base.metric τ) a b =
        riemannianEDistOf ((X (φ i)).data.S.base.metric τ) b a := by
    intro τ a b
    rw [← riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm,
      riemannianWassersteinOne_dirac_dirac]
  rcases le_total t t' with htt' | ht't
  · have ht'T : t' ≤ (h.limitRow Y hent (φ i)).T := by rw [ht', hT]; linarith [hsw'.2]
    have key := h.rowTwoPoint_wasserstein_le_ls Y hent (φ i) (Dg.map i x) (Dg.map i x') hss
      htt' ht'T has h₁ h₂ h₃ h₄
    have hd1 := hdi x' hx'.1.2 x.time (Or.inl rfl)
    rw [← ht] at hd1
    have hd1' := ENNReal.toReal_le_of_le_ofReal (by norm_num) hd1
    have hst : s < t := by rw [hs, ht]; linarith [hsw.1]
    have hdd := hdr x' hx'.2 t t' ht' hst htt' (by rw [ht, ht']; linarith)
      ((h.limitRow_splittingStart_eq_ls Y hent (φ i)).trans_le (hss.trans h₁)) htt' ht'T
    linarith
  · have htT : t ≤ (h.limitRow Y hent (φ i)).T := by rw [ht, hT]; linarith [hsw.2]
    rw [riemannianWassersteinOne_comm]
    have key := h.rowTwoPoint_wasserstein_le_ls Y hent (φ i) (Dg.map i x') (Dg.map i x) hss
      ht't htT has h₃ h₄ h₁ h₂
    have hd1 := hdi x' hx'.1.2 x'.time (Or.inr rfl)
    rw [← ht', hcomm] at hd1
    have hd1' := ENNReal.toReal_le_of_le_ofReal (by norm_num) hd1
    have hst : s < t' := by rw [hs, ht']; linarith [hsw'.1]
    have hdd := hdr x hx t' t ht hst ht't (by rw [ht, ht']; linarith)
      ((h.limitRow_splittingStart_eq_ls Y hent (φ i)).trans_le (hss.trans h₃)) ht't htT
    linarith

end RicciFlow.Bamler.Structure
