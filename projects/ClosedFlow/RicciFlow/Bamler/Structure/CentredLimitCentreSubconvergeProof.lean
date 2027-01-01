/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreClaimProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved
import RicciFlow.Bamler.Regularity.CurvatureRadiusNorm
import RicciFlow.Analysis.Heat.Evolving.KernelDiagonalLower
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelDiagonal
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedEntropy
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # Child 1 of the Claim of `Lem_improve_rrm_10`: the centres subconverge, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, the Claim,
first part (TeX lines 7111, 7115–7119). `centredLimitCentreSubconverge` proves the frozen
`CentredLimitCentreSubconvergeStatement` (`CentredLimitCentreClaimProof.lean`) outright.

* **Radius floor** (`CentredPastRows.limitRow_centre_radius`). The row of `h.limitRow` is the
  original flow restricted to `[zᵢ - δᵢ⁻¹, zᵢ + 1/2]`; shrinking the time domain can only enlarge
  the curvature radius, so `r_Rm(pᵢ, zᵢ) ≥ 1` (`CentredPastRows.radius`) passes to the row at
  shifted age `1/2`.
* **Potential floor** (`CentredPastRows.limitRow_centre_potential`). Along the worldline of `pᵢ`
  on `[zᵢ, zᵢ + 1/2]` the two-sided radius gives `|Rm| ≤ (4/3)²`, hence `R ≤ n² (4/3)²`. The
  diagonal bound for the actual regular-slab kernel (Perelman's Harnack inequality at the pole,
  `terminalDensity_diagonal_lower`) gives `f_{pᵢ, zᵢ + 1/2}(pᵢ, zᵢ) ≤ n² (4/3)² / 6`. This replaces
  the Wasserstein route of Bamler I Proposition 9.5 by the pointwise diagonal Harnack bound,
  which is what the regular-scale floor asks for.
* **Subconvergence.** The floors at age `a = 1/2` feed the proved, hypothesis-free
  `limitRowRegularScaleSubconverge'` (`LimitRowRegularScaleOverPointLimitProved.lean`), with
  `κ = id` and `s ≡ 1/2`. Its vocabulary `LimitRowAlongPointsConverge` has the body of
  `CentredLimitPointsConverge`, so the witness passes verbatim.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash transfer,
`NoncollapsedRFLimit*` statement, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, all-`φ`/all-`Δ`, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is used. The only row curvature
input is the field `CentredPastRows.radius`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parabolic bound radius can only grow when the time domain shrinks. -/
private theorem parabolicBoundRadius_anti_domain_csc {Q : Type*} {d : ℝ → Q → Q → ℝ≥0∞}
    {F : ℝ → Q → ℝ} {I J : Set ℝ} (hJI : J ⊆ I) (x : Q) (t : ℝ) :
    parabolicBoundRadius d F I x t ≤ parabolicBoundRadius d F J x t :=
  iSup₂_le fun r hr => le_iSup₂_of_le
    (f := fun r (_ : IsParabolicBoundRadius d F J x t r) => ENNReal.ofReal r) r
    ⟨hr.1, fun s hs => hr.2 s (hJI hs)⟩ le_rfl

/-- The Perelman potential of a positive density, as `-log u - (n/2) log(4πτ)`. -/
private theorem perelmanPotential_eq_csc {Q : Type*} (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (u : Q → ℝ) (x : Q) (hu : 0 < u x) :
    perelmanPotential n τ u x = -Real.log (u x) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
  have hpi := Real.pi_pos
  have hp := prefactor_pos n hτ
  unfold perelmanPotential
  rw [Real.log_div hu.ne' hp.ne']
  unfold perelmanDensityPrefactor
  rw [Real.rpow_eq_pow, Real.log_rpow (by positivity)]
  ring

variable (E) in
/-- The scalar-curvature bound `n² (4/3)²` on the centre worldline. -/
def centreScalarConstant : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * ((3 / 4 : ℝ)⁻¹ ^ 2)

omit [FiniteDimensional ℝ E] in
theorem centreScalarConstant_nonneg : 0 ≤ centreScalarConstant E := by
  unfold centreScalarConstant
  positivity

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

/-- **Scalar curvature on the centre worldline.** For `r ∈ (0, 1/2]`, `R(pᵢ, zᵢ + 1/2 - r)` is
at most `n² (4/3)²`, from `r_Rm(pᵢ, zᵢ) ≥ 1`. -/
theorem centre_scalar_le (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      (X i).data.S.scalar ((z i).time + 1 / 2 - r) (p i) ≤ centreScalarConstant E := by
  intro r hr
  have haz := h.start_add i
  have h916 : (3 / 4 : ℝ) ^ 2 = 9 / 16 := by norm_num
  have hs : (z i).time + 1 / 2 - r ∈ (X i).domain.carrier :=
    (X i).domain.regular_subset (h.slab i ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have hRm := RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound
    (X i).data.S one_pos (h.radius i) (ρ := 3 / 4) ⟨by norm_num, by norm_num⟩ hs
    ⟨by linarith [hr.2, h916], by linarith [hr.1, h916]⟩ (y := p i)
    (by
      change riemannianEDistOf _ (p i) (p i) < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by norm_num))
  have hsc := scalar_abs_le_rm ((X i).data.S.base.metric ((z i).time + 1 / 2 - r)) (p i)
  change |metricScalarAt ((X i).data.S.base.metric ((z i).time + 1 / 2 - r)) (p i)| ≤
    (Module.finrank ℝ E : ℝ) ^ 2 * _ at hsc
  change metricScalarAt ((X i).data.S.base.metric ((z i).time + 1 / 2 - r)) (p i) ≤ _
  unfold centreScalarConstant
  calc _ ≤ |metricScalarAt ((X i).data.S.base.metric ((z i).time + 1 / 2 - r)) (p i)| :=
        le_abs_self _
    _ ≤ _ := hsc
    _ ≤ _ := mul_le_mul_of_nonneg_left hRm (by positivity)

variable [NeZero (Module.finrank ℝ E)]

/-- **Radius floor at the centre.** The row's curvature radius at `(pᵢ, zᵢ)` (shifted age `1/2`)
is at least `1`: the row is the original flow on a smaller time domain. -/
theorem limitRow_centre_radius (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) :
    ENNReal.ofReal 1 ≤ curvatureRadius (h.limitRow Y hent i).S (p i)
      ((h.limitRow Y hent i).T - 1 / 2) := by
  have hT : (h.limitRow Y hent i).T - 1 / 2 = (z i).time := add_sub_cancel_right _ _
  rw [hT]
  refine (h.radius i).trans ?_
  unfold curvatureRadius
  refine parabolicBoundRadius_anti_domain_csc ?_ _ _
  intro s hs
  exact (X i).domain.regular_subset (h.slab i hs)

/-- **Potential floor at the centre.** The kernel potential of the pole `(pᵢ, zᵢ + 1/2)` at
`(pᵢ, zᵢ)` is at most `n² (4/3)² / 6` (diagonal Harnack bound for the regular-slab kernel). -/
theorem limitRow_centre_potential (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) :
    kernelPotential (h.limitRow Y hent i).S.base.metric (h.limitRow Y hent i).K
      ((h.limitRow Y hent i).T - 1 / 2) (h.limitRow Y hent i).T (h.limitRow Y hent i).p (p i) ≤
      centreScalarConstant E * (1 / 2) / 3 := by
  have hS : IsSolutionOn (X i).data.S := (X i).data.isSolution
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric
      (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular (h.slab i)
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric
      (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) (h.poleSource i).kernel :=
    (h.poleSource i).isKernel
  have hflow : Ioo (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) ⊆
      (X i).domain.regular := Ioo_subset_Icc_self.trans (h.slab i)
  have hEnt := hK.weightedTerminalEntropyLaw hg
  have hdiag := hK.diagonalBoundaryLaw hg
  have haz := h.start_add i
  have hT : (z i).time + 1 / 2 ∈ Ioc (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) :=
    ⟨h.start_lt i, le_rfl⟩
  have hτ : (1 / 2 : ℝ) ∈ Ioc 0 ((z i).time + 1 / 2 - splittingStart (z i).time (δ i) 1) :=
    ⟨by norm_num, by linarith⟩
  have hdg := (terminalDensity_diagonal_lower (X i).data.S hS hflow hg hK hEnt hdiag hT hτ
    (p i) (centreScalarConstant E) (h.centre_scalar_le i)).1
  have hpos := terminalDensity_pos hK le_rfl hτ (p i) (p i)
  unfold terminalPotential at hdg
  rw [perelmanPotential_eq_csc (τ := 1 / 2) _ (by norm_num) _ _ hpos] at hdg
  unfold kernelPotential
  rw [sub_sub_cancel]
  exact hdg

/-- **The floors at age `1/2`.** One `ρ > 0` gives `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at every centre. -/
theorem limitRow_centre_floor (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, (h.limitRow Y hent i).RegularScaleFloor' (1 / 2) ρ (p i) := by
  have hC := centreScalarConstant_nonneg (E := E)
  refine ⟨(centreScalarConstant E + 1)⁻¹, inv_pos.mpr (by linarith), fun i => ⟨?_, ?_⟩⟩
  · have hρ1 : (centreScalarConstant E + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (ENNReal.ofReal_le_ofReal hρ1).trans (h.limitRow_centre_radius Y hent i)
  · refine (h.limitRow_centre_potential Y hent i).trans ?_
    rw [inv_inv]
    linarith

end CentredPastRows

/-- **Child 1 of the Claim, proved** (Bamler III lines 7111, 7115–7119): along every `𝔽`-limit
of the centred limit rows the centres `(pᵢ, zᵢ)` subconverge within `C` to a point of the limit
at shifted time `-1/2`. -/
theorem centredLimitCentreSubconverge : CentredLimitCentreSubconvergeStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim
  obtain ⟨ρ, hρ, hfl⟩ := h.limitRow_centre_floor Y hent
  obtain ⟨κ, hκ, xinf, xs, hxs, hc⟩ := limitRowRegularScaleSubconverge' (E := E) Y
    (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ R C hlim (1 / 2)
    (by norm_num) ρ hρ id strictMono_id (fun _ => 1 / 2) tendsto_const_nhds
    (fun k => p (φ k)) (fun k => hfl (φ k))
  exact ⟨κ, hκ, xinf, xs, fun n => ⟨(hxs n).1.trans (by norm_num), (hxs n).2⟩, hc⟩

end RicciFlow.Bamler.Structure
