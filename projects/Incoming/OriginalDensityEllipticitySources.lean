/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityEllipticity
import OriginalRelativeRicciSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Ellipticity from the original Poisson chart inputs -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation
variable [CompactSpace M] [ConnectedSpace M]

open ComplexManifold
variable [T2Space M]

/-- The zeroth order part of the metric estimates in
nativePoissonBallEstimates. No curvature or oscillation premise. -/
def nativeBallMetricContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 →
    ∀ {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let p := fun i => (c i).symm
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    ∀ β S : ℝ, 0 < β → 0 < S →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : C^∞⟮II, M; ℝ⟯),
      let Ω := θ + manifoldDdc JJ u u.contMDiff
      IsReal11 Ω → (∀ y, PosAt Ω y) →
      let G := volumeRatio Ω h
      (∀ y, β ≤ G y) → nativeCoverJets U (fun i => (p i : E → M)) G S →
      (∀ y z, u y - u z ≤ C) ∧ ∀ (y : M) (v : TangentSpace II y),
        θ y ![v, JJ y v] ≤ C * Ω y ![v, JJ y v] ∧
        Ω y ![v, JJ y v] ≤ C * θ y ![v, JJ y v]

open IsManifold
open private jet_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private jet_plus from RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] in
private theorem density_unit (x : M) (U : Set E) (f : C^∞⟮II, M; ℝ⟯) (D : ℝ)
    (h : nativeJetBound U D 3 (fun z => f ((chartAt E x).symm z)))
    (z : E) (hz : z ∈ U) (ht : z ∈ (chartAt E x).target)
    (v : E) (hv : ‖v‖ = 1) :
    |DifferentialForm.chartPullback (chartAt E x) (manifoldDdc JJ f f.contMDiff)
      z ![v, Complex.I • v]| ≤ D := by
  let u := fun b => f ((chartAt E x).symm b)
  obtain ⟨hu, htrace⟩ := native_chart_ddc x f z ht
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hb (w : E) (hw : ‖w‖ = 1) :
      |fderiv ℝ (fderiv ℝ u) z w w| ≤ D := by
    have ha : ‖fderiv ℝ (fun b => fderiv ℝ u b w) z w‖ ≤ D :=
      (jet_zero ((h.2 w hw.le).2 w hw.le)).2.1 z hz
    rw [fderiv_clm_apply hd (differentiableAt_const w)] at ha
    simpa [Real.norm_eq_abs] using ha
  rw [htrace, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (abs_add_le _ _).trans
  exact (add_le_add (hb v hv) (hb (Complex.I • v) (by simp [norm_smul, hv]))).trans
    (by linarith)

omit [ConnectedSpace M] in
private theorem density_log_smooth (θ h : DifferentialForm II M 2)
    (ht : IsReal11 θ) (htp : ∀ y, PosAt θ y) (hh : IsReal11 h) (hhp : ∀ y, PosAt h y) :
    ContMDiff II 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (volumeRatio θ h y)) := by
  let q := metricOfPositiveReal11Form JJ h canonicalRealTangentJ_sq hh hhp
  let g := metricOfPositiveReal11Form JJ θ canonicalRealTangentJ_sq ht htp
  have he : riemannianVolumeDensity q g = volumeRatio θ h := funext
    (MixedTrace.gram_compatibility E M θ h h ht hh hh htp hhp).2.1
  have hc : ContMDiff II 𝓘(ℝ, ℝ) ∞ (volumeRatio θ h) :=
    he ▸ riemannianVolumeDensity_contMDiff q g
  intro y
  exact (Real.contDiffAt_log.mpr (volumeRatio_pos ht (htp y) hh (hhp y)).ne').contMDiffAt.comp
    y (hc y)

variable [Nontrivial E]

/-- At a fixed thickening, the current density floor and upper jet
bound already suffice for potential oscillation and metric order. -/
theorem native_density_ellipticity : nativeBallMetricContract (E := E) (M := M) := by
  intro h θ hh hhp ht htp hc N x r c U p hr hcov β S hβ hS
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hu (i) : IsOpen (U i) := Metric.isOpen_ball
  have hk (i) : IsCompact (closure (U i)) :=
    (isCompact_closedBall _ (r i)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hs (i) : closure (U i) ⊆ (c i).target :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (show r i ≤ 3 * r i by linarith [(hr i).1])).trans
        (hr i).2)
  obtain ⟨B, hb, horder⟩ := native_chart_order θ htp x U hk hs hcov
  let a := fun y => -Real.log (volumeRatio θ h y)
  have ha : ContMDiff II 𝓘(ℝ, ℝ) ∞ a := (density_log_smooth θ h ht htp hh hhp).neg
  have hf (i) (z) (hz : z ∈ closure (U i)) : ContDiffAt ℝ ∞ (fun b => a (p i b)) z := by
    have hi : c i ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas (x i)
    exact contMDiffAt_iff_contDiffAt.mp
      (ha.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas hi (hs i hz)))
  obtain ⟨L, hl, hj⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (native_compact_jets 3 U (fun i z => a (p i z)) hu hk hf)).exists
  obtain ⟨R, hR, hlog⟩ := native_jet_composition E ℝ 3 (Icc β S) Real.log S isCompact_Icc
    (fun _ hz => Real.contDiffAt_log.mpr (hβ.trans_le hz.1).ne') hS.le
  obtain ⟨C, hC, hmetric⟩ := native_log_ellipticity h θ hh hhp ht htp hc
    (B * (R + L)) S (by positivity) hS.le
  refine ⟨C, hC, ?_⟩
  intro u Ω ho hop G hfloor hjet
  have hupper (y : M) : G y ≤ S := by
    obtain ⟨i, z, hz, rfl⟩ := hcov y
    have he : ‖G (p i z)‖ ≤ S := (jet_zero (hjet i)).2.1 z hz
    rw [Real.norm_eq_abs] at he
    exact (le_abs_self _).trans he
  let f : C^∞⟮II, M; ℝ⟯ := ⟨fun y => Real.log (G y) + a y,
    (density_log_smooth Ω h ho hop hh hhp).add ha⟩
  refine hmetric u ho hop hupper f (fun _ => (sub_eq_add_neg _ _).symm) ?_
  apply horder _ _ (add_nonneg hR hl)
  intro i z hz v hv
  have hh' := hlog (U i) (hu i) (fun b => G (p i b))
    (fun _ _ => ⟨hfloor _, hupper _⟩) (hjet i)
  exact density_unit (x i) (U i) f _ (jet_plus (hu i) hh' (hj i)) z hz
    (hs i (subset_closure hz)) v hv

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_density_ellipticity))

end DifferentialGeometry.PDE.RicciFlow
end
