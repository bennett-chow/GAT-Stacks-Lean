/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMetricSource
import OriginalDiscJetPairSources

/-! # The physical Kähler equation in fixed principal directions -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

local notation "MetricB" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "FrameB" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- A vector-valued equation for the pullback metric itself,
on the entire open product of regular clocks and chart target. -/
def nativeDiscMetricEquationContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → (∀ t ∈ D.regular, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
  ∀ x : M,
    let c := chartAt E x
    let b := Tensor.Coordinates.chartModelBasis E
    let G := fun r => pullbackMetricCoefficients (S.family.metric r) c.symm
    ContDiffOn ℝ ∞ (Function.uncurry G) (D.regular ×ˢ c.target) ∧
    ∀ t ∈ D.regular, ∀ z ∈ c.target,
      (G t z).IsInvertible ∧ (∀ i v, G t z v (nativeDiscDual b i (G t z)) = b.repr v i) ∧
      (∃ e : FrameB, Matrix.of (fun i j => G t z (e i) (e j)) = 1) ∧
      HasDerivAt (fun r => G r z)
        ((∑ i, fderiv ℝ (fderiv ℝ (G t)) z (b i) (nativeDiscDual b i (G t z))) +
          nativeDiscMetricSource b (G t z, fderiv ℝ (G t) z)) t

open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private clock_metric_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSolution
open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection

omit [FiniteDimensional ℂ E] in
private theorem metric_second (Q : E → MetricB) (z a v w : E) (h : ContDiffAt ℝ ∞ Q z) :
    fderiv ℝ (fderiv ℝ (fun p => Q p v w)) z a a =
      fderiv ℝ (fderiv ℝ Q) z a a v w := by
  have h₁ := (h.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have h₂ := ((h.clm_apply (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := w)))
  have hd := (h₂.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have he : (fun p => fderiv ℝ (fun x => Q x v w) p a) =ᶠ[𝓝 z]
      fun p => fderiv ℝ Q p a v w := by
    filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp)] with p hp
    exact metric_derivative Q p hp.differentiableAt_one a v w
  have da := hasFDerivAt_const (𝕜 := ℝ) a z
  have hu := congrArg (fun l => l a) ((hd.hasFDerivAt.clm_apply da).fderiv.symm.trans
    he.fderiv_eq)
  rw [metric_derivative (fun p => fderiv ℝ Q p a) z
    (h₁.hasFDerivAt.clm_apply da).differentiableAt a v w,
    (h₁.hasFDerivAt.clm_apply da).fderiv] at hu
  simpa using hu

private theorem metric_rate (Q : E → MetricB) (V : Set E) (h : nativePositiveChart V Q)
    (z : E) (hz : z ∈ V) (b e : FrameB) (he : Matrix.of (fun i j => Q z (e i) (e j)) = 1)
    (L : E → ℝ) (v w : E)
    (ht : nativeMetricTrace e z (fun p => Q p v w) = nativeKahlerForcing L v w z -
      2 * ∑ i, Q z (nativeKahlerGamma Q z v (e i)) (nativeKahlerGamma Q z w (e i))) :
    -(nativeKahlerForcing L v w z) =
      ((∑ i, fderiv ℝ (fderiv ℝ Q) z (b i) (nativeDiscDual b i (Q z))) +
        nativeDiscMetricSource b (Q z, fderiv ℝ Q z)) v w := by
  obtain ⟨_, hdual, hsrc⟩ := (native_disc_metric_source b).2.2.2 V Q h z hz
  have htr := native_disc_principal_trace b e (Q z) _ he hdual (fderiv ℝ (fderiv ℝ Q) z)
  rw [htr]
  simp only [_root_.add_apply, _root_.sum_apply, hsrc e he v w]
  unfold nativeMetricTrace at ht
  simp only [metric_second Q z _ v w (h.2 z hz).1] at ht
  linarith only [ht]

omit [FiniteDimensional ℂ E] in
private theorem metric_time (G : ℝ → E → MetricB) (t : ℝ) (z : E)
    (hsm : ContDiffAt ℝ ∞ (fun r => G r z) t) (R : MetricB)
    (h : ∀ v w : E, HasDerivAt (fun r => G r z v w) (R v w) t) :
    HasDerivAt (fun r => G r z) R t := by
  have hd := (hsm.differentiableAt (by simp)).hasDerivAt
  apply hd.congr_deriv
  ext v w
  have hv := (hd.clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t w)
  simpa using hv.unique (h v w)

set_option maxHeartbeats 800000 in
-- Comparing the physical and fundamental form germs involves both chart bundles.
omit [SigmaCompactSpace M] in
/-- Work with the true pullback on the chart target. The
twisted fundamental form is used only through equality of germs. -/
theorem native_disc_metric_equation {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscMetricEquationContract S := by
  intro hS hg x c b G
  have hs : ContDiffOn ℝ ∞ (Function.uncurry G) (D.regular ×ˢ c.target) :=
    contDiffOn_clm_apply.mpr fun v =>
      contDiffOn_clm_apply.mpr fun w => native_disc_joint_chart S hS x v w
  refine ⟨hs, ?_⟩
  intro t ht z hz
  let g := S.family.metric t
  have hp : ∀ y, PosAt (canonicalFundamentalForm g) y := by
    intro y v hv
    rw [← clock_metric_pair g (hg t ht)]
    exact g.pos y v hv
  have ho := (hermitian_reference g (hg t ht).1).1
  obtain ⟨Q, hQ, hpos, htrace⟩ := native_chart_equation _ ho hp (hg t ht).2 x
  obtain ⟨e, he⟩ := (native_chart_trace _ ho hp (hg t ht).2 x Q hQ).1 z hz
  obtain ⟨P, hP, heq, _⟩ := native_disc_physical_rates S hS hg x
  have hQP : Q = P t := by
    funext p
    ext v w
    exact (hQ p v w).trans (hP t p v w).symm
  have hloc : Q =ᶠ[𝓝 z] G t := by
    filter_upwards [c.open_target.mem_nhds hz] with y hy
    rw [hQP]
    exact heq t ht y hy
  have hb := hloc.eq_of_nhds
  obtain ⟨hi, hdual, _⟩ := (native_disc_metric_source b).2.2.2 _ Q hpos z hz
  rw [← hb]
  refine ⟨hi, hdual, ⟨e, he⟩, ?_⟩
  have hsm : ContDiffAt ℝ ∞ (fun r => G r z) t := by
    have hu : ContDiffAt ℝ ∞ (Function.uncurry G) (t, z) :=
      hs.contDiffAt (prod_mem_nhds (D.regular_isOpen.mem_nhds ht) (c.open_target.mem_nhds hz))
    exact hu.comp t (contDiffAt_id.prodMk contDiffAt_const)
  apply metric_time G t z hsm
  intro v w
  have he' : Matrix.of (fun i j => DifferentialForm.chartPullback c
      (canonicalFundamentalForm g) z ![e i, Complex.I • e j]) = 1 := by
    simpa only [hQ] using he
  let L := fun y => Real.log (Real.sqrt (Matrix.of (fun i j =>
    DifferentialForm.chartPullback c (canonicalFundamentalForm g) y
      ![b i, Complex.I • b j])).det)
  let l := fun y => Real.log (Real.sqrt (Matrix.of (fun i j => G t y (b i) (b j))).det)
  have hl : L =ᶠ[𝓝 z] l := by
    filter_upwards [hloc] with y hy
    unfold L l
    rw [← hy]
    simp only [hQ, c]
  have h₁ : nativeKahlerForcing L v w z = nativeKahlerForcing l v w z := by
    unfold nativeKahlerForcing
    rw [(hl.fderiv (𝕜 := ℝ)).fderiv_eq]
  have h₂ := htrace z hz b e he' v w
  have htime : HasDerivAt (fun r => G r z v w) (-(nativeKahlerForcing l v w z)) t :=
    (native_disc_chart_law S hS t ht (hg t ht) x).2 z hz v w
  apply htime.congr_deriv
  rw [← h₁, ← hloc.fderiv_eq, ← (hloc.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact metric_rate Q _ hpos z hz b e he L v w h₂

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_metric_equation))

end DifferentialGeometry.PDE.RicciFlow
end
