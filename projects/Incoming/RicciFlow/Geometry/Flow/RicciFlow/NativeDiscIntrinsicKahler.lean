/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLimitMetric

/-! # Recognizing the intrinsic Kähler metric from closed chart identities -/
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

/-- The chart condition implies closedness of the native
fundamental form for the given complex manifold. -/
def nativeDiscIntrinsicKahlerContract (g : SmoothRiemannianMetric II M) : Prop :=
  (∀ x : M, let q := chartAt E x
    nativePositiveChart q.target (pullbackMetricCoefficients g q.symm)) →
  CanonicalKahlerPotential.IsKahler g

open private terminal_center from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLimitMetric

omit [FiniteDimensional ℂ E] in
private theorem terminal_closed (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (α : E → E [⋀^Fin 2]→L[ℝ] ℝ) (hg : nativePositiveChart U G)
    (he : ∀ z ∈ U, ∀ a b, G z a b = α z ![a, Complex.I • b])
    (z : E) (hz : z ∈ U) (hd : DifferentiableAt ℝ α z) :
    extDeriv α z = 0 := by
  have hd' (a b : E) : fderiv ℝ (fun p => G p a b) z =
      fderiv ℝ (fun p => α p ![a, Complex.I • b]) z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hg.1.1.mem_nhds hz] with p hp using he p hp a b
  have h (a b u : E) : extDeriv α z ![a, b, Complex.I • u] = 0 := by
    have h₁ := hg.1.2.2.2.2 z hz a b u
    change fderiv ℝ (fun p => G p b u) z a = fderiv ℝ (fun p => G p a u) z b +
      fderiv ℝ (fun p => G p a (Complex.I • b)) z (Complex.I • u) at h₁
    have h₂ : (fun p => α p ![a, Complex.I • Complex.I • b]) = fun p => -α p ![a, b] := by
      funext p
      simp only [smul_smul, Complex.I_mul_I, neg_one_smul]
      simpa [update_pair_one] using (α p).map_update_smul ![a, b] 1 (-1 : ℝ) b
    rw [hd' b u, hd' a u, hd' a (Complex.I • b), h₂, fderiv_fun_neg] at h₁
    rw [CanonicalKahler.extDeriv_two α z hd]
    simp only [_root_.neg_apply] at h₁
    linarith only [h₁]
  ext v
  have hv : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  have h₃ := h (v 0) (v 1) (-(Complex.I • v 2))
  simp only [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, ← hv] at h₃
  exact h₃

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
/-- Identify the canonical form in each inverse chart and
apply the three-slot calculation. The inverse charts cover M. -/
theorem native_disc_intrinsic_kahler (g : SmoothRiemannianMetric II M) :
    nativeDiscIntrinsicKahlerContract g := by
  intro h
  have hi (x : M) (v w : TangentSpace II x) :
      g.inner x (canonicalRealTangentJ x v) (canonicalRealTangentJ x w) = g.inner x v w := by
    have hj (u : E) : (canonicalRealTangentJ (E := E) x u : E) = Complex.I • u :=
      FCapacityNineConsumers.canonicalRealTangentJ_eq_smul x u
    rw [terminal_center g x, terminal_center g x v w]
    erw [hj v, hj w]
    exact (h x).1.2.2.2.1 _ ((chartAt E x).map_source (mem_chart_source E x)) v w
  refine ⟨hi, ?_⟩
  apply ContMDiffSection.ext
  intro x
  let c := chartAt E x
  let α₀ := canonicalFundamentalForm g
  let α := DifferentialForm.chartPullback c α₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hr := ComplexManifold.maximalAtlas_real hc
  have he := contMDiffOn_of_mem_maximalAtlas hr
  have hs := contMDiffOn_symm_of_mem_maximalAtlas hr
  have hx : x ∈ c.source := mem_chart_source E x
  have hz := c.map_source hx
  have htw (z) (hz' : z ∈ c.target) (a b : E) :
      pullbackMetricCoefficients g c.symm z a b = α z ![a, Complex.I • b] := by
    let m := mfderiv II II c.symm z
    have hj : canonicalRealTangentJ (c.symm z) (m b) = m (Complex.I • b) :=
      canonicalJ_mfderiv_symm hc hz' b
    have hpair : α z ![a, Complex.I • b] = α₀ (c.symm z) ![m a, m (Complex.I • b)] := by
      change α₀ (c.symm z) (fun i => m (![a, Complex.I • b] i)) = _
      apply congrArg (α₀ (c.symm z))
      funext i
      fin_cases i <;> rfl
    rw [hpair, ← hj, canonicalFundamentalForm_apply g hi, hi]
    rfl
  have hd := ((DifferentialForm.contDiffOn_chartPullback c hs α₀).contDiffAt
    (c.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hh := terminal_closed c.target _ α (h x) htw (c x) hz hd
  rw [DifferentialForm.eq_chartPullback_compContinuousLinearMap c he hs
    (DifferentialForm.exteriorDerivative α₀) hx,
    DifferentialForm.chartPullback_exteriorDerivative c he hs α₀ hz, hh]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
