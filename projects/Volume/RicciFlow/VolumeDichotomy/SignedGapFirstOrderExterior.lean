/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderLocal
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

/-! # Uniform actual exterior-band first derivatives of every gap regularization -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory ProbabilityTheory Matrix DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In the actual potential-synchronous gauge, the derivative estimate is
controlled by the original Rm jets and the genuine potential-normal derivative. -/
theorem potentialSynchronous_hodge_derivative_bound
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (hregular : 0 < normGradSqFun g f x) (V : TangentSpace I x)
    (hV : g.inner x V V = 1) (i j : Fin 3) :
    |mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y i j) x V| ≤
      curvDerivNorm 1 g x + 4 * curvDerivNorm 0 g x *
        tangentMetricNorm g x (metricCov g (potentialUnitNormal g f) x V) := by
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x V
  have hnorm : tangentMetricNorm g x (X x) ≤ 1 := by
    rw [hX]
    simp [tangentMetricNorm, hV]
  have hh := horizontalHodgeSectionalMatrix_derivative_bound g X G.normal G.horizontal x
    (G.orthonormal_on x G.center_mem) (G.synchronous_along X) hnorm i j
  rw [hX, G.normal_covDerivative hregular] at hh
  exact hh

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same original-band constant bounds every actual curvature coefficient
in every potential-synchronous principal gauge and every original unit direction. -/
theorem original_synchronous_hodge_first_derivative_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (b : Fin 3 → TangentSpace 𝓘(ℝ, E) x)
        (G : PotentialSynchronousFrameAt g f x b) (V : TangentSpace 𝓘(ℝ, E) x),
      g.inner x V V = 1 → ∀ i j : Fin 3,
      |mvfderiv 𝓘(ℝ, E)
        (fun y => horizontalHodgeSectionalMatrix g G.horizontal y i j) x V| ≤ C := by
  obtain ⟨F0,K0,hF0,hK0,h0⟩ :=
    original_curvature_jet_bound_on_scalar_band_of_zero_avr hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F1,K1,_,hK1,h1⟩ :=
    original_curvature_jet_bound_on_scalar_band_of_zero_avr hn hdim hzero κ hcompare hreg hexclude 1
  obtain ⟨FN,B,_,hB,hN⟩ :=
    original_normal_derivative_bound_on_scalar_band_of_zero_avr hn hdim hzero κ
      hcompare hreg hexclude
  refine ⟨max F0 (max F1 FN),K1+4*K0*B,hF0.trans (le_max_left _ _),by positivity,?_⟩
  intro x hx hS b G V hV i j
  have hx0 := (le_max_left _ _).trans hx
  have hx1 := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxN := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hfx : 11 ≤ f x := hF0.trans hx0
  have hpotential := hn.2.2 x
  have hp : 0 < normGradSqFun g f x := by linarith
  have hnrm := hN x hxN hS V hV
  change tangentMetricNorm g x (metricCov g (potentialUnitNormal g f) x V) ≤
    B*signedBandError (f x) at hnrm
  have he : 0 ≤ signedBandError (f x) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he1 : signedBandError (f x) ≤ 1 := by
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith : 0 < 1+f x))).mpr
    exact Real.one_le_sqrt.mpr (by linarith)
  have hj0 := h0 x hx0 hS
  have hj1 := h1 x hx1 hS
  have hnn : 0 ≤ tangentMetricNorm g x (metricCov g (potentialUnitNormal g f) x V) :=
    Real.sqrt_nonneg _
  have hprod := mul_le_mul hj0 hnrm hnn hK0.le
  have hscale : K0*(B*signedBandError (f x)) ≤ K0*B := by
    calc
      _ = (K0*B)*signedBandError (f x) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) he1
  have hh := potentialSynchronous_hodge_derivative_bound g f x b G hp V hV i j
  have hsum := add_le_add hj1
    (mul_le_mul_of_nonneg_left (hprod.trans hscale) (by norm_num : (0 : ℝ) ≤ 4))
  nlinarith [hh,hsum]

/-- The actual regularized lower gap has first derivatives bounded uniformly
in the original exterior scalar band, the point, gauge, unit direction and ε>0.
Only the simple-top patch and ordered principal labeling are required. -/
theorem original_regularized_lower_gap_first_derivative_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (b : Fin 3 → TangentSpace 𝓘(ℝ, E) x)
        (G : PotentialSynchronousFrameAt g f x b) (μ : Fin 3 → ℝ),
      horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ →
      μ 1 ≤ μ 2 → μ 2 < μ 0 →
      horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain →
      ∀ ε : ℝ, 0 < ε → ∀ V : TangentSpace 𝓘(ℝ, E) x, g.inner x V V = 1 →
      |mvfderiv 𝓘(ℝ, E) (fun y => regularizedLowerBlockGap ε
        (horizontalHodgeSectionalMatrix g G.horizontal y)) x V| ≤ C := by
  obtain ⟨F,C,hF,hC,hbound⟩ :=
    original_synchronous_hodge_first_derivative_bound_of_zero_avr hn hdim hzero κ
      hcompare hreg hexclude
  refine ⟨F,2*C,hF,by positivity,?_⟩
  intro x hx hS b G μ hdiag h12 h20 hdom ε hε V hV
  have hb := horizontal_regularized_lower_gap_mvfderiv_le_diagonals g G.horizontal x μ
    hdiag h12 h20 hdom hε V
  have h2 := hbound x hx hS b G V hV 2 2
  have h1 := hbound x hx hS b G V hV 1 1
  linarith

end RicciFlow.VolumeDichotomy
