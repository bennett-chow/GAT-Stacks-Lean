/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedOrderedFrame
import RicciFlow.VolumeDichotomy.SignedUniformTopDomain
import RicciFlow.VolumeDichotomy.SignedEigenReactionRows
import RicciFlow.VolumeDichotomy.SignedMovingThreePlane

/-! # Uniform genuine eigenvalue reactions on the exterior simple-top band -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both actual signed reactions at one point with the same horizontal gauge,
rotation sum, pointwise error allowance and germ representatives. -/
def SignedTopTraceRowsAt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) {v : Fin 3 → TangentSpace 𝓘(ℝ, E) x}
    (G : PotentialSynchronousFrameAt g f x v) (μ : Fin 3 → ℝ) (err : ℝ) : Prop :=
  let A := horizontalHodgeSectionalMatrix g G.horizontal
  let w := fun y => Matrix.trace (A y * topLineProjection (A y))
  let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
    (mvfderiv 𝓘(ℝ, E) (fun y => A y j 0) x (signedDifferentiationFrame g hdim x i x))^2 / (μ 0-μ j)
  let b := μ 1+μ 2
  let c := μ 2-μ 1
  ∃ W B : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ y, 0 < W y) ∧ (W : M → ℝ) =ᶠ[𝓝 x] w ∧
    (B : M → ℝ) =ᶠ[𝓝 x] (fun y => (A y).trace-w y) ∧
    |calibrationOperator g f W x - ((b^2-c^2)/2-2*μ 0*b-2*K)| ≤ err ∧
    |calibrationOperator g f B x - (-b^2+c^2+2*K)| ≤ err ∧ 0 ≤ K

/-- One ordered potential-synchronous frame realizes the diagonal reaction, trace defect
and spectrum bounds. All constants precede the point and the regularization. -/
theorem exists_exterior_principal_reaction_data_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) (hPDE : AmbientSolitonCurvatureEquation g f) :
    ∃ F a δ J T D : ℝ, 11 ≤ F ∧ 0 < a ∧ 0 < δ ∧ 0 < J ∧ 0 < T ∧ 0 < D ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ)
        (G : PotentialSynchronousFrameAt g f x (fun i => b i.succ)),
        b 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ a ≤ μ 0 ∧ (∀ j, |μ j| ≤ J) ∧
        |metricScalarAt g x-2*(μ 0+(μ 1+μ 2))| ≤ T*signedBandError (f x) ∧
        (∀ k : Fin 3, let (i,j) := horizontalHodgePair k
          |-(inducedTensorDriftLaplacian g f (potentialUnitNormal g f) (metricRm04 g)
            (signedDifferentiationFrame g hdim x)
            ![G.horizontal i,G.horizontal j,G.horizontal j,G.horizontal i] x) -
            (2*(μ k^2+μ i*μ j)-μ k)| ≤ D*signedBandError (f x)) ∧
        (|μ 1| < δ → |μ 2| < δ → a/2 < μ 0-μ 1 ∧ a/2 < μ 0-μ 2 ∧
          horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain) := by
  obtain ⟨m, hm, hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ hcompare
    hreg hexclude
  obtain ⟨Fo, ho, hord⟩ := ordered_horizontal_top_floor_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude hm hfloor
  obtain ⟨Fr, J, _, hJ, hrm⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude 0
  obtain ⟨Ft, Ct, _, hCt, ht⟩ := original_signed_projection_trace_bound_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude
  obtain ⟨Fe, Ce, _, hCe, he⟩ := original_projected_horizontal_evolution_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude hPDE
  let a := m/7
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨δ, hδ, hpatch⟩ := exists_uniform_principal_top_patch (W := J) ha
  refine ⟨max (max Fo Fr) (max Ft Fe), a, δ, J, 2*Ct, Ce, ?_, ha, hδ, hJ, by positivity, hCe, ?_⟩
  · exact ho.trans ((le_max_left _ _).trans (le_max_left _ _))
  intro x hx hS
  obtain ⟨b, μ, hb, hON, hdiag, hu, hz, haw⟩ := hord x
    ((le_max_left _ _).trans ((le_max_left _ _).trans hx)) hS
  obtain ⟨G, hG⟩ := he x ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) hS b
    hON hb μ hdiag
  have hμ (i : Fin 3) : |μ i| ≤ J := by
    have hij := congrArg (fun U : Matrix (Fin 3) (Fin 3) ℝ => U i i) hdiag
    simp only [Matrix.diagonal_apply_eq] at hij
    rw [← hij]
    have hR := hrm x ((le_max_right _ _).trans ((le_max_left _ _).trans hx)) hS
    unfold curvDerivNorm curvDerivNormSq at hR
    rw [curvCovDeriv_normSq_eq] at hR
    apply (metricRm04_unit_component_abs_le g x _ ?_).trans hR
    intro j
    have unit (q : Fin 4) : g.inner x (b q) (b q) = 1 := by simpa using hON q q
    fin_cases j <;> apply unit
  have hd : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ := by
    change pointwiseHorizontalHodgeMatrix g x (fun i => G.horizontal i x) = _
    simpa only [G.horizontal_center] using hdiag
  have htr := ht x ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) hS b hON hb
  rw [hdiag, Matrix.trace_diagonal, Fin.sum_univ_three] at htr
  let ef := signedBandError (f x)
  have htr' : |metricScalarAt g x - 2*(μ 0+(μ 1+μ 2))| ≤ 2*Ct*ef := by
    rw [show metricScalarAt g x - 2*(μ 0+(μ 1+μ 2)) =
      2*(metricScalarAt g x/2-(μ 0+μ 1+μ 2)) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    change _ ≤ 2*Ct*signedBandError (f x)
    linarith only [htr]
  refine ⟨b,μ,G,hb,hON,hdiag,hu,hz,haw,hμ,htr',hG,?_⟩
  intro h1 h2
  have hlist : (![μ 0, μ 1, μ 2] : Fin 3 → ℝ) = μ := by funext i; fin_cases i <;> rfl
  obtain ⟨hdom, h1', h2'⟩ := hpatch (μ 0) ⟨haw,(le_abs_self _).trans (hμ 0)⟩ _ _ h1 h2
  exact ⟨h1',h2',by rw [hd]; simpa only [hlist] using hdom⟩

/-- One exterior threshold and one fixed neighborhood of the positive rank-one
locus suffice for both signed rows. The analytic radius inputs and the ambient
curvature soliton equation are the exact inputs already used by the projected
equation. Ordered principal axes, the positive floor, and the scalar and
projected error bounds are produced internally. -/
theorem original_signed_top_trace_rows_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) (hPDE : AmbientSolitonCurvatureEquation g f) :
    ∃ F C δ a : ℝ, 11 ≤ F ∧ 0 < C ∧ 0 < δ ∧ 0 < a ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ)
        (G : PotentialSynchronousFrameAt g f x (fun i => b i.succ)),
        b 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ a ≤ μ 0 ∧
        (|μ 1| < δ → |μ 2| < δ → a/2 < μ 0-μ 1 ∧ a/2 < μ 0-μ 2 ∧
          SignedTopTraceRowsAt g f hdim x G μ (C*signedBandError (f x))) := by
  obtain ⟨F,a,δ,J,T,D,hF,ha,hδ,hJ,hT,hD,hdata⟩ :=
    exists_exterior_principal_reaction_data_of_zero_avr hn hdim hzero κ hcompare hreg hexclude hPDE
  refine ⟨F,2*(D+J*T),δ,a,hF,by positivity,hδ,ha,?_⟩
  intro x hx hS
  obtain ⟨b,μ,G,hb,hON,hdiag,hu,hz,haw,hμ,htr,hG,hpatch⟩ := hdata x hx hS
  refine ⟨b,μ,G,hb,hON,hdiag,hu,hz,haw,?_⟩
  intro h1 h2
  obtain ⟨h1',h2',hdom⟩ := hpatch h1 h2
  have hd : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ := by
    change pointwiseHorizontalHodgeMatrix g x (fun i => G.horizontal i x) = _
    simpa only [G.horizontal_center] using hdiag
  have hgap (j : Fin 3) (hj : j ≠ 0) : μ j < μ 0 := by
    fin_cases j
    · exact (hj rfl).elim
    · change μ 1 < μ 0
      linarith only [ha,h1']
    · change μ 2 < μ 0
      linarith only [ha,h2']
  let ef := signedBandError (f x)
  obtain ⟨W,B,hW,hw,hb',hwrow,hbrow,hK⟩ := signed_top_and_lower_trace_reactions g f hdim x
    (fun i => b i.succ) G μ hd hgap (ha.trans_le haw) hdom hμ htr hG
  refine ⟨h1', h2', W, B, hW, hw, hb', hwrow.trans ?_, hbrow.trans ?_, hK⟩
  · have hef : 0 ≤ ef := inv_nonneg.mpr (Real.sqrt_nonneg _)
    change D*ef+J*(T*ef) ≤ 2*(D+J*T)*ef
    nlinarith [mul_nonneg hD.le hef, mul_nonneg (mul_nonneg hJ.le hT.le) hef]
  · change 2*(D*ef+J*(T*ef)) ≤ 2*(D+J*T)*ef
    exact le_of_eq (by ring)

end RicciFlow.VolumeDichotomy
