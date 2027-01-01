/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedGapReactionGerm
import RicciFlow.VolumeDichotomy.SignedExteriorSpectrum
import RicciFlow.VolumeDichotomy.SignedScalarReactionBound

/-! # The four exterior signed-eigen reactions in a single geometric frame -/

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

/-- The scalar and spectral reactions use the same principal frame and rotation sum.
At distinct lower eigenvalues the zero-regularization row is intrinsic. Every positive
regularization has a smooth representative equal to the invariant gap near the point. -/
def SignedExteriorEigenSystemAt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) {b : Fin 3 → TangentSpace 𝓘(ℝ, E) x}
    (G : PotentialSynchronousFrameAt g f x b) (μ : Fin 3 → ℝ) (C : ℝ) : Prop :=
  let A := horizontalHodgeSectionalMatrix g G.horizontal
  let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
    (mvfderiv 𝓘(ℝ, E) (fun y => A y j 0) x (signedDifferentiationFrame g hdim x i x))^2 / (μ 0-μ j)
  let c := fun y => regularizedLowerBlockGap 0 (A y)
  let ef := signedBandError (f x)
  SignedTopTraceRowsAt g f hdim x G μ (C*ef) ∧
    |calibrationOperator g f (halfScalarWeight g) x -
      (-2*μ 0*(μ 1+μ 2)-((μ 1+μ 2)^2-(μ 2-μ 1)^2)/2)| ≤ C*ef ∧
    (μ 1 < μ 2 → (1-metricScalarAt g x)*c x-signedScalarDriftAt g f c x ≤
      -4*μ 0*c x+2*K+C*ef) ∧
    ∀ ε : ℝ, 0 < ε → ∃ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (v : M → ℝ) =ᶠ[𝓝 x] (fun y => regularizedLowerBlockGap ε (A y)) ∧
      calibrationOperator g f v x ≤ -4*μ 0*v x+2*K+C*(ef+ε)

/-- Equation (signed-eigen) with one exterior threshold and error constant.
The same constants work for every point in the scalar band close to the positive
rank-one spectra and every positive lower-gap regularization. -/
theorem original_signed_eigen_system_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) (hPDE : AmbientSolitonCurvatureEquation g f) :
    ∃ F C a δ : ℝ, 11 ≤ F ∧ 0 < C ∧ 0 < a ∧ 0 < δ ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ)
        (G : PotentialSynchronousFrameAt g f x (fun i => b i.succ)),
        b 0 = potentialUnitNormal g f x ∧ (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ a ≤ μ 0 ∧ (∀ i, |μ i| ≤ C) ∧
        |metricScalarAt g x-2*(μ 0+(μ 1+μ 2))| ≤ C*signedBandError (f x) ∧
        (|μ 1| < δ → |μ 2| < δ → a/2 < μ 0-μ 1 ∧ a/2 < μ 0-μ 2 ∧
          SignedExteriorEigenSystemAt g f hdim x G μ C) := by
  obtain ⟨F,a,δ,J,T,D,hF,ha,hδ,hJ,hT,hD,hdata⟩ :=
    exists_exterior_principal_reaction_data_of_zero_avr hn hdim hzero κ hcompare hreg hexclude hPDE
  obtain ⟨Fs,S,hFs,hSc,hscalar⟩ := original_signed_scalar_reaction_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  let C := max (max S T) (max (2*(D+J*T)) (1+4*J))
  have hSC : S ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hTC : T ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 < C := hSc.trans_le hSC
  have hCj : 2*(D+J*T) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCε : 1+4*J ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max F Fs,C,a,δ,hF.trans (le_max_left _ _),hC,ha,hδ,?_⟩
  intro x hx hS
  obtain ⟨b,μ,G,hb,hON,hdiag,hu,hz,haw,hμ,htr,hG,hpatch⟩ := hdata x ((le_max_left _ _).trans hx) hS
  have hef : 0 ≤ signedBandError (f x) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hJC : J ≤ C := by linarith only [hCε,hJ]
  refine ⟨b,μ,G,hb,hON,hdiag,hu,hz,haw,fun i => (hμ i).trans hJC,
    htr.trans (mul_le_mul_of_nonneg_right hTC hef),?_⟩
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
  change 0 ≤ ef at hef
  have hsum : 2*(D*ef+J*(T*ef)) ≤ C*ef := by
    calc
      _ = (2*(D+J*T))*ef := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCj hef
  have hlin : 2*(D*ef)+2*J*(T*ef) ≤ C*ef := by linarith only [hsum]
  obtain ⟨W,B,hW,hw,hb',hwrow,hbrow,hK⟩ := signed_top_and_lower_trace_reactions g f hdim x
    (fun i => b i.succ) G μ hd hgap (ha.trans_le haw) hdom hμ htr hG
  refine ⟨h1',h2',⟨W,B,hW,hw,hb',hwrow.trans ?_,hbrow.trans hsum,hK⟩,?_,?_,?_⟩
  · apply le_trans _ hsum
    change D*ef+J*(T*ef) ≤ _
    nlinarith only [mul_nonneg hD.le hef, mul_nonneg (mul_nonneg hJ.le hT.le) hef]
  · exact (hscalar x ((le_max_right _ _).trans hx) hS b hON hb μ hdiag).trans
      (mul_le_mul_of_nonneg_right hSC hef)
  · intro hlt
    have h := signed_unregularized_lower_gap_reaction g f hdim x (fun i => b i.succ) G μ hd
      hlt (hgap 2 (by decide)) hdom hμ htr hG
    exact h.trans (by dsimp only; linarith only [hlin])
  · intro ε hε
    obtain ⟨v,hv,hq⟩ := exists_regularized_lower_gap_reaction g f hdim x (fun i => b i.succ) G μ
      hd hu (hgap 2 (by decide)) hdom hμ (normalizedGradientRicciSoliton_scalar_nonneg hn x)
      htr hG hε
    refine ⟨v,hv,hq.trans ?_⟩
    have hε' := mul_le_mul_of_nonneg_right hCε hε.le
    linarith only [hlin,hε']

end RicciFlow.VolumeDichotomy
