import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionFrame
import RicciFlow.VolumeDichotomy.SignedAmbientReaction
import RicciFlow.VolumeDichotomy.SignedNormalDrift

/-! The projected three-plane evolution on the original scalar band, including
construction of smooth horizontal representatives of every principal frame. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
private theorem abs_neg_sub_le (P Q R : ℝ) : |-P-R| ≤ |P-Q|+|-Q-R| := by
  calc
    _ = |-(P-Q)+(-Q-R)| := by congr 1; ring
    _ ≤ _ := by simpa only [abs_neg] using abs_add_le (-(P-Q)) (-Q-R)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual diagonal entries of the induced curvature drift Laplacian in
a principal horizontal frame have the three-dimensional sectional reaction,
up to O((1+f)^(-1/2)). The projected connection commutator is derived by
proved synchronous tensor Leibniz identities and smooth normal germ transfer. -/
theorem original_projected_horizontal_evolution_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hPDE : AmbientSolitonCurvatureEquation g f) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
      b 0 = potentialUnitNormal g f x → ∀ μ : Fin 3 → ℝ,
      pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ →
      ∃ G : PotentialSynchronousFrameAt g f x (fun i => b i.succ), ∀ t : Fin 3,
        let (i,j) := horizontalHodgePair t
        |-(inducedTensorDriftLaplacian g f (potentialUnitNormal g f) (metricRm04 g)
          (signedDifferentiationFrame g hdim x)
          ![G.horizontal i,G.horizontal j,G.horizontal j,G.horizontal i] x) -
          (2*(μ t^2 + μ i*μ j) - μ t)| ≤ C*signedBandError (f x) := by
  obtain ⟨F0,K0,hF0,hK0,h0⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F1,K1,_,hK1,h1⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 1
  obtain ⟨FD,CD,_,hCD,hD⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨FL,CL,_,hCL,hL⟩ := original_normal_drift_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨FR,CR,_,hCR,hR⟩ := original_ambient_horizontal_reaction_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hPDE
  let F := max F0 (max F1 (max FD (max FL FR)))
  let A := 4*CL*K0+64*CD^2*K0
  let B := 32*CD*K1
  let C := A+B+CR
  refine ⟨F,C,hF0.trans (le_max_left _ _),by dsimp [C,A,B]; positivity,?_⟩
  intro x hx hs b hON hν μ hdiag
  have hx0 : F0 ≤ f x := (le_max_left _ _).trans hx
  have ht1 : max F1 (max FD (max FL FR)) ≤ f x := (le_max_right _ _).trans hx
  have hx1 : F1 ≤ f x := (le_max_left _ _).trans ht1
  have htD : max FD (max FL FR) ≤ f x := (le_max_right _ _).trans ht1
  have hxD : FD ≤ f x := (le_max_left _ _).trans htD
  have htL : max FL FR ≤ f x := (le_max_right _ _).trans htD
  have hxL : FL ≤ f x := (le_max_left _ _).trans htL
  have hxR : FR ≤ f x := (le_max_right _ _).trans htL
  have hp : 0 < normGradSqFun g f x := by have hh := hn.2.2 x; linarith
  obtain ⟨G⟩ := exists_potentialSynchronousFrameAt g f x hp (fun i => b i.succ)
    (fun i => by rw [← hν]; simpa using hON i.succ 0)
    (fun i j => by simpa using hON i.succ j.succ)
  refine ⟨G,?_⟩
  intro t
  let i := (horizontalHodgePair t).1
  let j := (horizontalHodgePair t).2
  let e := signedDifferentiationFrame g hdim x
  have he := signedDifferentiationFrame_orthonormal g hdim x
  have hK : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K0 := by
    have hh := h0 x hx0 hs
    unfold curvDerivNorm curvDerivNormSq at hh
    rw [curvCovDeriv_normSq_eq] at hh
    exact hh
  have hJ : Real.sqrt (normSq0S g x 5
      (totalNabla0SFun 4 (metricCov g) (metricRm04 g) x)) ≤ K1 := by
    have hh := h1 x hx1 hs
    unfold curvDerivNorm curvDerivNormSq at hh
    exact hh
  have hef : 0 ≤ signedBandError (f x) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hef1 : signedBandError (f x) ≤ 1 := by
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith : 0 < 1+f x))).mpr
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+f x by linarith)
  have hef2 : signedBandError (f x)^2 ≤ signedBandError (f x) := by nlinarith
  have hComm := potentialFrame_inducedTensorDriftLaplacian_sub_ambient_abs_le
    g f x hp hdim G (metricRm04 g) e he ![i,j,j,i]
    (show 0 ≤ CL*signedBandError (f x)^2 by positivity)
    (show 0 ≤ CD*signedBandError (f x) by positivity)
    (hL x hxL hs) (fun a => hD x hxD hs (e a x) (by simpa [e] using he a a)) hK hJ
  have hReact := hR x hxR hs b hON hν μ hdiag t
  change |-_ - (2*(μ t^2+μ i*μ j)-μ t)| ≤ _
  have hslots : (fun k : Fin 4 => b (![i,j,j,i] k).succ) =
      ![b i.succ,b j.succ,b j.succ,b i.succ] := by
    ext k; fin_cases k <;> rfl
  have hGslots : (fun k : Fin 4 => G.horizontal (![i,j,j,i] k)) =
      ![G.horizontal i,G.horizontal j,G.horizontal j,G.horizontal i] := by
    ext k; fin_cases k <;> rfl
  rw [hGslots,hslots] at hComm
  calc
    _ ≤ |inducedTensorDriftLaplacian g f (potentialUnitNormal g f) (metricRm04 g) e
        ![G.horizontal i,G.horizontal j,G.horizontal j,G.horizontal i] x -
        weightedRoughLaplacian0S g f (metricRm04 g) x ![b i.succ,b j.succ,b j.succ,b i.succ]| +
        |-(weightedRoughLaplacian0S g f (metricRm04 g) x
          ![b i.succ,b j.succ,b j.succ,b i.succ]) - (2*(μ t^2+μ i*μ j)-μ t)| :=
      abs_neg_sub_le _ _ _
    _ ≤ (4*(CL*signedBandError (f x)^2)*K0 + 32*(CD*signedBandError (f x))*K1 +
        64*(CD*signedBandError (f x))^2*K0) + CR*signedBandError (f x)^2 := by
      exact add_le_add hComm hReact
    _ = (A+CR)*signedBandError (f x)^2+B*signedBandError (f x) := by dsimp [A,B]; ring
    _ ≤ (A+CR)*signedBandError (f x)+B*signedBandError (f x) := by
      gcongr
    _ = C*signedBandError (f x) := by dsimp [C]; ring

end RicciFlow.VolumeDichotomy
