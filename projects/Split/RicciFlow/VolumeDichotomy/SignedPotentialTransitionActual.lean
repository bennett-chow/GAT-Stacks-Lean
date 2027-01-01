/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionCorrection
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionFlux

/-! # The actual inner potential switch and its compact commutator -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact smooth inner cutoff used in signedGlobalCorrection. -/
def signedPotentialCutoff (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (F : ℝ) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  ⟨fun x => Real.smoothTransition (f x - F),
    Real.smoothTransition.contDiff.contMDiff.comp (f.contMDiff.sub contMDiff_const)⟩

omit [SigmaCompactSpace M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
@[simp] theorem signedPotentialCutoff_apply (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (F : ℝ) (x : M) : signedPotentialCutoff f F x = Real.smoothTransition (f x - F) := rfl

omit [SigmaCompactSpace M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem signedPotentialCutoff_constant_germ (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (F : ℝ) (x : M) (hx : x ∉ {y | F ≤ f y ∧ f y ≤ F + 1}) :
    ∃ c : ℝ, (signedPotentialCutoff f F : M → ℝ) =ᶠ[𝓝 x] fun _ => c := by
  by_cases hh : F ≤ f x
  · have ht : F + 1 < f x := lt_of_not_ge (fun h => hx ⟨hh,h⟩)
    refine ⟨1,?_⟩
    filter_upwards [(isOpen_lt continuous_const f.contMDiff.continuous).mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le (by change F + 1 < f y at hy; linarith)
  · have ht : f x < F := lt_of_not_ge hh
    refine ⟨0,?_⟩
    filter_upwards [(isOpen_lt f.contMDiff.continuous continuous_const).mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by change f y < F at hy; linarith)

omit [SigmaCompactSpace M] in
/-- Moving the inner cutoff one unit outward is multiplication by the actual
smooth switch. The earlier cutoff is already one on the new active region. -/
theorem signedGlobalCorrection_shift_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (h J : ℝ → ℝ)
    (P A α ρ δ F ε : ℝ) (x : M) :
    signedGlobalCorrection g f h J P A α ρ δ F ε x =
      signedPotentialCutoff f F x *
        signedGlobalCorrection g f h J P A α ρ δ (F - 1) ε x := by
  change signedGlobalCorrection g f h J P A α ρ δ F ε x =
    Real.smoothTransition (f x - F) *
      signedGlobalCorrection g f h J P A α ρ δ (F - 1) ε x
  by_cases hh : f x ≤ F
  · have hz := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh)
    simp only [signedGlobalCorrection,hz,mul_zero,zero_mul]
  · have hone := Real.smoothTransition.one_of_one_le
      (show 1 ≤ f x - (F - 1) by linarith [lt_of_not_ge hh])
    simp only [signedGlobalCorrection,hone,mul_one]
    ring

/-- The full fixed-cutoff error for the true correction is uniformly O(1).
The only regularization inputs are smoothness and a common value bound for
the actual correction with its cutoff one unit earlier. -/
theorem signedGlobalCorrection_inner_transition_cost [ConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (h J : ℝ → ℝ) (P A α ρ δ F : ℝ)
    (hsmooth : ∀ ε ∈ Ioc 0 δ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (signedGlobalCorrection g f h J P A α ρ δ (F - 1) ε))
    {B : ℝ} (hB : 0 ≤ B)
    (hsize : ∀ ε ∈ Ioc 0 δ, ∀ x, F ≤ f x → f x ≤ F + 1 →
      |signedGlobalCorrection g f h J P A α ρ δ (F - 1) ε x| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc 0 δ, ∀ T : ℝ, 4 ≤ T →
      ∃ U V : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        (U : M → ℝ) = signedGlobalCorrection g f h J P A α ρ δ (F - 1) ε ∧
        (V : M → ℝ) = signedGlobalCorrection g f h J P A α ρ δ F ε ∧
        |∫ x, (calibrationOperator g f V x - signedPotentialCutoff f F x *
          calibrationOperator g f U x) * gaussianWeight (f : M → ℝ) T x
          ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)| ≤ C := by
  let χ := signedPotentialCutoff f F
  let K := {x | F ≤ f x ∧ f x ≤ F + 1}
  have hK : IsCompact K := signedPotentialTransition_isCompact hn hdim F
  have hpair : Continuous (fun x =>
      g.inner x (gradientFun g f x) (gradientFun g χ x)) := by
    change Continuous (fun x => g.inner x (gradG g f x) (gradG g χ x))
    exact (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g
      (gradG g f) (gradG g χ)).continuous
  obtain ⟨L,hL⟩ := hK.bddAbove_image
    (contMDiff_laplacian_leviCivita g χ.contMDiff).continuous.abs.continuousOn
  obtain ⟨H,hH⟩ := hK.bddAbove_image hpair.abs.continuousOn
  obtain ⟨R,hR⟩ := hK.bddAbove_image f.contMDiff.continuous.abs.continuousOn
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  let C := ((max 0 L + max 0 H) * Real.exp (max 0 R) * μ.real K) * B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ε hε T hT
  let U : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨signedGlobalCorrection g f h J P A α ρ δ (F - 1) ε,hsmooth ε hε⟩
  let V := χ * U
  refine ⟨U,V,rfl,?_,?_⟩
  · funext x
    exact (signedGlobalCorrection_shift_inner g f h J P A α ρ δ F ε x).symm
  · exact potential_cutoff_commutator_bound g f χ hK
      (signedPotentialCutoff_constant_germ f F)
      (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (fun x hx => (hL ⟨x,hx,rfl⟩).trans (le_max_right _ _))
      (fun x hx => (hH ⟨x,hx,rfl⟩).trans (le_max_right _ _))
      (fun x hx => (hR ⟨x,hx,rfl⟩).trans (le_max_right _ _))
      U hB hT (fun x hx => hsize ε hε x hx.1 hx.2)

end RicciFlow.VolumeDichotomy
