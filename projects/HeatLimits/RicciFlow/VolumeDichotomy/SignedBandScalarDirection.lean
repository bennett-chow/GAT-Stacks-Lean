import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

/-! # Scalar derivative along the potential normal and the top horizontal eigenvalue

Source: `VolumeDichotomy02.tex`, §4.1, immediately after `eq:signed-projection`.
Only the scalar soliton equation, original curvature jets of orders zero and
two, and the exact horizontal trace correction are used.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Pointwise
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The scalar derivative in the actual unit potential direction is controlled
by the scalar equation and the zeroth and second actual curvature jets. -/
theorem scalar_potential_direction_abs_le_curvature_jets
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hS : metricScalarAt g x ≤ 5) {K₀ K₂ : ℝ}
    (hK₀ : 0 ≤ K₀) (hjet₀ : curvDerivNorm 0 g x ≤ K₀)
    (hjet₂ : curvDerivNorm 2 g x ≤ K₂) :
    |mvfderiv I (metricScalarAt g) x (potentialUnitNormal g f x)| ≤
      (Real.sqrt (normGradSqFun g f x))⁻¹ * (4^6*K₂+5+2*4^4*K₀^2) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hRic : metricRicci g = metricTraceCovariantFourField g (metricRm04 g) := by
    simpa only [metricRicci,metricRm04,metricCov] using
      (levi_civita_ricci_section_eq_riemann_trace g)
  have hnorm := iterRic_normSq_le g (metricRm04 g) 0 x
  change normSq0S g x 2 (metricTraceCovariantFourField g (metricRm04 g) x) ≤
    (Module.finrank ℝ E : ℝ)^4 * normSq0S g x 4 (metricRm04 g x) at hnorm
  rw [← hRic,hdim] at hnorm
  have hrm : normSq0S g x 4 (metricRm04 g x) ≤ K₀^2 := by
    unfold curvDerivNorm curvDerivNormSq at hjet₀
    rw [curvCovDeriv_normSq_eq] at hjet₀
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hK₀).mpr hjet₀
    rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at hsq
    exact hsq
  have hric : normSq0S g x 2 (metricRicciAt g x) ≤ 4^4*K₀^2 := by
    have hh := mul_le_mul_of_nonneg_left hrm (by norm_num : (0:ℝ) ≤ 4^4)
    exact hnorm.trans hh
  have hlap := abs_scalarLaplacian_le_curvDerivNorm g x
  rw [hdim] at hlap
  have hlap' : |laplacian (LeviCivita g) g (metricScalarAt g) x| ≤ 4^6*K₂ :=
    hlap.trans (mul_le_mul_of_nonneg_left hjet₂ (by norm_num))
  have heq := gradientRicciSoliton_weightedLaplacian_scalar hn.2.1 x
  simp only [one_mul] at heq
  change ΔG g ⟨metricScalarAt g,metricScalar_smooth g⟩ x -
    g.inner x (gradFun g f x) (gradFun g (metricScalarAt g) x) =
      metricScalarAt g x - 2*normSq0S g x 2 (metricRicciAt g x) at heq
  rw [← laplacian_levi_eq g (metricScalar_smooth g) x] at heq
  have hscalar := normalizedGradientRicciSoliton_scalar_nonneg hn x
  have hric0 := normSq0S_nonneg g x 2 (metricRicciAt g x)
  have hdrift : |g.inner x (gradFun g f x) (gradFun g (metricScalarAt g) x)| ≤
      4^6*K₂+5+2*4^4*K₀^2 := by
    have hl := (abs_le.mp hlap').1
    have hu := (abs_le.mp hlap').2
    apply abs_le.mpr
    constructor <;> linarith
  have hd : mvfderiv I (metricScalarAt g) x (gradFun g f x) =
      g.inner x (gradFun g f x) (gradFun g (metricScalarAt g) x) := by
    rw [← inner_gradientFun,Connection.gradient_eq_gradFun,g.symm]
  rw [potentialUnitNormal,map_smul,smul_eq_mul,hd,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left hdrift (inv_nonneg.mpr (Real.sqrt_nonneg _))

end Pointwise

private theorem inverse_length_bound_on_fixed_band {F S : ℝ}
    (hF : 11 ≤ F) (hS : S ≤ 5) :
    (Real.sqrt (F-S))⁻¹ ≤ 2*signedBandError F := by
  have hp : 0 < F-S := by linarith
  have hq : 0 < 1+F := by linarith
  have hs := Real.sqrt_le_sqrt (show (1+F)/4 ≤ F-S by linarith)
  rw [Real.sqrt_div hq.le,show Real.sqrt (4:ℝ) = 2 by norm_num] at hs
  have hi := (inv_le_inv₀ (Real.sqrt_pos.mpr hp)
    (div_pos (Real.sqrt_pos.mpr hq) (by norm_num : (0:ℝ)<2))).mpr hs
  simpa [signedBandError,div_eq_mul_inv] using hi

section Band
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar derivative v(S) is O(e_f) on the original scalar band. -/
theorem original_scalar_potential_direction_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      |mvfderiv 𝓘(ℝ, E) (metricScalarAt g) x (potentialUnitNormal g f x)| ≤
        C*signedBandError (f x) := by
  obtain ⟨F₀,K₀,hF₀,hK₀,hjet₀⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F₂,K₂,hF₂,hK₂,hjet₂⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 2
  let A : ℝ := 4^6*K₂+5+2*4^4*K₀^2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨max F₀ F₂,2*A,hF₀.trans (le_max_left _ _),by positivity,?_⟩
  intro x hfx hS
  have hx₀ := (le_max_left F₀ F₂).trans hfx
  have hx₂ := (le_max_right F₀ F₂).trans hfx
  have hlen : (Real.sqrt (normGradSqFun g f x))⁻¹ ≤ 2*signedBandError (f x) := by
    have hh := hn.2.2 x
    rw [show normGradSqFun g f x = f x-metricScalarAt g x by linarith]
    exact inverse_length_bound_on_fixed_band (hF₀.trans hx₀) hS
  have hb := scalar_potential_direction_abs_le_curvature_jets hn hdim x hS
    hK₀.le (hjet₀ x hx₀ hS) (hjet₂ x hx₂ hS)
  exact hb.trans (by
    have hh := mul_le_mul_of_nonneg_right hlen hA.le
    simpa only [A,mul_assoc,mul_comm,mul_left_comm] using hh)

/-- The signed projection trace and b≤2w give a uniform positive lower bound
for the top horizontal eigenvalue, after enlarging only the potential threshold. -/
theorem original_horizontal_top_eigenvalue_lower_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ x, m ≤ metricScalarAt g x) :
    ∃ F : ℝ, 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
      b 0 = potentialUnitNormal g f x → ∀ u z w : ℝ,
      (pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ)).trace = u+z+w →
      u+z ≤ 2*w → m/7 ≤ w := by
  obtain ⟨F,C,hF,hC,htrace⟩ := original_signed_projection_trace_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  let B := 14*C/m
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨max F (B^2),hF.trans (le_max_left _ _),?_⟩
  intro x hfx hS b hON hnrm u z w heigen horder
  have hxF := (le_max_left F (B^2)).trans hfx
  have hxB := (le_max_right F (B^2)).trans hfx
  have hp : 0 < 1+f x := by linarith
  have hsqrt : B ≤ Real.sqrt (1+f x) := by
    have hh := Real.sq_sqrt hp.le
    have hnon := Real.sqrt_nonneg (1+f x)
    nlinarith
  have herror : C*signedBandError (f x) ≤ m/14 := by
    have hh := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ m/14 by positivity)
    have hid : m/14*B = C := by dsimp [B]; field_simp
    rw [hid] at hh
    rw [signedBandError,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr (by nlinarith)
  have ht := htrace x hxF hS b hON hnrm
  rw [heigen] at ht
  have hh := (abs_le.mp ht).2.trans herror
  have hfloor := hlower x
  linarith

end Band
end RicciFlow.VolumeDichotomy
