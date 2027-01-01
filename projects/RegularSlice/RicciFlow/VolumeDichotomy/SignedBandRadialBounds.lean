import RicciFlow.VolumeDichotomy.ScalarScaleRadialDecay
import RicciFlow.VolumeDichotomy.HorizontalHodgeRicci

/-! # Original-metric radial estimates on the fixed scalar band

Source: `VolumeDichotomy02.tex`, §4, subsection “Curvature on the three-plane
perpendicular to the potential”, and equation `eq:signed-projection`.
The radial curvature estimate is the argument of MSM293,
`tex/Chapter-02.tex`, Proposition `RmCurvature`, using identity `Is I-4.99`.
All unit vectors below are unit for the original metric, rather than Sg.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

/-- The error scale used in §4, defined on the original manifold. -/
def signedBandError (F : ℝ) : ℝ := (Real.sqrt (1 + F))⁻¹

private theorem inverse_gradient_length_le_signed_error {F S : ℝ}
    (hF : 1 ≤ F) (hS : S ≤ F / 2) :
    (Real.sqrt (F-S))⁻¹ ≤ 2 * signedBandError F := by
  have hp : 0 < F-S := by linarith
  have hq : 0 < 1+F := by linarith
  have hh : (1+F)/4 ≤ F-S := by linarith
  have hs := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_div hq.le, show Real.sqrt (4 : ℝ) = 2 by norm_num] at hs
  have hi := (inv_le_inv₀ (Real.sqrt_pos.mpr hp)
    (div_pos (Real.sqrt_pos.mpr hq) (by norm_num : (0:ℝ)<2))).mpr hs
  simpa [signedBandError, div_eq_mul_inv] using hi

section Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- Original-metric radial Ricci bound from the true first curvature jet. -/
theorem soliton_ricci_potential_normal_abs_le
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (h : gradientRicciSoliton g f σ) (x : M) (v : TangentSpace I x)
    (hv : g.inner x v v = 1) :
    |ricciTensor g x (potentialUnitNormal g f x) v| ≤
      (Real.sqrt (normGradSqFun g f x))⁻¹ *
        ((Module.finrank ℝ E : ℝ)^3 * curvDerivNorm 1 g x / 2) := by
  have hd := gradientRicciSoliton_differential_scalar h x v
  rw [differential1FormFun_apply_eq_mvfderiv] at hd
  have hg := scalar_gradient_inner_le_nablaRm g x v
  rw [inner_gradientFun, hv, Real.sqrt_one, mul_one] at hg
  have hjet : Real.sqrt (normSq0S g x 5 (iterCov g 4 (metricRm04 g) 1 x)) =
      curvDerivNorm 1 g x := by
    rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]
  rw [hjet, hd, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hg
  rw [potentialUnitNormal]
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  linarith

omit [SigmaCompactSpace M] in
/-- Exact trace correction for the actual horizontal Hodge operator. -/
theorem horizontal_hodge_trace_eq_half_scalar_sub_radial_ricci
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    (pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ)).trace =
      metricScalarAt g x/2 - ricciTensor g x (b 0) (b 0) := by
  let R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a c d e =>
    metricRm04 g x ![b a,b c,b d,b e]
  let K := metricCurvatureSections g
  have hLower := rm04LowersRm13At_of_realizes g (metricCov g) (metricRm13 g) (metricRm04 g)
    K.rm13Realizes K.rm04Realizes x
  have hvec (u v w z : TangentSpace I x) : vec4 u v w z = ![u,v,w,z] := by
    funext k; fin_cases k <;> rfl
  have hRic : ricciTensor g x (b 0) (b 0) = ∑ k, R k 0 0 k := by
    have h := ricci_diag_eq_sum_rm04_diag_of_orthonormal g b
      (metricRicci g) (metricRm13 g) (metricRm04 g) K.ricciRealizes hLower hON 0 0
    simpa only [R,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor,metricRm04_apply,hvec]
      using h
  have hA := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have hstd (a c d e : Fin 4) :
      tensor04StandardAt (metricRm04At g x) (b a) (b c) (b d) (b e) = R a c d e := by
    change tensor04StandardAt (metricRm04At g x) (b a) (b c) (b d) (b e) =
      metricRm04 g x ![b a,b c,b d,b e]
    rw [metricRm04_apply]
    rfl
  have hP (k : Fin 4) : R k 0 0 k = R 0 k k 0 := by
    simpa only [hstd] using hA.pair_swap (b k) (b 0) (b 0) (b k)
  have hz : R 0 0 0 0 = 0 := by
    have hh := hA.anti_first (b 0) (b 0) (b 0) (b 0)
    simp only [hstd] at hh
    linarith
  simp_rw [hP] at hRic
  rw [Fin.sum_univ_succ, hz, zero_add] at hRic
  have hS := metricScalarAt_eq_orthonormal_trace g x b hON
  rw [Fin.sum_univ_succ] at hS
  have h0 := pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hON 0 0
  have h1 := pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hON 1 1
  have h2 := pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hON 2 2
  simp only [ite_true, mul_one] at h0 h1 h2
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three]
  simp only [Fin.sum_univ_three,R] at hRic hS
  linarith

/-- Pointwise full norm control for the first derivative of the actual unit
potential normal, using an original-metric adapted four-frame. -/
theorem potential_normal_derivative_norm_le_curvature
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hreg : metricScalarAt g x < f x)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hnrm : b 0 = potentialUnitNormal g f x) (V : TangentSpace I x)
    (hV : g.inner x V V = 1) {K : ℝ} (hK : 0 ≤ K)
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K) :
    let D := (LeviCivita g).toFun (potentialUnitNormal g f) x V
    Real.sqrt (g.inner x D D) ≤
      2 * (Real.sqrt (normGradSqFun g f x))⁻¹ * (1/2 + 4*K) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let D := (LeviCivita g).toFun (potentialUnitNormal g f) x V
  let A := (Real.sqrt (normGradSqFun g f x))⁻¹ * (1/2 + 4*K)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp : 0 < normGradSqFun g f x := by have hh := hn.2.2 x; linarith
  have hc (k : Fin 4) : |g.inner x D (b k)| ≤ A := by
    by_cases hk : k = 0
    · subst k
      rw [hnrm, potentialUnitNormal_derivative_radial_eq_zero g f.contMDiff x hp V]
      simpa using hA
    · have hu : g.inner x (b k) (b k) = 1 := by simpa using hON k k
      have hw : mvfderiv I f x (b k) = 0 := by
        have hh : g.inner x (potentialUnitNormal g f x) (b k) = 0 := by
          rw [← hnrm]
          simpa only [ite_eq_right (Ne.symm hk)] using hON 0 k
        rw [potentialUnitNormal_eq_levelSetOutwardNormal g f x hp,
          Boundary.levelSetOutwardNormal_inner] at hh
        exact (mul_eq_zero.mp hh).resolve_left
          (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')
      have hinner := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
        g x V (b k)
      rw [hV, hu, Real.sqrt_one, one_mul] at hinner
      have hric := ricciTensor_abs_le_dim_mul_rmNorm_of_unit g x V (b k) hV hu
      rw [hdim] at hric
      norm_num at hric
      change |ricciTensor g x V (b k)| ≤
        4 * Real.sqrt (normSq0S g x 4 (metricRm04 g x)) at hric
      have hric' : |ricciTensor g x V (b k)| ≤ 4*K := by linarith
      have hhess : |hessFun g f x V (b k)| ≤ 1/2+4*K := by
        have hh := hn.2.1 x V (b k)
        have he : hessFun g f x V (b k) =
            (1/2:ℝ)*g.inner x V (b k)-ricciTensor g x V (b k) := by linarith
        rw [he]
        calc
          _ ≤ |(1/2:ℝ)*g.inner x V (b k)| + |ricciTensor g x V (b k)| := abs_sub _ _
          _ ≤ _ := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith
      change |g.inner x ((LeviCivita g).toFun (potentialUnitNormal g f) x V) (b k)| ≤ A
      rw [potentialUnitNormal_horizontal_derivative g f.contMDiff x hp V (b k) hw,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left hhess (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    change 4 = Module.finrank ℝ E
    exact hdim.symm
  have hnorm := Riemannian.inner_self_eq_sum_sq g x hcard (fun k => b k) hON D
  have hsum : g.inner x D D ≤ 4*A^2 := by
    rw [hnorm]
    calc
      _ ≤ ∑ _k : Fin 4, A^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [g.symm x (b k) D, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc k) 2
      _ = _ := by simp
  change Real.sqrt (g.inner x D D) ≤ _
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · dsimp only [A] at hsum
    nlinarith

end Geometry
section Band
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Proposition 2.1 supplies uniform original-metric curvature jets on S≤5. -/
theorem original_curvature_jet_bound_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) (j : ℕ) :
    ∃ F K : ℝ, 11 ≤ F ∧ 0 < K ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      curvDerivNorm j g x ≤ K := by
  obtain ⟨_, F, σ, _, _, Cj, _, _, hσ, _, _, hCj, _, h⟩ :=
    curvature_at_scalar_scale_of_zero_avr hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max 11 (max F (5/σ)), Cj j * 5^((1:ℝ)+(j:ℝ)/2), le_max_left _ _,
    mul_pos (hCj j) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro x hfx hS
  have hF : F ≤ f x := (le_max_left _ _).trans ((le_max_right _ _).trans hfx)
  have hσf : metricScalarAt g x ≤ σ * f x := by
    have hb : 5/σ ≤ f x := (le_max_right _ _).trans ((le_max_right _ _).trans hfx)
    have hh := (div_le_iff₀ hσ).mp hb
    exact hS.trans (by simpa [mul_comm] using hh)
  have href : canonicalReferencePoint hn 0 x = x := by
    rw [canonicalReferencePoint,canonicalFlowParameter_zero,canonicalFlowMap_zero]
    rfl
  have hh := h 0 x zero_lt_one
  rw [href] at hh
  have hj := (hh hF hσf).2.2.1 j
  have he : curvDerivNorm j g x = scalarScaleRmDerivativeNorm hn j 0 x := by
    have he' : curvDerivNorm j (scalarCanonicalMetric hn 0) x =
        scalarScaleRmDerivativeNorm hn j 0 x := by
      unfold curvDerivNorm scalarScaleRmDerivativeNorm
      rw [← curvNormSq_eq (scalarScaleSolution hn)]
      rfl
    simpa [scalarCanonicalMetric,canonicalMetricFamily_zero] using he'
  have hscalar : scalarCanonicalScalar hn 0 x = metricScalarAt g x := by
    simp [scalarCanonicalScalar,scalarCanonicalMetric,canonicalMetricFamily_zero]
  rw [hscalar] at hj
  rw [he]
  exact hj.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (normalizedGradientRicciSoliton_scalar_nonneg hn x) hS
      (by positivity : (0:ℝ)≤1+(j:ℝ)/2)) (hCj j).le)

/-- On the fixed original scalar band all radial Rm and Ricci components are
bounded by one constant times (1+f)^(-1/2), uniformly over original unit vectors. -/
theorem original_radial_bounds_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ X Y Z : TangentSpace 𝓘(ℝ, E) x,
      g.inner x X X = 1 → g.inner x Y Y = 1 → g.inner x Z Z = 1 →
      |metricRm04 g x ![X,Y,Z,potentialUnitNormal g f x]| ≤ C*signedBandError (f x) ∧
      |ricciTensor g x (potentialUnitNormal g f x) X| ≤ C*signedBandError (f x) := by
  obtain ⟨F,K,hF,hK,hjet⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 1
  let A : ℝ := max (2 * Real.sqrt ((Module.finrank ℝ E : ℝ)^5) * K)
    ((Module.finrank ℝ E : ℝ)^3 * K / 2)
  refine ⟨F, 2*(A+1), hF, ?_, ?_⟩
  · have hA : 0 ≤ A := (by positivity : (0:ℝ) ≤ 2 * Real.sqrt ((Module.finrank ℝ E : ℝ)^5)*K).trans
      (le_max_left _ _)
    linarith
  intro x hfx hS X Y Z hX hY hZ
  have hlen : (Real.sqrt (normGradSqFun g f x))⁻¹ ≤ 2*signedBandError (f x) := by
    have hh := hn.2.2 x
    rw [show normGradSqFun g f x = f x - metricScalarAt g x by linarith]
    exact inverse_gradient_length_le_signed_error (by linarith) (by linarith)
  have hj := hjet x hfx hS
  have herror : 0 ≤ signedBandError (f x) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hbound (T : ℝ) (hT : 0 ≤ T) (hTA : T ≤ A) :
      (Real.sqrt (normGradSqFun g f x))⁻¹*T ≤ 2*(A+1)*signedBandError (f x) := by
    have h1 := mul_le_mul_of_nonneg_right hlen hT
    have h2 := mul_le_mul_of_nonneg_left (hTA.trans (by linarith : A ≤ A+1))
      (show 0 ≤ 2*signedBandError (f x) by positivity)
    nlinarith
  constructor
  · apply (soliton_rm_potential_normal_abs_le hn.2.1 x X Y Z hX hY hZ).trans
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hj (by positivity)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    exact hbound _ (by positivity) (le_max_left _ _)
  · apply (soliton_ricci_potential_normal_abs_le hn.2.1 x X hX).trans
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity))
        (by norm_num : (0:ℝ)≤2)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    exact hbound _ (by positivity) (le_max_right _ _)

/-- The trace part of signed-projection on every original adapted frame.
This is an estimate for the actual horizontal Hodge matrix, before choosing eigenvectors. -/
theorem original_signed_projection_trace_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
      b 0 = potentialUnitNormal g f x →
      |metricScalarAt g x/2 -
        (pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ)).trace| ≤
        C*signedBandError (f x) := by
  obtain ⟨F,C,hF,hC,hbound⟩ := original_radial_bounds_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F,C,hF,hC,?_⟩
  intro x hfx hS b hON hnrm
  have hu : g.inner x (b 0) (b 0) = 1 := by simpa using hON 0 0
  have hh := (hbound x hfx hS (b 0) (b 0) (b 0) hu hu hu).2
  rw [horizontal_hodge_trace_eq_half_scalar_sub_radial_ricci g x b hON]
  rw [show metricScalarAt g x / 2 -
      (metricScalarAt g x / 2 - ricciTensor g x (b 0) (b 0)) =
      ricciTensor g x (b 0) (b 0) by ring]
  simpa only [← hnrm] using hh

/-- With u,z,w the three eigenvalues, their trace relation gives a=w+b+O(e_f),
where a=S/2 and b=u+z. No eigenvalue sign or simplicity is needed. -/
theorem signed_projection_error_of_trace {S u z w C e : ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} (htrace : A.trace = u + z + w)
    (hbound : |S / 2 - A.trace| ≤ C * e) :
    |S / 2 - (w + (u + z))| ≤ C * e := by
  rw [htrace] at hbound
  have he : u + z + w = w + (u + z) := by ring
  simpa only [he] using hbound

/-- The full first covariant derivative of the unit potential normal is
O(e_f) on S≤5, in every original adapted orthonormal four-frame. -/
theorem original_normal_derivative_bound_on_scalar_band_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ V : TangentSpace 𝓘(ℝ, E) x,
      g.inner x V V = 1 →
      let D := (LeviCivita g).toFun (potentialUnitNormal g f) x V
      Real.sqrt (g.inner x D D) ≤ C * signedBandError (f x) := by
  obtain ⟨F,K,hF,hK,hjet⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  refine ⟨F,4*((1/2:ℝ)+4*K),hF,by positivity,?_⟩
  intro x hfx hS V hV
  have hh := hn.2.2 x
  have hlen : (Real.sqrt (normGradSqFun g f x))⁻¹ ≤ 2*signedBandError (f x) := by
    rw [show normGradSqFun g f x = f x - metricScalarAt g x by linarith]
    exact inverse_gradient_length_le_signed_error (by linarith) (by linarith)
  have hj : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K := by
    have hjet0 := hjet x hfx hS
    unfold curvDerivNorm curvDerivNormSq at hjet0
    rw [curvCovDeriv_normSq_eq] at hjet0
    exact hjet0
  have hp : 0 < normGradSqFun g f x := by linarith
  obtain ⟨b,hnrm,hON⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x)
    hdim (potentialUnitNormal g f x) (potentialUnitNormal_unit g f x hp)
  have hb := potential_normal_derivative_norm_le_curvature hn hdim x
    (by linarith) b hON hnrm V hV hK.le hj
  apply hb.trans
  have hi := mul_le_mul_of_nonneg_right hlen
    (show 0 ≤ (1/2:ℝ)+4*K by positivity)
  nlinarith

end Band
end RicciFlow.VolumeDichotomy
