/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalSectionalSign
import RicciFlow.VolumeDichotomy.SignedExteriorLowerCone
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

/-! # Canonical-coordinate geometric inputs for the signed exterior proof

These are original-metric, all-frame inputs to §4. The universal arbitrary-Y
regularity statement is absent: the primary canonical Prop.2.1 and horizontal
matrix sign are enough. No exterior estimate or dichotomy is assumed.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Analysis.Convex DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Matrix Matrix.Norms.Frobenius BigOperators
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
  (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
  (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
  (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
  (h17 : BamlerUnitSplitStaticStatement E N)
  (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
  (hexclude : ZeroAVRCylinderExclusionStatement hn)
include W hdim hzero κ hcompare h17 hmin hexclude

/-- Canonical-coordinate compactness and sign give a uniform approach to
PSD over all adapted frames, with the same scalar-scale end filter. -/
theorem CandidateCanonicalLimitWitness.signed_horizontal_tendsto_psd
    : Tendsto (ScalarSectionalFrame.matrix (g := g) (f := f))
      (scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
        (fun v => metricScalarAt g v.center))
      (𝓝ˢ {A : Matrix (Fin 3) (Fin 3) ℝ | A.PosSemidef}) := by
  obtain ⟨C,hC⟩ := W.horizontal_sectional_uniform_bound_of_closed_regularity hdim hzero κ
    hcompare h17 hmin hexclude
  let K : Set (Matrix (Fin 3) (Fin 3) ℝ) := (Icc (-C) C).matrix
  have hK : IsCompact K := isCompact_Icc.matrix
  apply hK.tendsto_nhdsSet_of_mapClusterPt
  · filter_upwards [hC] with v hv
    exact fun i j => abs_le.mp (hv i j)
  · intro A _ hA
    exact W.horizontalSectionalLimits_posSemidef_of_closed_regularity hdim hzero κ
      hcompare h17 hmin hexclude hA

/-- One threshold controls every original center and adapted frame for
any prescribed lower-eigenvalue tolerance. -/
theorem CandidateCanonicalLimitWitness.signed_uniform_lower_horizontal
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F₀ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ v : ScalarSectionalFrame g f,
      F₀ ≤ f v.center → metricScalarAt g v.center / f v.center ≤ ρ →
      -ε < minimumRayleighQuotient3 v.matrix := by
  let U := {A : Matrix (Fin 3) (Fin 3) ℝ | -ε < minimumRayleighQuotient3 A}
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_minimumRayleighQuotient3
  have hU : U ∈ 𝓝ˢ {A : Matrix (Fin 3) (Fin 3) ℝ | A.PosSemidef} := by
    apply hopen.mem_nhdsSet.mpr
    intro A (hA : A.PosSemidef)
    exact (neg_lt_zero.mpr hε).trans_le
      ((posSemidef_iff_minimumRayleighQuotient3_nonneg hA.isHermitian).mp hA)
  have hev := (W.signed_horizontal_tendsto_psd hdim hzero κ hcompare h17 hmin hexclude) hU
  obtain ⟨u,hu,v,hv,hsub⟩ := Filter.mem_inf_iff_superset.mp hev
  obtain ⟨s,hs,hus⟩ := Filter.mem_comap.mp hu
  obtain ⟨t,ht,hvt⟩ := Filter.mem_comap.mp hv
  obtain ⟨F,hF⟩ := mem_atTop_sets.mp hs
  obtain ⟨r,hr,ht'⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨max F 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),r/2,by positivity,?_⟩
  intro w hf hq
  have hf₁ : 0 < f w.center := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hf)
  have hq₀ := div_nonneg w.scalar_pos.le hf₁.le
  apply hsub
  refine ⟨hus (hF _ ((le_max_left _ _).trans hf)),hvt (ht' ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hq₀]
  linarith
/-- The signed lower trace and gap estimates in the literal original
principal frame follow from canonical-coordinate geometry alone. -/
theorem CandidateCanonicalLimitWitness.signed_lower_cone
    {η : ℝ} (hη : 0 < η) :
    ∃ F : ℝ, 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        b 0 = potentialUnitNormal g f x →
        (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ →
        (∀ j, -η / 2 < μ j) ∧ -η < μ 1 + μ 2 ∧ μ 2 - μ 1 < μ 1 + μ 2 + η := by
  obtain ⟨F,hF,r,hr,hlow⟩ := W.signed_uniform_lower_horizontal hdim hzero κ
    hcompare h17 hmin hexclude (show 0 < η/10 by positivity)
  obtain ⟨m,_,_,_,hm,_,_,_,hfloor,_⟩ :=
    W.scalar_scale_cylinders_of_closed_regularity hdim hzero κ hcompare h17 hmin hexclude
  refine ⟨max 11 (max F (5/r)),le_max_left _ _,?_⟩
  intro x hx hS b μ hnrm hON hdiag
  let S := metricScalarAt g x
  have hpos : 0 < S := hm.trans_le (hfloor x)
  let L := LinearEquiv.smulOfNeZero ℝ (TangentSpace 𝓘(ℝ, E) x) (Real.sqrt S)⁻¹
    (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  let B := b.map L
  have he (j : Fin 4) : B j = (Real.sqrt S)⁻¹ • b j := rfl
  let v : ScalarSectionalFrame g f := {
    center := x
    scalar_pos := hpos
    basis := B
    orthonormal := by
      intro i j
      rw [he,he]
      exact (scaleMetric_inner_inv_sqrt_smul _ hpos _ _ _ _).trans (hON i j)
    normal := by rw [he,hnrm,potentialUnitNormal_scaleMetric] }
  have hfx : 0 < f x := hF.trans_le (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have hlim := hlow v (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
    ((div_le_iff₀ hfx).mpr (by
      have hfr : 5/r ≤ f x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
      linarith only [hS,(div_le_iff₀ hr).mp hfr,mul_comm (f x) r]))
  have hv : v.matrix = S⁻¹ • Matrix.diagonal μ := by
    change pointwiseHorizontalHodgeMatrix (scaleMetric S hpos g) x
      (fun i => (Real.sqrt S)⁻¹ • b i.succ) = _
    rw [pointwiseHorizontalHodgeMatrix_normalize,hdiag]
  rw [hv,minimumRayleighQuotient3_smul_nonneg (inv_nonneg.mpr hpos.le)] at hlim
  have hj (j : Fin 3) : -η/2 < μ j := by
    have hmj := mul_le_mul_of_nonneg_left (minimumRayleighQuotient3_diagonal_le μ j)
      (inv_nonneg.mpr hpos.le)
    have hvj := hlim.trans_le hmj
    rw [← div_eq_inv_mul] at hvj
    have hs := (lt_div_iff₀ hpos).mp hvj
    have hs' := mul_le_mul_of_nonneg_left (show S ≤ 5 from hS) hη.le
    nlinarith only [hs,hs']
  exact ⟨hj,by linarith only [hj 1,hj 2],by linarith only [hj 1]⟩
/-- Proposition 2.1 bounds every fixed-order actual curvature jet on
S≤5, with the threshold and constant preceding the original point. -/
theorem CandidateCanonicalLimitWitness.signed_curvature_jet_on_scalar_band
 (j : ℕ) :
    ∃ F K : ℝ, 11 ≤ F ∧ 0 < K ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      curvDerivNorm j g x ≤ K := by
  obtain ⟨_, F, σ, _, _, Cj, _, _, hσ, _, _, hCj, _, h⟩ :=
    W.curvature_at_scalar_scale_of_closed_regularity hdim hzero κ hcompare h17 hmin hexclude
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


end RicciFlow.VolumeDichotomy
