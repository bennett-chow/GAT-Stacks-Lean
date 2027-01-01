/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorCylinderSwitch
import RicciFlow.VolumeDichotomy.ClosedRadiusCylinderSwitchMargin
import RicciFlow.VolumeDichotomy.ClosedModelRegularityFromSplitStatic

/-! # The signed scalar switching band from the two closed-flow radius estimates -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
open DifferentialGeometry.Geometry.Connection
namespace RicciFlow.VolumeDichotomy

private theorem bounded_scalarScaleEnd_threshold {X : Type*} {F S : X → ℝ} {P : X → Prop}
    (h : ∀ᶠ x in scalarScaleEnd F S, P x) {B : ℝ} :
    ∃ t : ℝ, 1 ≤ t ∧ ∀ x, t ≤ F x → 0 ≤ S x → S x ≤ B → P x := by
  obtain ⟨u,hu,v,hv,hsub⟩ := Filter.mem_inf_iff_superset.mp h
  obtain ⟨s,hs,hus⟩ := Filter.mem_comap.mp hu
  obtain ⟨a,ha,hva⟩ := Filter.mem_comap.mp hv
  obtain ⟨t,ht⟩ := mem_atTop_sets.mp hs
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨max 1 (max t ((B+1)/r)),le_max_left _ _,?_⟩
  intro x hx hS hSB
  have ht' : t ≤ F x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hfx : 0 < F x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hbr : (B+1)/r ≤ F x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  apply hsub
  refine ⟨hus (ht _ ht'),hva (hrb ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hS hfx.le)]
  apply (div_lt_iff₀ hfx).mpr
  linarith only [(div_le_iff₀ hr).mp hbr,hSB,mul_comm r (F x)]

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Every original point in the switching region has a diagonal frame with the
required gradient and scalar weight bounds. -/
theorem CandidateCanonicalLimitWitness.signed_cylinder_switch_margin_of_rank_one_scalar_limits
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (ratios : RankOneFrameScalarLimits g f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t F : ℝ, 0 < t ∧ 11 ≤ F ∧ ∀ x, F ≤ f x →
      2 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
      ∃ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        v 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ ( (μ 1 + μ 2) / μ 0 ≤ t →
          normGradSqFun g (metricScalarAt g) x < ε ∧
          ∀ T : ℝ, 4 ≤ T → 1 / 2 ≤ scalarWeightH g f T x) := by
  obtain ⟨U,hU,hall,hlimit⟩ := W.cylinder_switch_margin_of_rank_one_scalar_limits hdim hzero
    κ hcompare h17 hmin hexclude ratios hε
  obtain ⟨t,ht,ht1,hmat⟩ := exists_ratio_threshold_for_cylinder_neighborhood hU
    (hall rankOneDiagonal_half_mem_normalizedCylinderSectionalMatrices)
  obtain ⟨m,hm,hdata⟩ := original_signed_join_spectral_data_of_zero_avr hn hdim hzero κ
    hcompare (W.uniform_regularity_of_closed_split_static κ hmin h17) hexclude
    W.exists_uniform_scalar_ball_noncollapse
  obtain ⟨F,hF,hordered⟩ := hdata t ht ht1
  obtain ⟨A,_,hnear⟩ := bounded_scalarScaleEnd_threshold hlimit (B := 4)
  refine ⟨t,max F A,ht,hF.trans (le_max_left _ _),?_⟩
  intro x hx hS h4
  obtain ⟨b,μ,hν,hON,hd,hu,hz,_,hw,hw5,htr,_,hc⟩ :=
    hordered x ((le_max_left _ _).trans hx) (by linarith)
  refine ⟨b,μ,hν,hON,hd,hu,hz,?_⟩
  intro hb
  let S := metricScalarAt g x
  have hpos : 0 < S := by dsimp only [S]; linarith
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
    normal := by rw [he,hν,potentialUnitNormal_scaleMetric] }
  have hv : v.matrix = S⁻¹ • Matrix.diagonal μ := by
    change pointwiseHorizontalHodgeMatrix (scaleMetric S hpos g) x
      (fun i => (Real.sqrt S)⁻¹ • b i.succ) = _
    rw [pointwiseHorizontalHodgeMatrix_normalize,hd]
  apply hnear v ((le_max_right _ _).trans hx) hpos.le h4 _ hS h4
  rw [hv]
  exact hmat S hS μ hu (hm.trans_le hw) hw5 htr (by linarith only [hc,ht]) hb

/-- Choose t* before the eventual point, its ordered frame and every T≥4. The genuine
lower-trace ratio b/w controls both the positive H margin and any prescribed scalar-gradient
error on the full switching band 2≤S≤4. -/
theorem CandidateCanonicalLimitWitness.signed_cylinder_switch_margin_of_closed_radii
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t F : ℝ, 0 < t ∧ 11 ≤ F ∧ ∀ x, F ≤ f x →
      2 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
      ∃ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        v 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ ( (μ 1 + μ 2) / μ 0 ≤ t →
          normGradSqFun g (metricScalarAt g) x < ε ∧
          ∀ T : ℝ, 4 ≤ T → 1 / 2 ≤ scalarWeightH g f T x) := by
  apply W.signed_cylinder_switch_margin_of_rank_one_scalar_limits
    hdim hzero κ hcompare h17 hexclude hmin _ hε
  exact W.rank_one_scalar_ratios_of_closed_flow_radius_theorems
    hdim hzero κ hcompare h17 hmin hexclude hline hthree hsmooth hgeometry hCMZ hCN hex hCV

end RicciFlow.VolumeDichotomy
