/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRadiusRankOneScalarRatios
import RicciFlow.VolumeDichotomy.ClassicalCanonicalReactionLimits
import RicciFlow.VolumeDichotomy.CylinderScalarMargin
import RicciFlow.VolumeDichotomy.HighPowerQuotients
import RicciFlow.VolumeDichotomy.RankOneScalarGradient
import RicciFlow.VolumeDichotomy.RankOneScalarLaplacian

/-! # A uniform cylindrical switching margin from the two closed radius theorems -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E M : Type*} {N : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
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
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Matrix Matrix.Norms.Frobenius BigOperators
/-- Sequence control over a compact set of limiting frames yields one open
neighborhood on which the same estimate holds eventually along the original end. -/
theorem eventually_on_open_neighborhood_of_compact_limits
    {A X : Type*} [TopologicalSpace A] [FirstCountableTopology A] (l : Filter X)
    [l.IsCountablyGenerated] (m : X → A) (K : Set A) (hK : IsCompact K) (good : X → Prop)
    (seq : ∀ a ∈ K, ∀ v : ℕ → X, Tendsto v atTop l →
      Tendsto (m ∘ v) atTop (𝓝 a) → ∀ᶠ n in atTop, good (v n)) :
    ∃ U : Set A, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ v in l, m v ∈ U → good v := by
  classical
  have atPoint (a : K) : ∃ V : Set A, IsOpen V ∧ a.val ∈ V ∧ ∀ᶠ v in l, m v ∈ V → good v := by
    have control : {v | good v} ∈ l ⊓ comap m (𝓝 a.val) :=
      eventually_iff_seq_eventually.mpr fun v hv =>
        seq a.val a.property v (tendsto_inf.mp hv).1 (tendsto_comap_iff.mp (tendsto_inf.mp hv).2)
    obtain ⟨S,hS,T,hT,sub⟩ := mem_inf_iff_superset.mp control
    obtain ⟨V,hV,inc⟩ := mem_comap.mp hT
    refine ⟨interior V,isOpen_interior,mem_interior_iff_mem_nhds.mpr hV,?_⟩
    refine Filter.mem_of_superset hS fun x hx hmx => sub ⟨hx,?_⟩
    have hv : m x ∈ V := interior_subset (s := V) hmx
    exact inc (a := x) hv
  choose V op mem ctrl using atPoint
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover V op fun a ha => mem_iUnion.mpr ⟨⟨a,ha⟩,mem _⟩
  refine ⟨⋃ a ∈ F, V a,isOpen_biUnion fun a _ => op a,hF,?_⟩
  filter_upwards [(eventually_all_finset F).mpr fun a _ => ctrl a] with x hx hm
  obtain ⟨a,ha⟩ := mem_iUnion.mp hm
  obtain ⟨ha,h⟩ := mem_iUnion.mp ha
  exact hx a ha h

variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
  (hdim : Module.finrank ℝ E = 4) {o₀ : M} (hzero : BallVolumeRatioLimit g o₀ 0)
  (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
  (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
  (h17 : BamlerUnitSplitStaticStatement E N)
  (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
  (hexclude : ZeroAVRCylinderExclusionStatement hn)

include W hdim hzero κ hcompare h17 hmin hexclude

variable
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

/-- The two scalar derivative limits on rank-one sequences give a uniform margin on
the full orbit of normalized cylinders. -/
theorem CandidateCanonicalLimitWitness.cylinder_switch_margin_of_rank_one_scalar_limits
    (ratios : RankOneFrameScalarLimits g f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Matrix (Fin 3) (Fin 3) ℝ), IsOpen U ∧ normalizedCylinderSectionalMatrices ⊆ U ∧
      ∀ᶠ v in scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
        (fun v => metricScalarAt g v.center), v.matrix ∈ U →
        2 ≤ metricScalarAt g v.center → metricScalarAt g v.center ≤ 4 →
        normGradSqFun g (metricScalarAt g) v.center < ε ∧
        ∀ T : ℝ, 4 ≤ T → 1 / 2 ≤ scalarWeightH g f T v.center := by
  let : FirstCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  apply eventually_on_open_neighborhood_of_compact_limits _ _ _
    isCompact_normalizedCylinderSectionalMatrices
  intro A hA v hv hm
  obtain ⟨hf,hq⟩ := tendsto_scalarScaleEnd_iff.mp hv
  obtain ⟨grad,lap⟩ := ratios v hm
    (normalizedCylinderSectionalMatrices_rank_one hA) hf hq
  have ric := W.reaction_ambient_ricci_limit hdim hzero κ hcompare h17 hmin hexclude v hm hf hq
  rw [normalizedCylinderSectionalMatrices_reaction_zero hA,mul_zero] at ric
  filter_upwards [grad.eventually (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 64))),
    lap.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/64)),
    ric.eventually (lt_mem_nhds (by norm_num : -(1:ℝ)/8 < 0))] with n hg hl hr hs hfour
  let x := (v n).center
  let S := metricScalarAt g x
  have hS : 0 < S := (v n).scalar_pos
  have hgrad : normGradSqFun g (metricScalarAt g) x < (ε/64)*S^3 :=
    (div_lt_iff₀ (pow_pos hS 3)).mp hg
  have hpow : S^3 ≤ 64 := (pow_le_pow_left₀ hS.le hfour 3).trans_eq (by norm_num)
  refine ⟨hgrad.trans_le ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_),?_⟩
  · ring
  intro T hT
  have hL : |laplacian (LeviCivita g) g (metricScalarAt g) x / S^2| ≤ 1/64 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg S)]
    exact hl.le
  have hR : 7/8 ≤ scalarRicciRatio g x := by
    change -(1:ℝ)/8 < scalarRicciRatio g x - 1 at hr
    linarith
  have bound := normalizedHighPowerH_switch hs hT hL hR
  simp only [scalarRicciRatio,← mul_div_assoc] at bound
  rw [← scalarWeightH_div_eq_normalizedHighPowerH hn T x hS] at bound
  have square : 4 ≤ S^2 := by nlinarith [sq_nonneg (S-2), show (2:ℝ) ≤ S from hs]
  have paid := (le_div_iff₀ (sq_pos_of_pos hS)).mp bound
  linarith

include hline hthree hsmooth hgeometry hCMZ hCN hex hCV in
/-- On the entire normalized cylindrical orbit, choose the neighborhood before
the frame and the temperature. On the switching band the scalar gradient is
small and the scalar reaction weight has the positive lower bound one half. -/
theorem CandidateCanonicalLimitWitness.cylinder_switch_margin_of_closed_radius_theorems
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Matrix (Fin 3) (Fin 3) ℝ), IsOpen U ∧ normalizedCylinderSectionalMatrices ⊆ U ∧
      ∀ᶠ v in scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
        (fun v => metricScalarAt g v.center), v.matrix ∈ U →
        2 ≤ metricScalarAt g v.center → metricScalarAt g v.center ≤ 4 →
        normGradSqFun g (metricScalarAt g) v.center < ε ∧
        ∀ T : ℝ, 4 ≤ T → 1 / 2 ≤ scalarWeightH g f T v.center := by
  apply W.cylinder_switch_margin_of_rank_one_scalar_limits
    hdim hzero κ hcompare h17 hmin hexclude _ hε
  exact W.rank_one_scalar_ratios_of_closed_flow_radius_theorems
    hdim hzero κ hcompare h17 hmin hexclude hline hthree hsmooth hgeometry hCMZ hCN hex hCV

end RicciFlow.VolumeDichotomy
