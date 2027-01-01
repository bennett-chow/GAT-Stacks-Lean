/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalCurvatureAtScalarScale
import RicciFlow.VolumeDichotomy.SectionalClusterGeometry

/-! # Compact horizontal sectional cluster sets from the canonical test

This is the first compactness input in Appendix B, proof of
`lem:geometric-sign` in `VolumeDichotomy02.tex`. The actual j=0 estimate
from the closed canonical coordinate suffices; universal heat-coordinate
approximation is not used.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Convex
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

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- Each entry of the actual horizontal Hodge matrix is controlled by the
norm of the complete curvature tensor in that same scalar-normalized metric. -/
theorem closedCanonicalSectional_frame_component_bound
    (p : ScalarSectionalFrame g f) (i j : Fin 3) :
    |p.matrix i j| ≤ Real.sqrt (Tensor0SBundle.normSq0S (scaleMetric _ p.scalar_pos g)
      p.center 4 (metricRm04 (scaleMetric _ p.scalar_pos g) p.center)) := by
  let b := fun i : Fin 3 => p.basis i.succ
  let V := ![b (horizontalHodgePair i).1,b (horizontalHodgePair i).2,
    b (horizontalHodgePair j).2,b (horizontalHodgePair j).1]
  have hh := Tensor0SBundle.abs_apply_le_norm0S (scaleMetric _ p.scalar_pos g)
    p.center 4 (metricRm04 (scaleMetric _ p.scalar_pos g) p.center) V
  have hunit (k : Fin 4) : (scaleMetric _ p.scalar_pos g).inner p.center (V k) (V k) = 1 := by
    fin_cases k <;> exact (p.orthonormal _ _).trans (by simp)
  change |metricRm04 (scaleMetric _ p.scalar_pos g) p.center V| ≤ _
  simpa only [hunit,Real.sqrt_one,Finset.prod_const_one,mul_one] using hh

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
private theorem closedCanonicalSectional_scaled_norm
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Q : ℝ} (hQ : 0 < Q) (y : M) :
    Real.sqrt (Tensor0SBundle.normSq0S (scaleMetric Q hQ G) y 4
      (metricRm04 (scaleMetric Q hQ G) y)) =
      Real.sqrt (Tensor0SBundle.normSq0S G y 4 (metricRm04 G y))/Q := by
  convert! curvDerivNorm_scaleMetric G Q hQ 0 y using 1
  simp only [pow_zero,mul_one]
  rfl

/-- One matrix box contains all scalar-normalized horizontal frames far
out on the low scalar-to-potential end. The bound is obtained from the
canonical closed-flow j=0 estimate before choosing a frame or sequence. -/
theorem CandidateCanonicalLimitWitness.horizontal_sectional_uniform_bound_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ C : ℝ, ∀ᶠ p in scalarScaleEnd (fun p : ScalarSectionalFrame g f => f p.center)
      (fun p => metricScalarAt g p.center), ∀ i j, |p.matrix i j| ≤ C := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  obtain ⟨m,A,σ,c,C,Cj,hm,hA,hσ,hc,hC,hCj,hfloor,hregion⟩ :=
    W.curvature_at_scalar_scale_of_closed_regularity hdim hzero κ hcompare h17 hmin hexclude
  refine ⟨Cj 0,?_⟩
  let F := fun p : ScalarSectionalFrame g f => f p.center
  let S := fun p : ScalarSectionalFrame g f => metricScalarAt g p.center
  obtain ⟨hf,hq⟩ := (tendsto_scalarScaleEnd_iff (z := id) (f := F) (S := S)).mp tendsto_id
  filter_upwards [hf.eventually_ge_atTop A,hq.eventually (gt_mem_nhds hσ)] with p hp hratio
  change A ≤ f p.center at hp
  change metricScalarAt g p.center/f p.center < σ at hratio
  have href : canonicalReferencePoint hn 0 p.center = p.center := by
    rw [canonicalReferencePoint,canonicalFlowParameter_zero,canonicalFlowMap_zero]
    rfl
  have h := hregion 0 p.center zero_lt_one
  rw [href] at h
  have hder := (h hp ((div_lt_iff₀ (hA.trans_le hp)).mp hratio).le).2.2.1 0
  have hRm : Real.sqrt (Tensor0SBundle.normSq0S g p.center 4 (metricRm04 g p.center)) ≤
      Cj 0*metricScalarAt g p.center := by
    simpa only [scalarScaleRmDerivativeNorm_zero,scalarCanonicalScalar,scalarCanonicalMetric,
      canonicalMetricFamily_zero,Nat.cast_zero,zero_div,add_zero,Real.rpow_one] using hder
  intro i j
  apply (closedCanonicalSectional_frame_component_bound p i j).trans
  rw [closedCanonicalSectional_scaled_norm]
  exact (div_le_iff₀ p.scalar_pos).mpr hRm

/-- A negative horizontal limit has a genuine global minimizing sequence,
using only the canonical curvature estimate for compactness of the cluster set. -/
theorem CandidateCanonicalLimitWitness.exists_negative_horizontal_minimum_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ horizontalSectionalLimits g f) (hneg : ¬B.PosSemidef) :
    ∃ D ∈ horizontalSectionalLimits g f, ∃ p : ℕ → ScalarSectionalFrame g f,
      Tendsto (fun i => f (p i).center) atTop atTop ∧
      Tendsto (fun i => metricScalarAt g (p i).center/f (p i).center) atTop (𝓝 0) ∧
      Tendsto (fun i => (p i).matrix) atTop (𝓝 D) ∧ 2*minimumRayleighQuotient3 D < 0 ∧
      ∀ A ∈ horizontalSectionalLimits g f, 2*minimumRayleighQuotient3 D ≤
        2*minimumRayleighQuotient3 A := by
  obtain ⟨C,hC⟩ := W.horizontal_sectional_uniform_bound_of_closed_regularity hdim hzero
    κ hcompare h17 hmin hexclude
  exact exists_minimizing_sectional_sequence_of_not_posSemidef hC hB
    (horizontalSectionalLimit_isHermitian hB) hneg

end RicciFlow.VolumeDichotomy
