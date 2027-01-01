/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalCanonicalSignedQuotients
import RicciFlow.VolumeDichotomy.ClosedCanonicalCurvatureQuadratic
import RicciFlow.VolumeDichotomy.SectionalLimitTrace
import RicciFlow.VolumeDichotomy.AmbientRicciRatio

/-! # Genuine canonical ambient reaction limits

VolumeDichotomy02.tex, lem:power and eq:high-power. These statements use
actual original scalar-normalized frames and retain their entire sequence.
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
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Matrix Matrix.Norms.Frobenius BigOperators
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
  (hdim : Module.finrank ℝ E = 4) {o₀ : M} (hzero : BallVolumeRatioLimit g o₀ 0)
  (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
  (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
  (h17 : BamlerUnitSplitStaticStatement E N)
  (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
  (hexclude : ZeroAVRCylinderExclusionStatement hn)

include W hdim hzero κ hcompare h17 hmin hexclude

/-- Canonical scalar jets force genuine ambient radial decay on the same sequence. -/
theorem CandidateCanonicalLimitWitness.reaction_radial_ricci_zero
    (v : ℕ → ScalarSectionalFrame g f)
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hratio : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center)
      atTop (𝓝 0)) (i : Fin 4) :
    Tendsto (fun n => ricciTensor (scaleMetric _ (v n).scalar_pos g) (v n).center
      ((v n).basis 0) ((v n).basis i)) atTop (𝓝 0) := by
  obtain ⟨Cj, _, hjet⟩ := W.signed_uniform_normalized_curvature_jets
    hdim hzero κ hcompare h17 hmin hexclude
  have ht : Tendsto v atTop (scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
      (fun v => metricScalarAt g v.center)) := tendsto_scalarScaleEnd_iff.mpr ⟨hf, hratio⟩
  exact scalar_sectional_frame_radial_ricci_tendsto_zero_of_first_jet_bound hn v hratio
    ((ht.eventually hjet).mono fun n hn' => hn' 1) i


/-- Canonical scalar jets force genuine ambient radial decay on the same sequence. -/
theorem CandidateCanonicalLimitWitness.reaction_radial_rm_zero
    (v : ℕ → ScalarSectionalFrame g f)
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hratio : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center)
      atTop (𝓝 0)) (a b c : Fin 4) :
    Tendsto (fun n => metricRm04 (scaleMetric _ (v n).scalar_pos g) (v n).center
      ![(v n).basis a, (v n).basis b, (v n).basis c, (v n).basis 0]) atTop (𝓝 0) := by
  obtain ⟨Cj, _, hjet⟩ := W.signed_uniform_normalized_curvature_jets
    hdim hzero κ hcompare h17 hmin hexclude
  have ht : Tendsto v atTop (scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
      (fun v => metricScalarAt g v.center)) := tendsto_scalarScaleEnd_iff.mpr ⟨hf, hratio⟩
  exact scalar_sectional_frame_radial_rm_tendsto_zero_of_first_jet_bound hn v hratio
    ((ht.eventually hjet).mono fun n hn' => hn' 1) a b c

/-- The actual horizontal cluster has normalized trace one half and is PSD. -/
theorem CandidateCanonicalLimitWitness.reaction_trace_psd
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ horizontalSectionalLimits g f) :
    B.trace = 1/2 ∧ B.PosSemidef := by
  refine ⟨?_,W.horizontalSectionalLimits_posSemidef_of_closed_regularity hdim hzero κ
    hcompare h17 hmin hexclude hB⟩
  obtain ⟨v,hf,hq,hA⟩ := mem_sectionalClusterSet_iff.mp hB
  obtain ⟨_,_,_,_,_,_,hh,_,_,_,c,L,_⟩ := W.exists_nonnegative_patch_of_closed_regularity
    hdim hzero κ hcompare h17 hmin hexclude W.exists_uniform_scalar_ball_noncollapse
      (fun n => (v n).center) hf hq
  exact L.center_sectional_limit_trace hn hdim v hA hf hh c

/-- Nonnegative three-factor eigenvalues give a nonnegative cylindrical
reaction defect, with equality precisely at rank one. -/
theorem CandidateCanonicalLimitWitness.reaction_cylindrical_defect
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ horizontalSectionalLimits g f) :
    0 ≤ B.trace^2 - (B*B).trace ∧ (B.trace^2 - (B*B).trace = 0 ↔ B.rank = 1) := by
  obtain ⟨ht,hpos⟩ := W.reaction_trace_psd hdim hzero κ hcompare h17 hmin hexclude hB
  exact ⟨cylindricalReaction_nonneg hpos,cylindricalReaction_eq_zero_iff_rank_one hpos ht⟩

/-- The original ambient Ricci reaction converges to minus twice
the nonnegative cylindrical defect of the actual horizontal matrix. -/
theorem CandidateCanonicalLimitWitness.reaction_ambient_ricci_limit
    (v : ℕ → ScalarSectionalFrame g f) {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Tendsto (fun n => (v n).matrix) atTop (𝓝 B))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0)) :
    Tendsto (fun n => scalarRicciRatio g (v n).center - 1) atTop
      (𝓝 (-2 * (B.trace^2 - (B*B).trace))) := by
  have hmem : B ∈ horizontalSectionalLimits g f :=
    mem_sectionalClusterSet_iff.mpr ⟨v,hf,hq,hB⟩
  obtain ⟨ht,hpos⟩ := W.reaction_trace_psd hdim hzero κ hcompare h17 hmin hexclude hmem
  have hri := W.reaction_radial_ricci_zero hdim hzero κ hcompare h17 hmin hexclude v hf hq
  have hRm := fun (i j : Fin 3) => W.reaction_radial_rm_zero hdim hzero κ hcompare h17 hmin hexclude
    v hf hq 0 i.succ j.succ
  simpa only [scalarRicciRatio,mul_div_assoc] using
    scalar_frame_ricci_reaction_tendsto v B hB hri hRm hpos.isHermitian ht


end RicciFlow.VolumeDichotomy
