/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalSectionalCompactness
import RicciFlow.VolumeDichotomy.CenteredPotentialLineSource
import RicciFlow.VolumeDichotomy.ClosedModelScalarBall
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassOriginal
import RicciFlow.VolumeDichotomy.MinimalConjugatePastComparison

/-! # The full Appendix B horizontal sign from canonical closed-flow regularity

The two analytic cut points are supplied by canonical curvature estimates:
compactness of the original horizontal cluster set and a genuine two-sided
smooth scalar chart for its minimizing sequence. The existing centered
potential line and product maximum-principle engines then give the full
`horizontalSectionalLimits_posSemidef` conclusion. The universal Li–Wang
regularity and arbitrary-coordinate approximation contracts remain unchanged.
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

namespace CandidateCanonicalLimitWitness

/-- Every actual scalar-normalized horizontal limit is nonnegative. The
canonical closed-flow estimate replaces the two old universal-regularity
producers; the geometric line and local product sign engines are reused. -/
theorem horizontalSectionalLimits_posSemidef_of_closed_regularity_and_noncollapse
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ horizontalSectionalLimits g f) : B.PosSemidef := by
  by_contra hbad
  obtain ⟨D,_hDmem,v,hf,hq,hD,hneg,hminimum⟩ :=
    W.exists_negative_horizontal_minimum_of_closed_regularity hdim hzero κ hcompare h17 hmin
      hexclude hB hbad
  obtain ⟨m,hm,hfloor,h,r,R,hh,hsmall,_hr,_hR,⟨c⟩⟩ :=
    W.exists_twoSided_scalar_chart_of_closed_regularity hdim hzero κ hcompare h17 hmin hexclude
      hvol (fun n => (v n).center) hf hq
  obtain ⟨L⟩ := centeredPotentialLineExtraction_of_normalizedGradientRicciSoliton hn hdim
    (fun n => (v n).center) m hm (fun n => hfloor (v n).center) h r R hh hsmall c hf hq
  have hnonnegative := nonnegative_horizontal_minimum_of_centeredPotentialLine hn hdim v hD hf hq
    hm (fun n => hfloor (v n).center) hh hsmall c L hminimum
  exact (not_lt_of_ge hnonnegative) hneg

/-- The original time-measurable minimal kernel suffices for the full
Appendix B horizontal sign. Its strict-past probability and spatial
noncollapse are derived from the supplied closed model. The conclusion is
kernel independent, and no Markov assumption at nonnegative times is needed. -/
theorem horizontalSectionalLimits_posSemidef_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ horizontalSectionalLimits g f) : B.PosSemidef := by
  let κ' := fun x => pastDiracKernel (κ x) x
  have : ∀ x, IsMarkovKernel (κ' x) := fun x => W.minimal_pastDiracKernel_isMarkov κ hmin x
  have heq : ∀ x t, t < 0 → κ x t = κ' x t :=
    fun x t ht => (pastDiracKernel_apply_of_neg (κ x) x ht).symm
  exact W.horizontalSectionalLimits_posSemidef_of_closed_regularity_and_noncollapse hdim hzero
    κ' (hcompare.congr_past heq) h17 (hmin.pastDiracKernel κ) hexclude
    W.exists_uniform_scalar_ball_noncollapse hB

end CandidateCanonicalLimitWitness

end RicciFlow.VolumeDichotomy
