import IndexTheory.Index.RetainedHalfspaceModel
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ChartAmbientSmoothFunction
open Set Topology Filter IsManifold
open scoped ContDiff Manifold
variable {V F H M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ V H}

/-- A genuine ambient extension on an actual manifold chart proves smoothness
at the original point. The local identity is explicit; no smoothness of a
quotient or a changed norm is assumed. -/
theorem contMDiffAt_of_extension (e : OpenPartialHomeomorph M H)
    (he : e ∈ maximalAtlas I ∞ M) (x : M) (hx : x ∈ e.source)
    (f : M → F) (g : V → F) (hg : ContDiffAt ℝ ∞ g (I (e x)))
    (hfg : f =ᶠ[𝓝 x] fun y => g (I (e y))) :
    ContMDiffAt I 𝓘(ℝ,F) ∞ f x :=
  (hg.contMDiffAt.comp x (e.contMDiffAt_extend he hx)).congr_of_eventuallyEq hfg

end IndexTheory.Index.ChartAmbientSmoothFunction
#lint- only unusedArguments simpNF synTaut
