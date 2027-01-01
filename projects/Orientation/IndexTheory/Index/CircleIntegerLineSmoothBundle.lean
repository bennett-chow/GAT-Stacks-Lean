import IndexTheory.Index.RealComplexBundleRestrict
import IndexTheory.Index.CircleCoordinateLine
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CircleIntegerLineSmoothBundle
open Set Topology Bundle OrbitPrincipalFiber
open scoped ContDiff Manifold
/-- Integer powers are smooth on the actual nonzero complex scalars; the
negative weights retain the nonvanishing hypothesis required by inversion. -/
theorem complex_zpow_contDiffAt (n : ℤ) (z : ℂ) (hz : z≠0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => w^n) z := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast,zpow_natCast,id_eq] using (contDiff_id.pow k).contDiffAt
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (contDiffAt_id.pow (k+1)).inv (pow_ne_zero _ hz)

variable {X ι : Type*} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (coordinate : ι → C(X,ℂ))
  (heq : ∀ i (z : Circle) x, coordinate i (z • x)=(z:ℂ)*coordinate i x)
  (hcover : ∀ x : X, ∃ i, coordinate i x≠0)
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) [ChartedSpace H (QuotientBase (X:=X))]

/-- Every native associated-line chart comes from an actual coordinate chart;
this uses the exact produced bundle atlas, not a replacement atlas. -/
theorem chart_exhaustive (n : ℤ) :
    let := CircleCoordinateBundle.freeAction coordinate heq hcover
    let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
    let := CircleCoordinateBundle.principalBundle coordinate heq hcover
    let := fun i => CircleCoordinateLine.principalChart_memAtlas coordinate heq hcover i
    ∀ (e : Trivialization ℂ (π ℂ (OrbitAssociatedLine.Line (X:=X) n))),
    MemTrivializationAtlas e → ∃ i, e=CircleCoordinateLine.lineChart coordinate heq n i := by
  dsimp only
  let := CircleCoordinateBundle.freeAction coordinate heq hcover
  let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
  let := CircleCoordinateBundle.principalBundle coordinate heq hcover
  let := fun i => CircleCoordinateLine.principalChart_memAtlas coordinate heq hcover i
  intro e he
  rcases he.out with ⟨e₀,he₀,rfl⟩
  rcases he₀ with ⟨p,hp,rfl⟩
  rcases hp.out with ⟨i,rfl⟩
  exact ⟨i,rfl⟩

/-- Smoothness of the actual scalar cocycle produces EVERY integer-character native
smooth vector-bundle mixin on the SAME complex associated-line carrier and
its SAME topology. Complex linearity remains supplied by the original bundle. -/
theorem contMDiffVectorBundle (n : ℤ)
    (hsmooth : ∀ i j, ContMDiffOn I 𝓘(ℝ,ℂ) ∞
      (fun q => ((CircleCoordinateBundle.transition coordinate i j q : Circle) : ℂ))
      (CircleCoordinatePrincipal.chartDomain coordinate i ∩
        CircleCoordinatePrincipal.chartDomain coordinate j)) :
    let := CircleCoordinateBundle.freeAction coordinate heq hcover
    let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
    let := CircleCoordinateBundle.principalBundle coordinate heq hcover
    let := fun q => RealComplexBundleRestrict.realModule (OrbitAssociatedLine.Line (X:=X) n) q
    let := fun q => RealComplexBundleRestrict.realTower (OrbitAssociatedLine.Line (X:=X) n) q
    let := RealComplexBundleRestrict.realVectorBundle (OrbitAssociatedLine.Line (X:=X) n)
    ContMDiffVectorBundle ∞ ℂ (OrbitAssociatedLine.Line (X:=X) n) I := by
  dsimp only
  let := CircleCoordinateBundle.freeAction coordinate heq hcover
  let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
  let := CircleCoordinateBundle.principalBundle coordinate heq hcover
  let := fun i => CircleCoordinateLine.principalChart_memAtlas coordinate heq hcover i
  let := fun q => RealComplexBundleRestrict.realModule (OrbitAssociatedLine.Line (X:=X) n) q
  let := fun q => RealComplexBundleRestrict.realTower (OrbitAssociatedLine.Line (X:=X) n) q
  let := RealComplexBundleRestrict.realVectorBundle (OrbitAssociatedLine.Line (X:=X) n)
  constructor
  intro e e' he he'
  obtain ⟨i,rfl⟩ := chart_exhaustive coordinate heq hcover n e he
  obtain ⟨j,rfl⟩ := chart_exhaustive coordinate heq hcover n e' he'
  have hn : ContMDiffOn I 𝓘(ℝ,ℂ) ∞
      (fun q => (((CircleCoordinateBundle.transition coordinate i j q : Circle):ℂ)^n))
      (CircleCoordinatePrincipal.chartDomain coordinate i ∩
        CircleCoordinatePrincipal.chartDomain coordinate j) := by
    intro q hq
    exact (complex_zpow_contDiffAt n _ (Circle.coe_ne_zero _)).contMDiffAt.comp_contMDiffWithinAt
      q (hsmooth i j q hq)
  apply ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn hn).congr
  intro q hq
  ext a
  rw [RealComplexBundleRestrict.actual_coord_change _ _ _ hq]
  change (CircleCoordinateLine.lineChart coordinate heq n i).coordChangeL ℂ
    (CircleCoordinateLine.lineChart coordinate heq n j) q a =
      (((CircleCoordinateBundle.transition coordinate i j q : Circle) : ℂ)^n)*a
  exact CircleCoordinateLine.coordChange coordinate heq n i j q hq a

end IndexTheory.Index.CircleIntegerLineSmoothBundle
#lint- only unusedArguments simpNF synTaut
