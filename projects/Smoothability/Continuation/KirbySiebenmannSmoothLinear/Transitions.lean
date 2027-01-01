import Continuation.KirbySiebenmannSmoothLinear.Atlas
import TauCeti.Topology.PL.Map
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Continuity, cocycles and pointwise PL coordinates in the smooth diagonal atlas. -/
noncomputable section
open Bundle Manifold Set TauCeti
open scoped Manifold ContDiff
namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Each entire-fiber stabilized coordinate change and its inverse are PL for the
original polyhedral predicate at the specified center. -/
theorem stableDiagonalLinearChange_isPLOn (p q x : M) :
    IsPLOn (stableDiagonalLinearChange I V p q x) univ ∧
      IsPLOn (stableDiagonalLinearChange I V p q x).symm univ :=
  ⟨isPLOn_continuousAffineMap
      (stableDiagonalLinearChange I V p q x).toContinuousLinearMap.toContinuousAffineMap univ,
    isPLOn_continuousAffineMap
      (stableDiagonalLinearChange I V p q x).symm.toContinuousLinearMap.toContinuousAffineMap univ⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The same whole-fiber linear changes vary continuously with the base point and vector
on their actual overlap. -/
theorem continuousOn_stableDiagonalLinearChange (p q : M) :
    ContinuousOn (fun z : M × (E × V) => stableDiagonalLinearChange I V p q z.1 z.2)
      (((trivializationAt E (TangentSpace I) p).baseSet ∩
        (trivializationAt E (TangentSpace I) q).baseSet) ×ˢ (univ : Set (E × V))) := by
  let e := trivializationAt E (TangentSpace I) p
  let f := trivializationAt E (TangentSpace I) q
  let U := (e.baseSet ∩ f.baseSet) ×ˢ (univ : Set (E × V))
  have hc : ContinuousOn (fun z : M × (E × V) => (e.coordChangeL ℝ f z.1 : E →L[ℝ] E)) U :=
    (continuousOn_coordChange ℝ e f).comp continuous_fst.continuousOn fun _ hz => hz.1
  exact (hc.clm_apply (continuous_fst.comp continuous_snd).continuousOn).prodMk
    (continuous_snd.comp continuous_snd).continuousOn

/-- On an actual triple overlap the stabilized linear changes compose on all model vectors.
The proof cancels the intermediate chart on its original open source. -/
theorem stableDiagonalLinearChange_cocycle (p q r x : M)
    (hp : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hq : x ∈ (trivializationAt E (TangentSpace I) q).baseSet)
    (hr : x ∈ (trivializationAt E (TangentSpace I) r).baseSet) (v : E × V) :
    stableDiagonalLinearChange I V q r x (stableDiagonalLinearChange I V p q x v) =
      stableDiagonalLinearChange I V p r x v := by
  let c := (diagonalTangentChart I p).stabilize V
  let d := (diagonalTangentChart I q).stabilize V
  let e := (diagonalTangentChart I r).stabilize V
  let w := stableDiagonalLinearChange I V p q x v
  obtain ⟨hmem, huv⟩ := stabilized_diagonalTangentChart_transition I V p q x ⟨hp, hq⟩ v
  have he : d.chart.symm (x, w) = c.chart.symm (x, v) :=
    (congrArg d.chart.symm huv.symm).trans (d.chart.left_inv hmem)
  have hqr : e.chart (d.chart.symm (x, w)) = (x, stableDiagonalLinearChange I V q r x w) :=
    (stabilized_diagonalTangentChart_transition I V q r x ⟨hq, hr⟩ w).2
  have hpr : e.chart (c.chart.symm (x, v)) = (x, stableDiagonalLinearChange I V p r x v) :=
    (stabilized_diagonalTangentChart_transition I V p r x ⟨hp, hr⟩ v).2
  exact congrArg Prod.snd (hqr.symm.trans ((congrArg e.chart he).trans hpr))

end Smoothability
