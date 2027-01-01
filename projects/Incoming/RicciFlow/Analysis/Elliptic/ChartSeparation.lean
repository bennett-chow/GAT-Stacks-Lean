/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MomentCover
import RicciFlow.Analysis.Elliptic.MixedWeakLimit
import RicciFlow.MeasureTheory.Measure.LocalIncrease

/-! # Separation and weak continuity from local chart data -/

open Real Set Topology
open scoped ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
  {n d : ℕ} {C : RegularMassChart X Y n} {P : Set (X → ℝ)}
  {m : (X → ℝ) → Measure X} {τ : Measure X} {D : I → LeviMean Y}

omit [TopologicalSpace X] [T2Space Y] [OpensMeasurableSpace Y] in
/-- The volume hypothesis also asserts membership. Use just this
part when constructing the two separating potentials. -/
theorem HasMeanData.mem_of_strict (h : C.HasMeanData D τ P m)
    {f : Y → ℝ} (cf : Continuous f)
    (hf : ∀ y ∈ range C.inclusion, HasStrictMeans D y f ∧
      SmoothInCharts C.inclusion (fun x => C.inclusion ∘ C.chart x) y f) :
    f ∘ C.inclusion ∈ P := by
  have smooth (x : X) : ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0 :=
    (hf _ ⟨x, rfl⟩).2 x rfl
  exact (h.volume f cf (fun y hy => (hf y hy).1) smooth).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth the strict reference once. Local increases of that single
function give arbitrarily small supports on the regular locus. -/
theorem HasMeanData.separation (h : C.HasMeanData D τ P m) (hm : IsLocalFixedMass P m)
    (incl : IsInducing C.inclusion)
    (cover : HasMomentCover E D C.inclusion (fun x => C.inclusion ∘ C.chart x)
      (range C.inclusion)) :
    HasSeparatingPotentials P := by
  obtain ⟨a, ca, strict⟩ := h.reference
  obtain ⟨_, _, _, rich⟩ := cover.richberg
  obtain ⟨f, cf, _, _, hf⟩ := rich.approximate (isMaxStableGerm_strictMeans D)
    (isMaxStableGerm_smoothInCharts h.centers) ca strict one_pos
  apply hm.separates_of_increases (h.mem_of_strict cf hf)
  intro G hg x hx
  obtain ⟨W, hw, rfl⟩ := incl.isOpen_iff.mp hg
  obtain ⟨g, cg, gt, eq, sg⟩ := cover.increase h.centers cf hf ⟨x, rfl⟩ hw hx
  exact ⟨_, h.mem_of_strict cg sg, gt, fun _ hy => eq hy⟩

/-- Thus mixing and the geometric chart and class descriptions
suffice for weak continuity, with no measure convergence assumption. -/
theorem HasMeanData.weak_of_cover [BorelSpace X] [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace X]
    [SigmaCompactSpace X] (h : C.HasMeanData D τ P m) (hm : IsLocalFixedMass P m)
    (incl : IsInducing C.inclusion) (dense : DenseRange C.inclusion)
    (cls : IsMeanClass D C.inclusion P) (mix : HasMixingMass P m d)
    (cover : HasMomentCover E D C.inclusion (fun x => C.inclusion ∘ C.chart x)
      (range C.inclusion)) :
    IsWeaklyContinuousMass P m :=
  hm.weak_of_mean_class cls dense mix (h.separation hm incl cover)

end MeasureTheory.RegularMassChart
