/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarProbabilityKernelAverage
import RicciFlow.VolumeDichotomy.ClosedLaterPoleAverageInANativeChart

/-! # The native conjugate equation with the actual prescribed terminal probability -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.SmoothFlow MeasureTheory
attribute [local instance] borelOf
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Averaging the actual original kernel over an arbitrary later probability
gives a classical conjugate heat solution in every prescribed chart around each
earlier interior time. The local representative also gives the pointwise value
at each point of the chart. -/
theorem original_later_probability_germ_on_prescribed_native_chart
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    let S := P.originalOpenPairs none
    ∀ (b : S.times) (m : ProbabilityMeasure (S.flow.Slice b)) (φ : S.flow.RegularChart)
      (t : ℝ) (_ : t ∈ interior φ.times) (_ : t < b),
      let avg (y : S.flow.SpaceTime) := ∫ p, S.flow.regularPartHeatKernel ⟨b,p⟩ y
        ∂(m : Measure (S.flow.Slice b))
      let v := pullFun φ id avg
      ∃ c d : ℝ, t ∈ Ioo c d ∧ IsConjugateHeatOn φ.metric c d (fun r x => v (r,x)) ∧
        ∀ x : φ.Carrier, ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ v (t,x) := by
  intro S b m φ t ht prior avg v
  obtain ⟨_,_,average⟩ := P.original_probability_kernel_average_on_every_earlier_point dim full
    terminal conc reg vanish good
  have times := P.originalOpenPairs_times full none
  have ord : S.times.OrdConnected := times.symm ▸ ordConnected_Iio
  have past (r : ℝ) (hr : r ∈ S.times) : ∃ q ∈ S.times, q < r :=
    ⟨r-1,times.ge ((sub_one_lt r).trans (times.le hr)),sub_one_lt r⟩
  obtain ⟨l,r,mid,window⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_interior.mem_nhds ht) (Iio_mem_nhds prior))
  let J := Ioo l r
  have sub (q : ℝ) (hq : q ∈ J) : q ∈ φ.openTimes :=
    ⟨interior_subset (window hq).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (window hq).1)⟩
  have before : J ⊆ Iio (b : ℝ) := fun _ h => (window h).2
  have future (q : ℝ) (hq : q ∈ J) : ∃ p ∈ J, q < p := by
    obtain ⟨p,qp,pr⟩ := exists_between hq.2
    exact ⟨p,⟨hq.1.trans qp,pr⟩,qp⟩
  let row (q : J) (x : φ.Carrier) := φ.toSpaceTime (x,⟨q,(sub q q.2).1⟩)
  have rep (q : J) (x : φ.Carrier) : v (q,x) = avg (row q x) := by
    simp only [v,SmoothConvergence.pullFun,dite_eq_left (sub q q.2).1,id_eq,row]
  have cont (q : J) : Continuous (fun x : φ.Carrier => v (q,x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have regular : row q x ∈ S.flow.regularPart :=
      ⟨φ,(sub q q.2).2,⟨x,_⟩,rfl⟩
    have ca : ContinuousAt avg (row q x) := (average b m (row q x) (before q.2)).2.2.2 regular
    have cj : Continuous (row q) := φ.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)
    exact (ca.comp (f := row q) cj.continuousAt).congr
      (Eventually.of_forall fun y => (rep q y).symm)
  obtain ⟨c,lc,ct⟩ := exists_between mid.1
  obtain ⟨d,td,dr⟩ := exists_between mid.2
  let c' : J := ⟨c,lc,ct.trans mid.2⟩
  let d' : J := ⟨d,mid.1.trans td,dr⟩
  have pde := continuous_later_pole_average_is_classical_in_native_chart S.flow ord past φ b m
    ordConnected_Ioo future (fun _ => sub _) before (fun q x => v (q,x)) rep cont c' d'
    (show c ≤ d from (ct.trans td).le)
  refine ⟨c,d,⟨ct,td⟩,pde,fun x => ?_⟩
  exact pde.jointSmooth.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show (t,x) ∈ Ioo c d ×ˢ (univ : Set φ.Carrier) from ⟨⟨ct,td⟩,mem_univ _⟩))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
