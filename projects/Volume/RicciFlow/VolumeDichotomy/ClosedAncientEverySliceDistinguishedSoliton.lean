/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientTangentShrinkerEquation
import RicciFlow.VolumeDichotomy.ClosedFullMassDenseNativeAtlas
import RicciFlow.VolumeDichotomy.ClosedNativeChartShrinkerTransfer
import RicciFlow.VolumeDichotomy.ClosedTangentShrinkingSliceFromDenseCharts
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDistinguished

/-! # The native distinguished soliton at every strictly negative physical time -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On the entire native regular slice at each original negative time, the metric and
the distinguished potential satisfy the shrinking equation with the actual age. -/
theorem ancient_every_slice_distinguished_soliton_equation
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (hpole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (s : (P.originalOpenPairs none).times) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full (hdim.symm ▸ hH)).ordConnected_times none
    let f (x : SliceManifold R.flow s 4) := -Real.log (nonterminalDensity ord R.conjugate
      (x : R.flow.regularPart)) - (4 : ℝ)/2 * Real.log (4*Real.pi*(0-s))
    ∃ sf : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f, DifferentialGeometry.Geometry.gradientRicciSoliton
      (SliceManifold.metric R.flow s 4) ⟨f,sf⟩ (1/(0-(s : ℝ))) := by
  intro R hI f
  let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
  have op : IsOpen R.times := (P.originalOpenPairs_times full none).symm ▸ isOpen_Iio
  have interiorTime : (s : ℝ) ∈ interior R.times :=
    mem_interior_iff_mem_nhds.mpr (op.mem_nhds s.property)
  obtain ⟨σ,hσ,ι,_,K,_,_,_,mass⟩ :=
    P.exists_original_atlas_of_full_mass_for_every_later_pole hdim full hpole hH h17 hthree
  have dense := P.dense_original_atlas_slice_of_unit_mass hdim σ K s (mass ⟨s,s.2.1⟩).1
  have sf : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f :=
    (nativeSlice_distinguished_density_positive_and_smooth R hI interiorTime 4).2.2.sub
      contMDiff_const
  let : SigmaCompactSpace (SliceManifold R.flow s 4) :=
    SliceManifold.sigmaCompactSpace hI (P.originalOpenPairs_nontrivial full none)
  refine ⟨sf, gradientRicciSoliton_of_dense_tensor_equation _ _ _ dense ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨hs,hi⟩ := mem_iUnion.mp hi
  obtain ⟨hn,y,rfl⟩ := mem_iUnion.mp hi
  let φ : R.flow.RegularChart := (K i).lim
  have tm : (s : ℝ) ∈ φ.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
  have sm := sf
  let p : C^∞⟮𝓡 4, SliceManifold R.flow s 4; ℝ⟯ := ⟨f,sm⟩
  let : SigmaCompactSpace
      (SliceManifold (P.originalOpenPairs ((none : Option ℕ).map σ)).flow s 4) :=
    (inferInstance : SigmaCompactSpace (SliceManifold R.flow s 4))
  let : SecondCountableTopology φ.Carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  let W : Opens φ.Carrier := ⊤
  let : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) W
  let : SigmaCompactSpace W := inferInstance
  let yy : W := ⟨y, Set.mem_univ _⟩
  apply nativeSlice_soliton_equation_at_chart_image φ tm hn p W yy _
  have eqn := P.ancient_tangent_chart_shrinker_equation full conc vanish good σ hσ (K i) W hs yy
  have membership : (s : ℝ) ∈ (K i).lim.times := interior_subset hs
  simp only [SmoothConvergence.pullFun, dite_eq_left membership, id_eq, hdim] at eqn
  exact eqn

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
