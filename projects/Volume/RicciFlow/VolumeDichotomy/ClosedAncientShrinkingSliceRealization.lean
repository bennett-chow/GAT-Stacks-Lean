/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientTangentShrinkerEquation
import RicciFlow.VolumeDichotomy.ClosedFullMassDenseNativeAtlas
import RicciFlow.VolumeDichotomy.ClosedNativeChartShrinkerTransfer
import RicciFlow.VolumeDichotomy.ClosedTangentShrinkingSliceFromDenseCharts

/-! # Shrinking realization of an entirely regular intrinsic slice of the selected tangent -/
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

/-- The actual closed-row defect and the full-mass comparison atlas give a complete
shrinking realization on every intrinsic slice with spacetime-regular points of dimension four. -/
theorem ancient_shrinking_slice_of_selfsimilar_rows
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (hpole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (s : (P.originalOpenPairs none).times)
    (intrinsic : (P.originalOpenPairs none).flow.IsIntrinsicAt s)
    (dim : ∀ x : (P.originalOpenPairs none).flow.Slice s,
      (P.originalOpenPairs none).flow.HasLocalDimension ⟨s,x⟩ 4) :
    Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (Q.flow.Slice ⟨s,s.2.2⟩)) := by
  let R := P.originalOpenPairs none
  let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
  let hI := (P.original_strict_past_setting full conc).ordConnected_times none
  have op : IsOpen R.times := (P.originalOpenPairs_times full none).symm ▸ isOpen_Iio
  have ht := op.mem_nhds s.property
  have interiorTime : (s : ℝ) ∈ interior R.times := mem_interior_iff_mem_nhds.mpr ht
  have age : 0 < 0 - (s : ℝ) := sub_pos.mpr s.2.1
  obtain ⟨σ,hσ,ι,_,K,_,_,_,mass⟩ :=
    P.exists_original_atlas_of_full_mass_for_every_later_pole hdim full hpole hH h17 hthree
  have dense := P.dense_original_atlas_slice_of_unit_mass hdim σ K s (mass ⟨s,s.2.1⟩).1
  let q := Classical.choice (R.nonempty_slice s)
  apply shrinkingSliceRealization_of_dense_distinguished_soliton_equation R hI
    (P.originalOpenPairs_nontrivial full none) interiorTime 4 q dim intrinsic age dense
  let f (x : SliceManifold R.flow s 4) := -Real.log (nonterminalDensity hI R.conjugate
    (x : R.flow.regularPart)) - (4 : ℝ) / 2 * Real.log (4 * Real.pi * (0 - s))
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨hs,hi⟩ := mem_iUnion.mp hi
  obtain ⟨hn,y,rfl⟩ := mem_iUnion.mp hi
  let φ : R.flow.RegularChart := (K i).lim
  have tm : (s : ℝ) ∈ φ.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
  have sm : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f :=
    (nativeSlice_distinguished_density_positive_and_smooth R hI interiorTime 4).2.2.sub
      contMDiff_const
  let p : C^∞⟮𝓡 4, SliceManifold R.flow s 4; ℝ⟯ := ⟨f,sm⟩
  let : SigmaCompactSpace (SliceManifold R.flow s 4) :=
    SliceManifold.sigmaCompactSpace hI (P.originalOpenPairs_nontrivial full none)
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
