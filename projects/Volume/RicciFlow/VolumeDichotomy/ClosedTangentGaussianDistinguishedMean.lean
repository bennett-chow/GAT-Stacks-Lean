/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGaussianDistinguishedMean
import RicciFlow.VolumeDichotomy.ClosedAncientUnitDistinguishedSoliton
import RicciFlow.VolumeDichotomy.ClosedEuclideanSliceGaussianRigidity
import RicciFlow.VolumeDichotomy.ClosedNativeNonterminalDensityMeasure
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarTangentShrinkingSlices

/-! # Identifying the actual distinguished potential mean on the Euclidean unit tangent slice -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On a regular Euclidean unit slice of an actual selfsimilar closed limit, the
distinguished potential has Gaussian mean two with respect to the original probability. -/
theorem distinguished_unit_mean_of_regular_euclidean_slice
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (hpole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (future : Q.flow.IsFutureContinuous) :
    let τ : Q.times := ⟨-1,full.ge (by norm_num)⟩
    (∀ x : Q.flow.Slice τ, Q.flow.IsRegularPoint ⟨τ,x⟩) →
    (Q.flow.Slice τ ≃ᵢ EuclideanSpace ℝ (Fin 4)) →
      (∫ y, distinguishedUnitPotential 4 full y ∂(Q.conjugate.probability τ)) = 2 := by
  intro τ regular euclidean
  let A := P.originalOpenPairs none
  have times := P.originalOpenPairs_times full none
  let s : A.times := ⟨-1,times.ge (by change (-1 : ℝ) < 0; norm_num)⟩
  let hI := (P.original_strict_past_setting full (dim.symm ▸ conc)).ordConnected_times none
  have non := P.originalOpenPairs_nontrivial full none
  have op : IsOpen A.times := times.symm ▸ isOpen_Iio
  have ht : (s : ℝ) ∈ interior A.times := mem_interior_iff_mem_nhds.mpr (op.mem_nhds s.2)
  have left (t : A.times) : IsLeftAccumulationTime A.times t :=
    isLeftAccumulationTime_of_isOpen op t.2
  have localDim (x : A.flow.Slice s) : A.flow.HasLocalDimension ⟨s,x⟩ 4 := by
    have reg := (isRegularPoint_restrict_iff (F := Q.flow)
      (inter_subset_right : A.times ⊆ Q.times) hI (op.preimage continuous_subtype_val)
      left ⟨s,x⟩).mpr (regular x)
    obtain ⟨φ,nb,⟨⟨y,st⟩,hit⟩⟩ := reg
    have time : (st : ℝ) = s := congrArg (fun z : A.flow.SpaceTime => (z.time : ℝ)) hit
    exact ⟨φ,Closing.original_native_regular_chart_dim_four P dim full hpole conc h17 hthree
      φ y s ⟨time ▸ st.2,nb⟩,nb,⟨(y,st),hit⟩⟩
  have intrinsic := P.original_negative_slice_intrinsic full (dim.symm ▸ conc)
    future τ (by change (-1 : ℝ) < 0; norm_num)
  let R := goodSliceRealization A.flow hI non s.2 4 (Classical.choice (A.nonempty_slice s))
    localDim intrinsic
  let : ConnectedSpace R.model.M := R.connectedSpace intrinsic
  let : SigmaCompactSpace (SliceManifold A.flow (-1) 4) := SliceManifold.sigmaCompactSpace hI non
  let μ := (A.conjugate.probability s : Measure (A.flow.Slice s))
  let : IsProbabilityMeasure μ := inferInstance
  let e : R.model.M ≃ᵐ A.flow.Slice s := R.measurableEquiv
  let F := distinguishedUnitPotential 4 full
  obtain ⟨sf,sol⟩ := P.ancient_unit_slice_distinguished_soliton_equation dim full hpole conc
    h17 hthree vanish good
  let f : C^∞⟮𝓡 4,R.model.M; ℝ⟯ := ⟨F ∘ e,sf⟩
  let S : ShrinkerSliceRealization (I := 𝓡 4) (Q.flow.Slice τ) :=
    { toRiemannianSliceRealization := R, potential := f, sigma := 1, sigma_pos := one_pos,
      soliton := sol }
  have gaussian := S.gaussian_of_euclidean_isometry euclidean
  let k (x : SliceManifold A.flow (-1) 4) :=
    nonterminalDensity hI A.conjugate (x : A.flow.regularPart)
  have pos := (nativeSlice_distinguished_density_positive_and_smooth A hI ht 4).1
  have dens (x : R.model.M) : k x = (4 * Real.pi) ^ (-(Module.finrank ℝ
      (EuclideanSpace ℝ (Fin 4)) : ℝ) / 2) * Real.exp (-f x) := by
    have fv : f x = -Real.log (k x) - (4 : ℝ)/2 * Real.log (4 * Real.pi) := by
      change -Real.log (nonterminalDensity hI A.conjugate ⟨s,SliceManifold.toSlice s.2 x⟩) - _ = _
      rw [SliceManifold.mk_toSlice s.2 x]
      norm_num [k]
    rw [fv,Real.rpow_def_of_pos (by positivity),← Real.exp_add]
    apply (Real.exp_log (show 0 < k x from pos x)).symm.trans
    apply congrArg Real.exp
    simp only [finrank_euclideanSpace_fin,Nat.cast_ofNat]
    ring
  have beforeEnd : ¬ IsGreatest A.times (s : ℝ) := by
    intro top
    have later := top.2 (times.ge (show -(1/2 : ℝ) ∈ Iio 0 by norm_num))
    change -(1/2 : ℝ) ≤ -1 at later
    linarith
  have densityMeasure := comap_toSlice_nonterminal_density hI non A.conjugate s.2 beforeEnd 4
  let V := riemannianVolumeMeasure (𝓡 4) R.model.M R.model.metric
  have transport : μ.map e.symm = V.withDensity (fun x => ENNReal.ofReal (k x)) :=
    e.map_symm.trans densityMeasure
  have prob : IsProbabilityMeasure (μ.map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) e.symm.measurable.aemeasurable).2 inferInstance
  have mean := gaussian_distinguished_potential_mean_of_probability R.model.metric f gaussian k
    dens (transport ▸ prob)
  rw [← transport] at mean
  have pull := e.symm.measurableEmbedding.integral_map (μ := μ) (fun x : R.model.M => f x)
  have value := pull.symm.trans mean
  have values (y : A.flow.Slice s) : f (e.symm y) = F y := congrArg F (e.apply_symm_apply y)
  change (∫ y : A.flow.Slice s, F y ∂μ) = 2
  simpa only [values,finrank_euclideanSpace_fin,Nat.cast_ofNat,
    show (4:ℝ)/2=2 by norm_num] using value

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
