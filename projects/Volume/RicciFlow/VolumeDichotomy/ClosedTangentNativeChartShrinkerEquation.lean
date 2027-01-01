/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeChartShrinkerTransfer
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDensityPotential
import RicciFlow.VolumeDichotomy.ClosedOriginalConvergenceChartDimension
import RicciFlow.VolumeDichotomy.ClosedTangentRegularShrinkerEquation
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDensityRestriction

/-! # The ambient soliton equation at the image of an original tangent chart -/
noncomputable section
open Set Function Filter TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- At the literal image of each chart point, the native metric and the potential of the
ambient distinguished probability satisfy the shrinking equation at the original age. -/
theorem tangent_native_chart_shrinker_equation (full : Q.times = Iic 0)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (y : K.lim.Carrier) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hQ : Q.times.OrdConnected := full.symm ▸ ordConnected_Iic
    let n := Module.finrank ℝ E
    let g := SliceManifold.metric Q.flow t n
    let f (x : SliceManifold Q.flow t n) := -Real.log (nonterminalDensity hQ Q.conjugate
      (x : Q.flow.regularPart)) - (n : ℝ) / 2 * Real.log (4 * Real.pi * (0 - t))
    ∃ x : SliceManifold Q.flow t n,
      ((x : Q.flow.regularPart) : Q.flow.SpaceTime) =
        (Q.flow.restrictSpaceTimeEquiv (inter_subset_right : R.times ⊆ Q.times)
          (K.lim.toSpaceTime (y,⟨t,interior_subset ht⟩))).val ∧
      metricRicciAt g x + hessTensorAt g f x = (1 / (2 * (0 - t))) • metricTensor0S g x := by
  intro R hQ n g f
  have op : IsOpen R.times := (times none).symm ▸ isOpen_Ioo
  have left (s : R.times) : IsLeftAccumulationTime R.times s :=
    isLeftAccumulationTime_of_isOpen op s.property
  let φ := K.lim.liftTimeRestrictionOfLeftAccumulation (F := Q.flow)
    (hJI := (inter_subset_right : R.times ⊆ Q.times)) (op.preimage continuous_subtype_val) left
  have htφ : t ∈ φ.openTimes :=
    ⟨interior_subset ht, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
  have strict : t < 0 := ((times none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have dim : φ.dim = n := P.original_window_convergence_chart_dimension times σ hσ K
    (interior_subset ht) strict y
  have nontriv : Q.times.Nontrivial := full.symm ▸
    (show (Iic (0 : ℝ)).Nontrivial from ⟨-1,by norm_num,0,by norm_num,by norm_num⟩)
  let : SigmaCompactSpace (SliceManifold Q.flow t n) := SliceManifold.sigmaCompactSpace hQ nontriv
  let : SecondCountableTopology K.lim.Carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  let W : Opens K.lim.Carrier := ⊤
  let : LocallyCompactSpace W :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) W
  let : SigmaCompactSpace W := inferInstance
  let V : Opens φ.Carrier := ⊤
  let : SigmaCompactSpace V := (inferInstance : SigmaCompactSpace W)
  let e (z : V) := φ.toSliceManifold htφ dim z.val
  have hti : t ∈ interior Q.times := by simpa only [full, interior_Iic, mem_Iio] using strict
  have sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f :=
    (nativeSlice_distinguished_density_positive_and_smooth Q hQ hti n).2.2.sub contMDiff_const
  let potential : C^∞⟮𝓡 n, SliceManifold Q.flow t n; ℝ⟯ := ⟨f,sm⟩
  let yy : V := ⟨y,Set.mem_univ _⟩
  refine ⟨e yy, rfl, ?_⟩
  apply nativeSlice_soliton_equation_at_chart_image φ htφ dim potential V yy _
  let hR : R.times.OrdConnected := (times none).symm ▸ ordConnected_Ioo
  let v := pullFun K.lim id (nonterminalDensity hR R.conjugate)
  let p (z : W) := -Real.log (v (t,z.val)) - (n : ℝ) / 2 * Real.log (4 * Real.pi * (0 - t))
  have eqp : potential ∘ e = p := by
    funext z
    have d := P.original_window_distinguished_density_eq_ambient full hb (times none) σ K ht z.val
    dsimp only [v,p,SmoothConvergence.pullFun,Function.comp_apply]
    rw [dite_eq_left (interior_subset ht)]
    exact congrArg (fun k => -Real.log k - (n : ℝ) / 2 * Real.log (4 * Real.pi * (0 - t))) d.symm
  change metricRicciAt _ yy + hessTensorAt _ (potential ∘ e) yy = _
  rw [eqp]
  exact P.tangent_regular_chart_shrinker_equation vanish good hb times σ hσ K W ht
    ⟨y, Set.mem_univ _⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
