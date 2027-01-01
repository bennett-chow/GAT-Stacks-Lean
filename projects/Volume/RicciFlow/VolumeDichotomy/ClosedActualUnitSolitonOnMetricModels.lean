/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelOpenOverlapWithNativeSlice
import RicciFlow.VolumeDichotomy.ClosedAncientUnitDistinguishedSoliton
import RicciFlow.VolumeDichotomy.ClosedSolitonFromDenseIsometricOpenOverlap
import RicciFlow.VolumeDichotomy.ClosedOriginalIntrinsicDistanceOnStableAtlas
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # The original soliton tensor on a complete unit-slice metric chart -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold Topology ContDiff

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The unit-slice distinguished potential solves the full shrinking soliton equation on
a prescribed metric model as soon as its pullback there is smooth. The open isometry
and density used in passing the tensor equation to all points are constructed from
the same physical slice. -/
theorem original_unit_distinguished_soliton_on_metric_model
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    let R := P.originalOpenPairs none
    let s : R.times := ⟨-1,show (-1 : ℝ) < 0 by norm_num,full.ge (by norm_num)⟩
    let e := SliceManifold.toSlice (F := R.flow) (n := 4) s.2
    ∀ (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → R.flow.Slice s)
      (_ : Topology.IsOpenEmbedding j)
      (_ : ∀ x : M.M, ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
        edist (j a) (j b) = riemannianEDistOf M.metric a b)
      (F : R.flow.Slice s → ℝ)
      (_ : ∀ z, F (e z) = distinguishedUnitPotential (Q := Q) 4 full (e z)),
      ∀ smF : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (F ∘ j),
        gradientRicciSoliton M.metric ⟨F ∘ j,smF⟩ 1 := by
  intro R s e M j hj distances F agree smF
  obtain ⟨σ,_,ι,_,K,_,_,_,iso⟩ := P.exists_original_isometric_atlas_of_full_heat_mass
    full hdim pole conc future h17 hthree
  let s' : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  let V := P.originalAtlasSliceDomain σ K (-1) 4
  have dn : Dense (range e) := (iso s').1.mono (show
      range (fun x : V => e x.val) ⊆ range e from fun _ ⟨x,hx⟩ => ⟨x.val,hx⟩)
  let : Nonempty (R.flow.Slice s) := ⟨j M.basepoint⟩
  obtain ⟨_,w,_⟩ := dn.nonempty
  let : Nonempty (SliceManifold R.flow s 4) := ⟨w⟩
  let ord := (P.original_strict_past_setting full (hdim.symm ▸ conc)).ordConnected_times none
  let : SigmaCompactSpace (SliceManifold R.flow s 4) :=
    SliceManifold.sigmaCompactSpace ord (P.originalOpenPairs_nontrivial full none)
  let emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := R.flow) s.2
    (by decide : 4 ≠ 0)
  let U : Opens M.M := ⟨j ⁻¹' range e,emb.isOpen_range.preimage hj.continuous⟩
  let g := SliceManifold.metric R.flow s 4
  let f (z : SliceManifold R.flow s 4) := distinguishedUnitPotential (Q := Q) 4 full (e z)
  obtain ⟨sm,sol⟩ := P.ancient_unit_slice_distinguished_soliton_equation
    hdim full pole conc h17 hthree vanish good
  obtain ⟨k,hk,same,pull⟩ := metric_model_pullback_from_native_regular_slice R.flow s
    (by decide : 0 < 4) M j hj distances
  have atNative (z : SliceManifold R.flow s 4) : F (e z) = f z := agree z
  let : SecondCountableTopology M.M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) _
  let : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) U
  let : SigmaCompactSpace U := inferInstance
  have solOne : gradientRicciSoliton g ⟨f,sm⟩ (1 / (1 : ℝ)) := by simpa only [div_one] using sol
  simpa only [div_one] using gradientRicciSoliton_from_dense_isometric_open_overlap
    M.metric g ⟨F ∘ j,smF⟩ ⟨f,sm⟩ 1 solOne U (dn.preimage hj.isOpenMap) k hk pull
    (fun z => (congrArg F (same z).symm).trans (atNative (k z)))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
