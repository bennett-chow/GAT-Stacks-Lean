/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelOpenOverlapWithNativeSlice
import RicciFlow.VolumeDichotomy.ClosedAncientUnitDistinguishedSoliton
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryCalibrationTransport
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # The original distinguished potential on the regular overlap of a unit metric model -/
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

/-- The unit distinguished potential is smooth and has trace Δf = 2 − R on the
part of any prescribed metric model lying over the actual four-dimensional regular
slice. Values assigned outside that regular slice play no role in the identity. -/
theorem original_unit_distinguished_trace_on_metric_model
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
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
      ∀ x, j x ∈ range e → ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (F ∘ j) x ∧
        laplacian (LeviCivita M.metric) M.metric (F ∘ j) x = 2 - metricScalarAt M.metric x := by
  intro R s e M j hj distances F agree x hx
  obtain ⟨w,hw⟩ := hx
  let : Nonempty (SliceManifold R.flow s 4) := ⟨w⟩
  let ord := (P.original_strict_past_setting full (hdim.symm ▸ conc)).ordConnected_times none
  let : SigmaCompactSpace (SliceManifold R.flow s 4) :=
    SliceManifold.sigmaCompactSpace ord (P.originalOpenPairs_nontrivial full none)
  let emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := R.flow) s.2
    (by decide : 4 ≠ 0)
  let U : Opens M.M := ⟨j ⁻¹' range e,emb.isOpen_range.preimage hj.continuous⟩
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  let y : U := ⟨x,⟨w,hw⟩⟩
  let g := SliceManifold.metric R.flow s 4
  let f (z : SliceManifold R.flow s 4) := distinguishedUnitPotential (Q := Q) 4 full (e z)
  obtain ⟨sm,sol⟩ := P.ancient_unit_slice_distinguished_soliton_equation
    hdim full pole conc h17 hthree vanish good
  obtain ⟨k,hk,same,pull⟩ := metric_model_pullback_from_native_regular_slice R.flow s
    (by decide : 0 < 4) M j hj distances
  let inc := (Subtype.val : U → M.M)
  have hi := isLocalDiffeomorph_subtype_val (I := 𝓡 4) U
  have atNative (z : SliceManifold R.flow s 4) : F (e z) = f z := agree z
  have feq : (F ∘ j) ∘ inc = f ∘ k := funext fun z =>
    (congrArg F (same z).symm).trans (atNative (k z))
  have smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ (F ∘ j) U := by
    intro z hz
    let v : U := ⟨z,hz⟩
    exact (Closing.contMDiffAt_target_of_local_diffeomorph_source_germ (hi v)
      (Filter.EventuallyEq.of_eq feq.symm) ((sm.comp hk.contMDiff).contMDiffAt)).contMDiffWithinAt
  refine ⟨smooth.contMDiffAt (U.isOpen.mem_nhds y.2),?_⟩
  have lv := laplacian_localPull_of_contMDiffOn M.metric inc hi U.isOpen smooth y y.2
  rw [localPullMetric_subtype_val,feq,← pull] at lv
  have lap : laplacian (LeviCivita M.metric) M.metric (F ∘ j) x =
      laplacian (LeviCivita g) g f (k y) := lv.symm.trans (laplacian_localPull g k hk ⟨f,sm⟩ y)
  have cv := metricScalarAt_localPull g k hk y
  rw [pull,metricScalarAt_restrictOpen] at cv
  have tr := gradientRicciSoliton_trace sol (k y)
  rw [← laplacian_levi_eq g sm] at tr
  norm_num [s,finrank_euclideanSpace_fin] at tr
  change metricScalarAt g (k y) + laplacian (LeviCivita g) g f (k y) = 2 at tr
  rw [lap,show metricScalarAt M.metric x = metricScalarAt g (k y) from cv]
  linarith only [tr]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
