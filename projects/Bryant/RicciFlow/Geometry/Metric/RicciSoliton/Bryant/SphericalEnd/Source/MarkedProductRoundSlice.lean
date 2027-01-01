/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RegularSliceShrinker
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CompactProductCylinder
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWholeSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedLengthIsometry
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples
import RicciFlow.Topology.MetricSpace.CompactProductMarking

/-! # Recognizing a physical tangent from an extended compact transverse section -/
noncomputable section
open Set Function Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Geometry Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ)}
  {B : PhysicalSourceSlabs E.toPhysicalTangentSequence}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "V" => ofConjugateHeatFlowSupport μ
local notation "D₃" => DifferentialGeometry.Topology.Morse.MorseModel 3
local notation "J₃" => 𝓘(ℝ,D₃)
variable {N : Type v} [TopologicalSpace N] [ChartedSpace D₃ N] [IsManifold J₃ ∞ N]
  [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- An extended compact simply connected transverse section determines the *whole*
round metric slice. The ambient slice supplies its own shrinker equation and its
length distance. Only the central section has to be known to be injective. -/
theorem RadiusAtlas.round_slice_of_compact_axial_marking (h : SmoothRiemannianMetric J₃ N)
    (t : Iio (0 : ℝ)) (hf : (V).flow.IsFutureContinuous)
    (j : N × ℝ → (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩) (hj : IsLocalHomeomorph j)
    (b : (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩ → ℝ) (hb : Continuous b)
    (hax : ∀ z, b (j z) = z.2) (hzero : Injective (fun x : N => j (x,0)))
    (hr : ∀ z, 0 < D.radius ⟨⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩, j z⟩)
    (hloc : ∀ z, ∀ᶠ w in 𝓝 z, edist (j z) (j w) =
      riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) z w) :
    ∃ θ : (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist t (θ x) (θ y) := by
  let : NeZero (Module.finrank ℝ (D₃ × ℝ)) :=
    ⟨by simp [DifferentialGeometry.Topology.Morse.MorseModel]⟩
  let st : (V).times := ⟨t,mem_Iic.mpr (mem_Iio.mp t.2).le⟩
  let Y := (V).flow.Slice st
  have hY : IsLengthSpace Y := D.isIntrinsic hf st
  let : PathConnectedSpace Y := ⟨⟨j (Classical.arbitrary N,0)⟩, fun x y => by
    obtain ⟨γ,_⟩ := isLengthSpace_iff.mp hY x y ⊤ (edist_lt_top _ _)
    exact ⟨γ⟩⟩
  let J : N × ℝ ≃ₜ Y :=
    (Equiv.ofBijective j
      (RicciFlow.Topology.bijective_of_compact_axial_marking j hj b hb hax hzero))
      |>.toHomeomorphOfContinuousOpen hj.continuous hj.isOpenMap
  let G := h.prod (euclideanMetric (E := ℝ))
  let Φ := (RiemannianSlice.homeomorph G).symm.trans J
  have hglob := (RiemannianSlice.isLengthSpace G).isometry_of_locally_edist_eq hY Φ
    (fun z => by
      filter_upwards [(RiemannianSlice.homeomorph G).symm.continuous.continuousAt.tendsto.eventually
        (hloc ((RiemannianSlice.homeomorph G).symm z))] with w hw
      exact hw.trans (RiemannianSlice.edist_eq G z w).symm)
  have hdist (x y : Y) : edist x y = riemannianEDistOf G (J.symm x) (J.symm y) := by
    have he := hglob ((RiemannianSlice.homeomorph G) (J.symm x))
      ((RiemannianSlice.homeomorph G) (J.symm y))
    apply Eq.trans _ (RiemannianSlice.edist_eq G
      ((RiemannianSlice.homeomorph G) (J.symm x)) ((RiemannianSlice.homeomorph G) (J.symm y)))
    simpa only [Φ,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,Homeomorph.apply_symm_apply]
      using he
  obtain ⟨k,hk⟩ := D.shrinker_of_regular_slice_marking G t J.symm hdist (fun x => by
    obtain ⟨z,rfl⟩ := J.surjective x
    exact hr z)
  obtain ⟨A,_,_,hmetric,_⟩ := compact_product_shrinker_is_round h t k hk
  let T := A.prodCongrCross (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let θ := J.symm.toEquiv.trans T.symm.toEquiv
  refine ⟨θ,fun x y => (hdist x y).trans ?_⟩
  have hd := riemannianEDistOf_pullbackMetricCross G T (θ x) (θ y)
  change riemannianEDistOf (Diffeomorph.pullbackMetricCross G T) (θ x) (θ y) =
    riemannianEDistOf G (T (T.symm (J.symm x))) (T (T.symm (J.symm y))) at hd
  rw [hmetric,T.apply_symm_apply,T.apply_symm_apply] at hd
  exact hd.symm

end BryantBlueprint.PhysicalSourceSlabs
