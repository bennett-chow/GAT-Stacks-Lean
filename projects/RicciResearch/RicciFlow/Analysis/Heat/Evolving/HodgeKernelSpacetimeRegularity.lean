/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeSpacetimeRowBundleRegularity
import RicciFlow.Analysis.Heat.Evolving.HodgeKernel
import RicciFlow.Geometry.Metric.CometricFamily

/-! Full joint spacetime regularity through both outer time endpoints of the actual Hodge kernel.
Both covector fibers and both heat times vary independently. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc a b))
  (hflow : ∀ r ∈ Icc a b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc a b) r)

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- The actual geometric kernel on every positive-gap subslab. Its values
outside the specified closed time triangle are set to zero. -/
def oneFormHeatSpacetimeKernel (r s : ℝ) (x y : M) :
    Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 1 I x :=
  if hp : a ≤ s ∧ s < r ∧ r ≤ b then
    oneFormHeatKernel g hp.2.1
      (hg.mono (prod_mono Subset.rfl (Icc_subset_Icc hp.1 hp.2.2)))
      (fun u hu x v w => (hflow u ⟨hp.1.trans hu.1, hu.2.trans hp.2.2⟩ x v w).mono
        (Icc_subset_Icc hp.1 hp.2.2)) x y
  else 0

/-- Every actual kernel pairing is jointly smooth in both heat times and
both spatial endpoints. The initial covector is raised using the actual
initial metric at the varying earlier time. -/
theorem oneFormHeatSpacetimeKernel_joint_pairing_contMDiffOn_with_endpoints
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × (ℝ × M) =>
        oneFormHeatSpacetimeKernel g hg hflow p.1.1 p.2.1 p.1.2 p.2.2 (η p.2.2)
          (fun _ => X p.1.2)) {p | a ≤ p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ b} := by
  let U : Set ((ℝ × M) × (ℝ × M)) := {p | a ≤ p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ b}
  have hbase : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) I ∞
      (fun p : (ℝ × M) × (ℝ × M) => p.2.2) := contMDiff_snd.snd
  have hmap : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      (((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I) ∞
      (fun p : (ℝ × M) × (ℝ × M) => ((p.1, p.2.1), p.2.2)) :=
    (contMDiff_fst.prodMk contMDiff_snd.fst).prodMk contMDiff_snd.snd
  have hrow := (oneFormHeatSpacetimeRow_joint_bundle_contMDiffOn_with_endpoints g hg hflow X).comp
    hmap.contMDiffOn (s := U) (fun _ hp => hp)
  have hpair : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : (ℝ × M) × (ℝ × M) => (p.2.2, p.2.1)) :=
    contMDiff_snd.snd.prodMk contMDiff_snd.fst
  have hsharp := (RicciFlow.Geometry.Metric.inverseMetricSharpFib_jointContMDiffOn g hg).comp
    hpair.contMDiffOn (s := U) (fun _ hp =>
      ⟨mem_univ _, ⟨hp.1, hp.2.1.le.trans hp.2.2⟩⟩)
  have hη := η.contMDiff.comp_contMDiffOn (hbase.contMDiffOn (s := U))
  have hsharpη := hsharp.clm_bundle_apply hη
  have heval : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × (ℝ × M) =>
        oneFormHeatSpacetimeRow g hg hflow X (p.1, p.2.1) p.2.2
          (fun _ => inverseMetricSharpFib (g p.2.1) p.2.2 (η p.2.2))) U := by
    intro p hp
    exact DifferentialGeometry.TensorMultilinear.contMDiffWithinAt_section_apply_base
      (I := I) (IP := (𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      1 (fun p : (ℝ × M) × (ℝ × M) => p.2.2) hbase.contMDiffAt.contMDiffWithinAt
      (fun p => oneFormHeatSpacetimeRow g hg hflow X (p.1, p.2.1) p.2.2)
      (hrow p hp) (fun _ p => inverseMetricSharpFib (g p.2.1) p.2.2 (η p.2.2))
      (fun _ => hsharpη p hp)
  apply heval.congr
  intro p hp
  have htri : a ≤ p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ b :=
    ⟨hp.1, hp.2.1, hp.2.2⟩
  rw [oneFormHeatSpacetimeKernel, dite_eq_left htri, oneFormHeatKernel_apply,
    inner0S_one_eq_eval_sharp_right, cotangentToDual_apply,
    oneFormHeatSpacetimeRow, dite_eq_left htri]
  rfl

/-- Interior restriction of the full positive-gap kernel pairing regularity theorem. -/
theorem oneFormHeatSpacetimeKernel_joint_pairing_contMDiffOn
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × (ℝ × M) =>
        oneFormHeatSpacetimeKernel g hg hflow p.1.1 p.2.1 p.1.2 p.2.2 (η p.2.2)
          (fun _ => X p.1.2)) {p | a < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 < b} := by
  exact (oneFormHeatSpacetimeKernel_joint_pairing_contMDiffOn_with_endpoints g hg hflow X η).mono
    (fun _ hp => ⟨hp.1.le, hp.2.1, hp.2.2.le⟩)

/-- The kernel applied to smooth initial covector data is jointly smooth
as an actual terminal covector in all spacetime variables. -/
theorem oneFormHeatSpacetimeKernel_joint_bundle_apply_contMDiffOn_with_endpoints
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p : (ℝ × M) × (ℝ × M) => (⟨p.1.2,
        oneFormHeatSpacetimeKernel g hg hflow p.1.1 p.2.1 p.1.2 p.2.2 (η p.2.2)⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x)))
      {p | a ≤ p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ b} := by
  have hb : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) I ∞
      (fun p : (ℝ × M) × (ℝ × M) => p.1.2) := contMDiff_fst.snd
  intro p hp
  apply RicciFlow.Geometry.Bundle.contMDiffWithinAt_covectorAlongMap_of_apply
    (I := I) (J := (𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
    (fun p : (ℝ × M) × (ℝ × M) => p.1.2) _ p hp hb.contMDiffAt.contMDiffWithinAt
  intro X
  exact (oneFormHeatSpacetimeKernel_joint_pairing_contMDiffOn_with_endpoints g hg hflow X η p hp)

/-- Interior restriction of the full positive-gap bundle kernel regularity theorem. -/
theorem oneFormHeatSpacetimeKernel_joint_bundle_apply_contMDiffOn
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p : (ℝ × M) × (ℝ × M) => (⟨p.1.2,
        oneFormHeatSpacetimeKernel g hg hflow p.1.1 p.2.1 p.1.2 p.2.2 (η p.2.2)⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x)))
      {p | a < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 < b} := by
  exact (oneFormHeatSpacetimeKernel_joint_bundle_apply_contMDiffOn_with_endpoints g hg hflow η).mono
    (fun _ hp => ⟨hp.1.le, hp.2.1, hp.2.2.le⟩)

/-- Full local operator-coordinate smoothness of the actual geometric Hodge
kernel for a≤s<t≤b, with both fibers and both times varying. Time derivatives
at the outer endpoints are within the specified positive-gap triangle. -/
theorem oneFormHeatSpacetimeKernel_coordinates_contMDiffWithinAt
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun p : (ℝ × M) × (ℝ × M) => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun z : M => Tensor0SSpace 1 I z)
        (Tensor0SModel 1 ℝ E) (fun z : M => Tensor0SSpace 1 I z)
        y p.2.2 x p.1.2
          (oneFormHeatSpacetimeKernel g hg hflow p.1.1 p.2.1 p.1.2 p.2.2))
      {p | a ≤ p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ b} ((t, x), (s, y)) := by
  have ha : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) I ∞
      (fun p : (ℝ × M) × (ℝ × M) => p.2.2) := contMDiff_snd.snd
  have hb : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) I ∞
      (fun p : (ℝ × M) × (ℝ × M) => p.1.2) := contMDiff_fst.snd
  apply RicciFlow.Geometry.Bundle.contMDiffWithinAt_kernelCoordinates_of_apply
    (I := I) (J := (𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun z : M => Tensor0SSpace 1 I z)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun z : M => Tensor0SSpace 1 I z)
    (fun p : (ℝ × M) × (ℝ × M) => p.2.2) (fun p : (ℝ × M) × (ℝ × M) => p.1.2)
    {p | a ≤ p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ b}
    ((t, x), (s, y)) ⟨has, hst, htb⟩
    ha.contMDiffAt.contMDiffWithinAt hb.contMDiffAt.contMDiffWithinAt
    (fun p => oneFormHeatSpacetimeKernel g hg hflow p.1.1 p.2.1 p.1.2 p.2.2)
  intro η
  exact (oneFormHeatSpacetimeKernel_joint_bundle_apply_contMDiffOn_with_endpoints g hg hflow η
    ((t, x), (s, y)) ⟨has, hst, htb⟩)

/-- Restriction to the open time triangle gives ordinary smoothness at each point. -/
theorem oneFormHeatSpacetimeKernel_coordinates_contMDiffAt
    {s t : ℝ} (has : a < s) (hst : s < t) (htb : t < b) (x y : M) :
    ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E) ∞
      (fun p : (ℝ × M) × (ℝ × M) => ContinuousLinearMap.inCoordinates
        (Tensor0SModel 1 ℝ E) (fun z : M => Tensor0SSpace 1 I z)
        (Tensor0SModel 1 ℝ E) (fun z : M => Tensor0SSpace 1 I z)
        y p.2.2 x p.1.2
          (oneFormHeatSpacetimeKernel g hg hflow p.1.1 p.2.1 p.1.2 p.2.2)) ((t, x), (s, y)) := by
  have hs : Continuous (fun p : (ℝ × M) × (ℝ × M) => p.2.1) := by fun_prop
  have ht : Continuous (fun p : (ℝ × M) × (ℝ × M) => p.1.1) := by fun_prop
  have hU : IsOpen {p : (ℝ × M) × (ℝ × M) |
      a < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 < b} :=
    (isOpen_lt continuous_const hs).inter
      ((isOpen_lt hs ht).inter (isOpen_lt ht continuous_const))
  exact ((oneFormHeatSpacetimeKernel_coordinates_contMDiffWithinAt g hg hflow
    has.le hst htb.le x y).mono
      (show {p : (ℝ × M) × (ℝ × M) | a < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 < b} ⊆
        {p | a ≤ p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ b} from
          fun _ hp => ⟨hp.1.le, hp.2.1, hp.2.2.le⟩)).contMDiffAt
            (hU.mem_nhds ⟨has, hst, htb⟩)

end RicciFlow.Analysis.Heat.Evolving
