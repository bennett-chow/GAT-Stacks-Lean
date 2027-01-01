import Continuation.DiracResidualContinuity.GraphFamily
import Continuation.DiracResidualContinuity.ChiralContinuity

/-! Continuous original graph and H3 families on positive time and the original source bundle. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M}

private abbrev consumerSpinorNorm (x : M) :
    NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) :
    NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] consumerSpinorRealSpace
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance residualH3Borel : MeasurableSpace M := borel M
private local instance residualH3BorelSpace : BorelSpace M := ⟨rfl⟩
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete
variable {J : Type*} [Fintype J]
  (ζ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ζ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ζ j) ⊆ s.smoothFrameLiftCover.cover (b j))
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric
local notation "j₊" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "j₋" => HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
private local instance consumerSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle


private theorem charted_firstCountable {HC X : Type*}
    [TopologicalSpace HC] [TopologicalSpace X] [FirstCountableTopology HC]
    [ChartedSpace HC X] : FirstCountableTopology X := by
  refine ⟨?_⟩
  intro x
  rw [← (chartAt HC x).symm_map_nhds_eq (mem_chart_source HC x)]
  infer_instance

local notation "P" => Ioi (0 : ℝ) × TotalSpace S s.spinorCore.Fiber

omit [Nonempty M] in
/-- Joint smoothness of the first three original operator iterates on positive time produces
continuous actual L2 graph families and continuous original chiral H3 lifts. -/
theorem exists_continuous_positiveTime_chiralH3_family
    (R : ℝ → TotalSpace S s.spinorCore.Fiber → ∀ y : M, s.spinorCore.Fiber y)
    (hjoint : ∀ j ≤ 2,
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
          TotalSpace.mk' S z.2 (((L^[j]) (R z.1.1 z.1.2)) z.2))
        {z | 0 < z.1.1}) :
    ∃ r Φ : P → s.SmoothSpinorL2,
      Continuous r ∧ Continuous Φ ∧
      (∀ p y, s.toSpinorSection (r p) y = R p.1 p.2 y) ∧
      (∀ p y,
        let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
          s.spinCurvatureEndomorphism z (σ z)
        s.toSpinorSection (Φ p) y = s.toSpinorSection (r p) y -
          (2 : ℝ) • L (s.toSpinorSection (r p)) y + L (L (s.toSpinorSection (r p))) y) ∧
      ∃ uPos : P → W₊, ∃ uNeg : P → W₋,
        Continuous uPos ∧ Continuous uNeg ∧
        ∀ p, j₊ (uPos p) = e₊ (positiveNativeSmoothL2Projection s (r p)) ∧
          j₋ (uNeg p) = e₋ (negativeNativeSmoothL2Projection s (r p)) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : SecondCountableTopology H := I.secondCountableTopology
  let : LocallyCompactSpace (ModelProd H S) :=
    inferInstanceAs (LocallyCompactSpace (H × S))
  let : FirstCountableTopology (ModelProd H S) :=
    inferInstanceAs (FirstCountableTopology (H × S))
  let : LocallyCompactSpace (TotalSpace S s.spinorCore.Fiber) :=
    ChartedSpace.locallyCompactSpace (ModelProd H S) _
  let : FirstCountableTopology (TotalSpace S s.spinorCore.Fiber) :=
    charted_firstCountable (HC := ModelProd H S)
  let : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have hR (p : P) : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (R p.1 p.2 y)) := by
    have h := (hjoint 0 (by omega)).comp (s := univ)
      ((contMDiff_const (c := ((p.1 : ℝ), p.2))).prodMk contMDiff_id).contMDiffOn
      (fun _ _ => p.1.property)
    simp only [Function.iterate_zero_apply] at h
    rw [← contMDiffOn_univ]
    simpa only [Function.comp_def, id] using! h
  have hc (j : ℕ) (hj : j ≤ 2) :
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      Continuous (fun q : P × M => TotalSpace.mk' S q.2 (((L^[j]) (R q.1.1 q.1.2)) q.2)) := by
    have hf : Continuous (fun q : P × M => (((q.1.1 : ℝ), q.1.2), q.2)) := by fun_prop
    exact (hjoint j hj).continuousOn.comp_continuous hf (fun q => q.1.1.property)
  refine (exists_continuous_original_graph_family (s := s)
    (fun p : P => R p.1 p.2) hR hc).elim ?_
  intro r hr
  refine hr.elim ?_
  intro Φ hΦ
  refine ⟨r, Φ, hΦ.1, hΦ.2.1, hΦ.2.2.1, hΦ.2.2.2, ?_⟩
  exact exists_continuous_chiralH3_lifts_of_graph s ζ a b ha hb r Φ hΦ.2.1 hΦ.2.2.2

end Smoothability.SpinSpinCCompatibility
