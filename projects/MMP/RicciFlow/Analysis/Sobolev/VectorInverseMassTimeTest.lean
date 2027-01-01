/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1CountableCore
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Classical
import DifferentialGeometry.Bundle.PartialMfderiv.TimeDerivative
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.SmoothCoreMultiplier
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.CovectorDerivative
import RicciFlow.Analysis.Sobolev.VectorH1CovariantGraph
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative
import DifferentialGeometry.Geometry.Connection.ConnectionForm

/-! # Actual inverse moving-mass tests in native time H1 -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
section
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Actual derivative fields and the unique native time H1 path of the original family. -/
def compactVectorTimeH1Contract (g : SmoothRiemannianMetric I M)
    (U : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    {T : ℝ} (hT : 0 < T) : Prop :=
  ∃ V : Icc (0 : ℝ) T → compactlySupportedSmoothTangentSections (I := I) (M := M),
    (∀ t x, (V t).val x = deriv (fun r => (U r).val x) t) ∧
    ∃! z : timeH1 (TensorH1Compl g 1 0) T,
      z.initial = compactVectorToH1 g (U 0) ∧
      (∀ t : Icc (0 : ℝ) T, z.toFun t = compactVectorToH1 g (U t)) ∧
      (z.deriv =ᵐ[timeMeasure T]
        fun r => compactVectorToH1 g (V (projIcc 0 T hT.le r)))

/-- The actual inverse mass test, in native time H1, identifies the fixed-reference pairing. -/
def vectorInverseMassTimeTestContract (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {c T C : ℝ} (hT : 0 < T)
    (hb : ∀ r ∈ Icc (c - T) c,
      CheegerGromovCompactness.MetricUniformEquivalentOn (univ : Set M) q (g r) C) : Prop :=
  ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
    ∃ W : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ r x, (W r).val x = Pro.MovingMass.vecCoefficient (g (c - r)) q x (X.val x)) ∧
      (∀ r, tsupport ((W r).val : ∀ x, TangentSpace I x) =
        tsupport (X.val : ∀ x, TangentSpace I x)) ∧
      compactVectorTimeH1Contract q W hT ∧
      ∀ (t : Icc (0 : ℝ) T) (a : TensorL2 1 0 q),
        vectorL2FamilyMass q g hb
          ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
          a (compactVectorToL2 q (W t)) = ⟪a, compactVectorToL2 q X⟫_ℝ

end

private abbrev TangentHomBundle := TotalSpace (E →L[ℝ] E)
  (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_homPairing {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M) {b : X → M} (hb : Continuous b)
    {A B : ∀ z, TangentSpace I (b z) →L[ℝ] TangentSpace I (b z)}
    (hA : Continuous (fun z => (⟨b z, A z⟩ : TangentHomBundle (I := I) (M := M))))
    (hB : Continuous (fun z => (⟨b z, B z⟩ : TangentHomBundle (I := I) (M := M)))) :
    Continuous (fun z => (MetricFiberData.hom (tangentMetricData g (b z)).metric
      (tangentMetricData g (b z)).metric).inner (A z).toLinearMap (B z).toLinearMap) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let G := Bundle.homContMDiffRiemannianMetric (IB := I) (n := ∞)
    (FU := E) (FV := E) (TangentSpace I : M → Type _) (TangentSpace I : M → Type _)
  have hm := G.contMDiff.continuous.comp hb
  have ht := Continuous.clm_bundle_apply₂ (𝕜 := ℝ)
    (F₁ := E →L[ℝ] E) (F₂ := E →L[ℝ] E) (F₃ := ℝ)
    (E₁ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
    (E₃ := Bundle.Trivial M ℝ) (b := b) hm hA hB
  have h := continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp ht)
  apply h.congr
  intro z
  change G.inner (b z) (A z) (B z) = _
  change G.toRiemannianMetric.inner (b z) (A z) (B z) = _
  rw [Bundle.homContMDiffRiemannianMetric_toRiemannianMetric,
    Bundle.homRiemannianMetric_eq_metricFiberData]
  exact MetricFiberData.hom_inner_congr
    (tangentMetricData g (b z)).metric (tangentMetricData g (b z)).metric
    (MetricFiberData.ofInnerProductSpace (F := TangentSpace I (b z)))
    (MetricFiberData.ofInnerProductSpace (F := TangentSpace I (b z)))
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) (fun _ _ => rfl) (fun _ _ => rfl)
    (A z).toLinearMap (B z).toLinearMap

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_metricPairing {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M) {b : X → M} (hb : Continuous b)
    {v w : ∀ z, TangentSpace I (b z)}
    (hv : Continuous (fun z => (⟨b z, v z⟩ : TangentBundle I M)))
    (hw : Continuous (fun z => (⟨b z, w z⟩ : TangentBundle I M))) :
    Continuous (fun z => g.inner (b z) (v z) (w z)) := by
  have hm := g.contMDiff.continuous.comp hb
  have ht := Continuous.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (b := b) hm hv hw
  exact continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp ht)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma coreDerivative_zero_off (g : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M))
    {K : Set M} (hs : tsupport (U.val : ∀ x, TangentSpace I x) ⊆ K)
    {x : M} (hx : x ∉ K) : (LeviCivita g).toFun U.val x = 0 := by
  have hn : (tsupport (U.val : ∀ x, TangentSpace I x))ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds (fun h => hx (hs h))
  have he : ∀ᶠ y in 𝓝 x, U.val y = (0 : TangentSpace I y) := by
    filter_upwards [hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hc := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    U.val.mdifferentiableAt
    (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯).mdifferentiableAt Filter.univ_mem he
  exact hc.trans ((LeviCivita g).isCovariantDerivativeOnUniv.zero (by trivial))

private lemma continuous_coreInner {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M)
    (U : X → compactlySupportedSmoothTangentSections (I := I) (M := M))
    {k : Set M} (hk : IsCompact k)
    (hs : ∀ t, tsupport ((U t).val : ∀ x, TangentSpace I x) ⊆ k)
    (hU : Continuous (fun p : X × M => (⟨p.2, (U p.1).val p.2⟩ : TangentBundle I M)))
    (hD : Continuous (fun p : X × M =>
      (⟨p.2, (LeviCivita g).toFun (U p.1).val p.2⟩ :
        TangentHomBundle (I := I) (M := M)))) :
    Continuous (fun p : X × X =>
      ⟪compactVectorToH1 g (U p.1), compactVectorToH1 g (U p.2)⟫_ℝ) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hm : Continuous (fun p : (X × X) × M =>
      g.inner p.2 ((U p.1.1).val p.2) ((U p.1.2).val p.2)) :=
    continuous_metricPairing g continuous_snd
      (hU.comp (continuous_fst.fst.prodMk continuous_snd))
      (hU.comp (continuous_fst.snd.prodMk continuous_snd))
  have hd : Continuous (fun p : (X × X) × M =>
      (MetricFiberData.hom (tangentMetricData g p.2).metric
        (tangentMetricData g p.2).metric).inner
        ((LeviCivita g).toFun ((U p.1.1).val) p.2).toLinearMap
        ((LeviCivita g).toFun ((U p.1.2).val) p.2).toLinearMap) :=
    continuous_homPairing g continuous_snd
      (hD.comp (continuous_fst.fst.prodMk continuous_snd))
      (hD.comp (continuous_fst.snd.prodMk continuous_snd))
  have him := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M g) (s := Set.univ)
    (f := fun (p : X × X) x =>
      g.inner x ((U p.1).val x) ((U p.2).val x)) hk hm.continuousOn
    (fun p x _ hx => by
      have hz : (U p.1).val x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (hs p.1 h))
      simp only [hz, map_zero, zero_apply])
  have hid := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M g) (s := Set.univ)
    (f := fun (p : X × X) x =>
      (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun ((U p.1).val) x).toLinearMap
        ((LeviCivita g).toFun ((U p.2).val) x).toLinearMap) hk hd.continuousOn
    (fun p x _ hx => by
      rw [coreDerivative_zero_off g (U p.1) (hs p.1) hx]
      simp only [ContinuousLinearMap.toLinearMap_zero, MetricFiberData.inner, map_zero,
        LinearMap.zero_apply])
  rw [continuousOn_univ] at him hid
  apply (him.add hid).congr
  intro p
  exact (inner_vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support
    (U p.1) (U p.2)).symm

private lemma continuous_compactH1 {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M)
    (U : X → compactlySupportedSmoothTangentSections (I := I) (M := M))
    {k : Set M} (hk : IsCompact k)
    (hs : ∀ t, tsupport ((U t).val : ∀ x, TangentSpace I x) ⊆ k)
    (hU : Continuous (fun p : X × M => (⟨p.2, (U p.1).val p.2⟩ : TangentBundle I M)))
    (hD : Continuous (fun p : X × M =>
      (⟨p.2, (LeviCivita g).toFun (U p.1).val p.2⟩ :
        TangentHomBundle (I := I) (M := M)))) :
    Continuous (fun t => compactVectorToH1 g (U t)) := by
  rw [continuous_iff_continuous_dist]
  have h := continuous_coreInner g U hk hs hU hD
  have hh := ((h.comp (continuous_fst.prodMk continuous_fst)).sub
    ((continuous_const (y := (2 : ℝ))).mul h)).add
      (h.comp (continuous_snd.prodMk continuous_snd))
  apply hh.sqrt.congr
  intro p
  rw [dist_eq_norm]
  have he : ⟪compactVectorToH1 g (U p.1), compactVectorToH1 g (U p.1)⟫_ℝ -
      2 * ⟪compactVectorToH1 g (U p.1), compactVectorToH1 g (U p.2)⟫_ℝ +
      ⟪compactVectorToH1 g (U p.2), compactVectorToH1 g (U p.2)⟫_ℝ =
      ‖compactVectorToH1 g (U p.1) - compactVectorToH1 g (U p.2)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm (compactVectorToH1 g (U p.2))]
    ring
  change Real.sqrt (⟪compactVectorToH1 g (U p.1), compactVectorToH1 g (U p.1)⟫_ℝ -
    2 * ⟪compactVectorToH1 g (U p.1), compactVectorToH1 g (U p.2)⟫_ℝ +
      ⟪compactVectorToH1 g (U p.2), compactVectorToH1 g (U p.2)⟫_ℝ) = _
  rw [he, Real.sqrt_sq (norm_nonneg _)]

section
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private def coreOfCompactField (V : ∀ x : M, TangentSpace I x)
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, V x⟩ : TangentBundle I M))) (hc : HasCompactSupport V) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) :=
  ⟨⟨V, hV⟩, hc.mono (fun x hx hz => hx (by
    change tangentSpaceModelContinuousLinearEquiv (I := I) x (V x) = 0
    exact (congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x)
      (show V x = (0 : TangentSpace I x) from hz)).trans (map_zero _)))⟩

private lemma smooth_family_h1_continuous (g : SmoothRiemannianMetric I M)
    (F : ℝ → ∀ x : M, TangentSpace I x) {J : Set ℝ} (hJ : IsOpen J)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M))
      (J ×ˢ (univ : Set M)))
    {a b : ℝ} (hab : Icc a b ⊆ J)
    (U : Icc a b → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (he : ∀ t x, (U t).val x = F t x) {K : Set M} (hK : IsCompact K)
    (hs : ∀ t, tsupport ((U t).val : ∀ x, TangentSpace I x) ⊆ K) :
    Continuous (fun t => compactVectorToH1 g (U t)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm : MapsTo (fun p : Icc a b × M => ((p.1 : ℝ), p.2))
      univ (J ×ˢ (univ : Set M)) := fun p _ => ⟨hab p.1.property, mem_univ _⟩
  have ha : Continuous (fun p : Icc a b × M => ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hD : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2, (LeviCivita g).toFun (F p.1) p.2⟩ :
        TangentHomBundle (I := I) (M := M))) (J ×ˢ (univ : Set M)) := by
    intro p hp
    exact (CovariantDerivative.ContMDiffCovariantDerivative.contMDiffAt_partial
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g)
      (IP := 𝓘(ℝ, ℝ)) (m := ⊤)
      (hF.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)) (by simp)).contMDiffWithinAt
  apply continuous_compactH1 g U hK hs
  · have h := (hF.continuousOn.comp ha.continuousOn hm)
    rw [continuousOn_univ] at h
    apply h.congr
    intro p
    exact congrArg (fun v => (⟨p.2, v⟩ : TangentBundle I M)) (he p.1 p.2).symm
  · have h := hD.continuousOn.comp ha.continuousOn hm
    rw [continuousOn_univ] at h
    apply h.congr
    intro p
    exact congrArg (fun f => (⟨p.2, (LeviCivita g).toFun f p.2⟩ :
      TangentHomBundle (I := I) (M := M))) (funext (he p.1)).symm

section
omit [I.Boundaryless]
set_option maxHeartbeats 600000 in
-- Elaborate native bundle time calculus after the recorded default timeout.
private lemma core_family_pair_derivative (g : SmoothRiemannianMetric I M)
    (U : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    {J : Set ℝ} (hJ : IsOpen J)
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (U p.1).val p.2⟩ : TangentBundle I M))
      (J ×ˢ (univ : Set M)))
    (Z : compactlySupportedSmoothTangentSections (I := I) (M := M))
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => ∫ x, g.inner x ((U r).val x) (Z.val x)
      ∂riemannianVolumeMeasure I M g)
      (∫ x, g.inner x (deriv (fun r => (U r).val x) t) (Z.val x)
        ∂riemannianVolumeMeasure I M g) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hv := @ContMDiffOn.fiberwise_time_deriv E _ _ H _ I M _ _ _ E _ _
    (TangentSpace I) _ _ (inferInstance : TopologicalSpace (TangentBundle I M))
    (inferInstance : FiberBundle E (TangentSpace I : M → Type _))
    (inferInstance : VectorBundle ℝ E (TangentSpace I : M → Type _))
    (fun r x => (U r).val x) ∞ ∞ _ hU (hJ.prod isOpen_univ) (by simp)
  have pair_cont {F : ℝ → ∀ x : M, TangentSpace I x}
      (hF : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M))
        (J ×ˢ (univ : Set M))) :
      ContinuousOn (fun p : ℝ × M => g.inner p.2 (F p.1 p.2) (Z.val p.2))
        (J ×ˢ (univ : Set M)) := by
    have hm := g.contMDiff.continuous.comp
      (show Continuous (fun p : ℝ × M => p.2) from continuous_snd)
    have hZ := Z.val.contMDiff.continuous.comp
      (show Continuous (fun p : ℝ × M => p.2) from continuous_snd)
    have hp := ContinuousOn.clm_bundle_apply₂ (𝕜 := ℝ)
      (F₁ := E) (F₂ := E) (F₃ := ℝ) (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (E₃ := Bundle.Trivial M ℝ) (b := Prod.snd) hm.continuousOn hF hZ.continuousOn
    exact continuous_snd.comp_continuousOn
      ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp_continuousOn hp)
  apply DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    hJ (compactlySupportedSmoothTangentSections_support Z) _
    (pair_cont (F := fun r x => (U r).val x) hU.continuousOn)
    (pair_cont (F := fun r x => deriv (fun t => (U t).val x) r) hv.continuousOn) _ ht
  · intro r x _ hx
    exact (congrArg (g.inner x ((U r).val x))
      (show Z.val x = (0 : TangentSpace I x) from
        image_eq_zero_of_notMem_tsupport hx)).trans (map_zero _)
  · intro r hr x
    have hf := @ContMDiffWithinAt.fiberwise_time_contDiffWithinAt
      E _ _ H _ I M _ _ E _ _ (TangentSpace I) _ _
      (inferInstance : TopologicalSpace (TangentBundle I M))
      (inferInstance : FiberBundle E (TangentSpace I : M → Type _))
      (inferInstance : VectorBundle ℝ E (TangentSpace I : M → Type _))
      (fun r x => (U r).val x) r x ∞ J univ (hU (r, x) ⟨hr, mem_univ x⟩) (mem_univ x)
    have hd := (hf.contDiffAt (hJ.mem_nhds hr)).differentiableAt (by simp) |>.hasDerivAt
    exact ((g.inner x).flip (Z.val x)).hasFDerivAt.comp_hasDerivAt r hd

end

/-- Joint smoothness and one compact support produce the actual native time H1 path. -/
theorem exists_compactVector_timeH1 (g : SmoothRiemannianMetric I M)
    (U : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    {J : Set ℝ} (hJ : IsOpen J)
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (U p.1).val p.2⟩ : TangentBundle I M))
      (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (hs : ∀ t ∈ J, tsupport ((U t).val : ∀ x, TangentSpace I x) ⊆ K)
    {T : ℝ} (hT : 0 < T) (hTJ : Icc (0 : ℝ) T ⊆ J) :
    compactVectorTimeH1Contract g U hT := by
  let F := fun r x => deriv (fun t => (U t).val x) r
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M))
      (J ×ˢ (univ : Set M)) :=
    @ContMDiffOn.fiberwise_time_deriv E _ _ H _ I M _ _ _ E _ _
      (TangentSpace I) _ _ (inferInstance : TopologicalSpace (TangentBundle I M))
      (inferInstance : FiberBundle E (TangentSpace I : M → Type _))
      (inferInstance : VectorBundle ℝ E (TangentSpace I : M → Type _))
      (fun r x => (U r).val x) ∞ ∞ _ hU (hJ.prod isOpen_univ) (by simp)
  have hFs (t : Icc (0 : ℝ) T) :
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, F t x⟩ : TangentBundle I M)) := by
    intro x
    exact (hF.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds
      ⟨hTJ t.property, mem_univ x⟩)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hFsup (t : Icc (0 : ℝ) T) : tsupport (F t) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    have he : (fun r => (U r).val x) =ᶠ[𝓝 (t : ℝ)]
        (fun _ => (0 : TangentSpace I x)) := by
      filter_upwards [hJ.mem_nhds (hTJ t.property)] with r hr
      exact image_eq_zero_of_notMem_tsupport (fun h => hxK (hs r hr h))
    exact hx ((Filter.EventuallyEq.deriv_eq he).trans (deriv_const _ _))
  let V : Icc (0 : ℝ) T → compactlySupportedSmoothTangentSections (I := I) (M := M) :=
    fun t => coreOfCompactField (F t) (hFs t)
      (hK.of_isClosed_subset (isClosed_tsupport _) (hFsup t))
  have hv : Continuous (fun t => compactVectorToH1 g (V t)) :=
    smooth_family_h1_continuous g F hJ hF hTJ V (fun _ _ => rfl) hK hFsup
  let pt := projIcc 0 T hT.le
  let w := fun r => compactVectorToH1 g (U r)
  let v := fun r => compactVectorToH1 g (V (pt r))
  let L := fun Z : compactlySupportedSmoothTangentSections (I := I) (M := M) =>
    ((innerSL ℝ).flip (compactVectorToL2 g Z)).comp (TensorH1ComplToTensorL2 g 1 0)
  have hL : Function.Injective (fun a => fun Z => L Z a) := by
    intro a b he
    apply vectorH1ToTensorL2_injective g
    apply ext_inner_right ℝ
    intro z
    apply congrFun ((denseRange_compactTangentTensorL2 g).equalizer
      (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) ?_) z
    funext Z
    exact congrFun he Z
  have hd : ∀ Z t, t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (fun r => L Z (w r)) (L Z (v t)) (Icc (0 : ℝ) T) t := by
    intro Z t ht
    have he (r : ℝ) : L Z (w r) =
        ∫ x, g.inner x ((U r).val x) (Z.val x) ∂riemannianVolumeMeasure I M g := by
      change ⟪TensorH1ComplToTensorL2 g 1 0 (compactVectorToH1 g (U r)),
        compactVectorToL2 g Z⟫_ℝ = _
      rw [TensorH1ComplToTensorL2_compactVectorToH1, inner_compactVectorToL2]
    have hvp : L Z (v t) =
        ∫ x, g.inner x (F t x) (Z.val x) ∂riemannianVolumeMeasure I M g := by
      change ⟪TensorH1ComplToTensorL2 g 1 0 (compactVectorToH1 g (V (pt t))),
        compactVectorToL2 g Z⟫_ℝ = _
      rw [TensorH1ComplToTensorL2_compactVectorToH1, inner_compactVectorToL2]
      simp only [pt, projIcc_of_mem hT.le ht]
      rfl
    rw [hvp]
    exact (core_family_pair_derivative g U hJ hU Z (hTJ ht)).hasDerivWithinAt
      |>.congr_of_mem (fun r _ => he r) ht
  obtain ⟨z, hi, hz, hzd⟩ := exists_timeH1_of_hasDerivWithinAt_separating L hL hT w v
    (hv.comp (continuous_projIcc (h := hT.le))).continuousOn hd
  refine ⟨V, fun _ _ => rfl, z, ⟨hi, fun t => hz t.property, hzd⟩, ?_⟩
  intro y hy
  exact timeH1.ext (hy.1.trans hi.symm) (Lp.ext (hy.2.2.trans hzd.symm))

section
omit [I.Boundaryless]

private lemma coefficient_support (h q : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    tsupport (Pro.MovingMass.vecAction h q X.val) =
      tsupport (X.val : ∀ x, TangentSpace I x) := by
  unfold tsupport
  congr 1
  ext x
  exact not_congr (Pro.MovingMass.vecCoefficient_eq_zero_iff h q x (X.val x))

private def coefficientCore (h q : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) :=
  coreOfCompactField (Pro.MovingMass.vecAction h q X.val)
    (Pro.MovingMass.smooth_vecAction h q X.val) (by
      change IsCompact (tsupport (Pro.MovingMass.vecAction h q X.val))
      rw [coefficient_support]
      exact compactlySupportedSmoothTangentSections_support X)

set_option maxHeartbeats 600000 in
-- Elaborate actual density and musical bundles after the recorded default timeout.
private lemma coefficient_joint_smooth (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {D : Geometry.Curvature.RealTimeInterval}
    (hg : Geometry.Curvature.MetricFamilySmoothOn D g)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Pro.MovingMass.vecCoefficient (g p.1) q p.2
        (X.val p.2)⟩ : TangentBundle I M)) (D.regular ×ˢ (univ : Set M)) := by
  have hflat := ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ) (b := id)
    q.contMDiff X.val.contMDiff
  have hsharp := Pro.MovingMass.sharp_family_contMDiffOn g hg
    (fun x => q.inner x (X.val x)) hflat
  have hρ := riemannianVolumeDensity_family_contMDiffOn q g D.regular_isOpen
    (fun α i j => Geometry.Curvature.chartGramMatrix_joint_contMDiffOn g D.regular
      (hg.metricCLMSection_contMDiffOn Subset.rfl) α i j)
  have hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Pro.MovingMass.density (g p.1) q p.2)
      (D.regular ×ˢ (univ : Set M)) := by
    apply (hρ.inv₀ (fun p _ => ne_of_gt (riemannianVolumeDensity_pos q (g p.1) p.2))).congr
    intro p _
    exact eq_inv_of_mul_eq_one_right (riemannianVolumeDensity_mul_swap q (g p.1) p.2)
  exact hσ.smul_bundle hsharp

private lemma inverse_mass_pair (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ r ∈ K,
      CheegerGromovCompactness.MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (t : K) (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (a : TensorL2 1 0 q) :
    vectorL2FamilyMass q g hb t a (compactVectorToL2 q (coefficientCore (g t) q X)) =
      ⟪a, compactVectorToL2 q X⟫_ℝ := by
  refine (denseRange_compactTangentTensorL2 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro Y
  change ⟪vectorL2MetricEquiv q (g t) (hb t t.property)
      (compactTangentTensorEquiv q Y : TensorL2 1 0 q),
    vectorL2MetricEquiv q (g t) (hb t t.property)
      (compactTangentTensorEquiv q (coefficientCore (g t) q X) : TensorL2 1 0 q)⟫_ℝ = _
  rw [vectorL2MetricEquiv_tangent, vectorL2MetricEquiv_tangent]
  change ⟪compactVectorToL2 (g t) Y,
    compactVectorToL2 (g t) (coefficientCore (g t) q X)⟫_ℝ =
    ⟪compactVectorToL2 q Y, compactVectorToL2 q X⟫_ℝ
  rw [inner_compactVectorToL2, inner_compactVectorToL2,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g t) q]
  apply integral_congr_ae
  filter_upwards [] with x
  change (g t).inner x (Y.val x) (Pro.MovingMass.vecCoefficient (g t) q x (X.val x)) = _
  rw [(g t).symm, Pro.MovingMass.vecCoefficient_pair, q.symm]
  rfl

end

/-- The original smooth family produces the actual inverse mass tests and their native pairing. -/
theorem exists_vectorInverseMass_time_test (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M)
    {D : Geometry.Curvature.RealTimeInterval}
    (hg : Geometry.Curvature.MetricFamilySmoothOn D g)
    {c T C : ℝ} (hT : 0 < T)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ r ∈ Icc (c - T) c,
      CheegerGromovCompactness.MetricUniformEquivalentOn (univ : Set M) q (g r) C) :
    vectorInverseMassTimeTestContract q g hT hb := by
  intro X
  let W := fun r => coefficientCore (g (c - r)) q X
  let J := (fun r : ℝ => c - r) ⁻¹' D.regular
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have hTJ : Icc (0 : ℝ) T ⊆ J := by
    intro r hr
    exact hKD ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
  have hW : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (W p.1).val p.2⟩ : TangentBundle I M))
      (J ×ˢ (univ : Set M)) := by
    have ha : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (c - p.1, p.2)) :=
      (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
    exact (coefficient_joint_smooth q g hg X).comp ha.contMDiffOn
      (fun _ hp => ⟨hp.1, hp.2⟩)
  refine ⟨W, fun _ _ => rfl, fun r => coefficient_support (g (c - r)) q X, ?_, ?_⟩
  · apply exists_compactVector_timeH1 q W hJ hW
      (compactlySupportedSmoothTangentSections_support X) _ hT hTJ
    intro r _
    exact (coefficient_support (g (c - r)) q X).subset
  · intro t a
    exact inverse_mass_pair q g hb
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ X a

end

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
