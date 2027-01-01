/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompletedFrameForcing
import RicciFlow.Analysis.Sobolev.InverseMassGeneratorForcing
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient

/-! # Actual moving local forcing coefficients: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The exact completed forcing coefficients are jointly smooth with every proper-cylinder jet. -/
def movingFrameForcingCoefficientContract (g : ℝ → SmoothRiemannianMetric I M)
    (D : RealTimeInterval)
    (Γ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M)) {n : ℕ}
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M) : Prop :=
  ∃ H : ∀ t, completedFrameForcingContract (g t) (Γ t) (A t) V ξ W,
    let a := fun t => (H t).choose.choose.choose
    let b := fun t => (H t).choose.choose.choose_spec.choose
    (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (a p.1 j).val p.2) (D.regular ×ˢ (univ : Set M))) ∧
    (∀ j l, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (b p.1 j l).val p.2) (D.regular ×ˢ (univ : Set M))) ∧
    ∀ (α : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
      closure O ⊆ Chart.chartTargetEuclid (I := I) α →
      ∀ (r s : ℝ), Icc r s ⊆ D.regular →
      let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
      let μ := (volume.restrict (Icc r s)).prod ((volume : Measure Eucl).restrict O)
      ∀ w : List (JetDirection (Module.finrank ℝ E)),
        (∀ j, MemLp (coefficientJet (fun p => (a p.1 j).val (κ p.2)) w) ∞ μ) ∧
        ∀ j l, MemLp (coefficientJet (fun p => (b p.1 j l).val (κ p.2)) w) ∞ μ

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)
private abbrev JointField (D : RealTimeInterval) (U : ℝ → ∀ x : M, TangentSpace I x) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, U p.1 p.2⟩ : TangentBundle I M))
    (D.regular ×ˢ (univ : Set M))
private abbrev JointScalar (D : RealTimeInterval) (f : ℝ × M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (D.regular ×ˢ (univ : Set M))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma pair_smooth (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (U V : ℝ → ∀ x : M, TangentSpace I x)
    (hU : JointField (I := I) D U) (hV : JointField (I := I) D V) :
    JointScalar (I := I) D (fun p => (g p.1).inner p.2 (U p.1 p.2) (V p.1 p.2)) := by
  intro p hp
  have hn := (D.regular_isOpen.prod isOpen_univ).mem_nhds hp
  have hm := hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1) (x := p.2)
  have ht := ContMDiffAt.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    hm (hU.contMDiffAt hn) (hV.contMDiffAt hn)
  exact (Bundle.contMDiffAt_totalSpace.mp ht).2.contMDiffWithinAt

omit [SigmaCompactSpace M] in
private lemma derivative_pair_smooth (g : ℝ → SmoothRiemannianMetric I M)
    (D : RealTimeInterval) (hg : MetricFamilySmoothOn D g)
    (U V : ℝ → ∀ x : M, TangentSpace I x)
    (hU : JointField (I := I) D U) (hV : JointField (I := I) D V) :
    JointScalar (I := I) D (fun p =>
      (MetricFiberData.hom (tangentMetricData (g p.1) p.2).metric
        (tangentMetricData (g p.1) p.2).metric).inner
        ((LeviCivita (g p.1)).toFun (U p.1) p.2).toLinearMap
        ((LeviCivita (g p.1)).toFun (V p.1) p.2).toLinearMap) := by
  have hDU := moving_covariant_field_regularity g D hg U hU
  have hDV := moving_covariant_field_regularity g D hg V hV
  have hs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : M × ℝ => (p.2, p.1)) ((univ : Set M) ×ˢ D.regular) :=
    contMDiffOn_snd.prodMk contMDiffOn_fst
  let DU := fun p : M × ℝ => (LeviCivita (g p.2)).toFun (U p.2) p.1
  let DV := fun p : M × ℝ => (LeviCivita (g p.2)).toFun (V p.2) p.1
  have h1 : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => (⟨p.1, DU p⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular) := hDU.comp hs (fun _ h => ⟨h.2, h.1⟩)
  have h2 : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => (⟨p.1, DV p⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular) := hDV.comp hs (fun _ h => ⟨h.2, h.1⟩)
  have hp := hg.homPair_jointContMDiffOn DU DV h1 h2
  have hs' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => (p.2, p.1)) (D.regular ×ˢ (univ : Set M)) :=
    contMDiffOn_snd.prodMk contMDiffOn_fst
  apply (hp.comp hs' (fun _ h => ⟨h.2, h.1⟩)).congr
  intro p _
  rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma gradient_smooth (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (ξ : C^∞⟮I, M; ℝ⟯) :
    JointField (I := I) D (fun t => gradFun (g t) ξ) := by
  have hs := hg.gradient_joint_contMDiffOn (ξ.contMDiff.comp contMDiff_snd).contMDiffOn
  apply hs.congr
  intro p _
  congr 1

open private coefficient_jet_bounded_on_cylinder from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

omit [T2Space M] [SigmaCompactSpace M] in
private lemma chart_jet (D : RealTimeInterval) (f : ℝ × M → ℝ) (hf : JointScalar (I := I) D f)
    (α : M) (O : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (r s : ℝ) (hrs : Icc r s ⊆ D.regular)
    (w : List (JetDirection (Module.finrank ℝ E))) :
    MemLp (coefficientJet (fun p => f (p.1,
      (extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))) w) ∞
      ((volume.restrict (Icc r s)).prod ((volume : Measure Eucl).restrict O)) := by
  let T := Chart.chartTargetEuclid (I := I) α
  have hκ : ContMDiffOn 𝓘(ℝ, Eucl) I ∞ (fun y : Eucl =>
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y)) T :=
    (contMDiffOn_extChartAt_symm (I := I) α).comp
      (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn (by
        intro y hy
        change y ∈ Chart.chartTargetEuclid (I := I) α at hy
        rwa [Chart.chartTargetEuclid_eq_preimage_symm] at hy)
  have ht : ContMDiffOn 𝓘(ℝ, ℝ × Eucl) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : ℝ × Eucl → ℝ) (D.regular ×ˢ T) :=
    contDiff_fst.contMDiff.contMDiffOn
  have hx : ContMDiffOn 𝓘(ℝ, ℝ × Eucl) 𝓘(ℝ, Eucl) ∞
      (Prod.snd : ℝ × Eucl → Eucl) (D.regular ×ˢ T) :=
    contDiff_snd.contMDiff.contMDiffOn
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => f (p.1,
      (extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))) (D.regular ×ˢ T) :=
    (hf.comp (ht.prodMk (hκ.comp hx (fun _ h => h.2)))
      (fun _ hp => ⟨hp.1, mem_univ _⟩)).contDiffOn
  exact coefficient_jet_bounded_on_cylinder hO.measurableSet hOc
    (D.regular_isOpen.prod (Chart.chartTargetEuclid_isOpen α)) (prod_mono hrs hOs) hs w

open private covariant_pair from RicciFlow.Analysis.Sobolev.VectorCovariantLeibniz

private lemma frame_a_vector (g : SmoothRiemannianMetric I M)
    (Γ A L : Core (I := I) (M := M)) {n : ℕ}
    (V : Fin n → Core (I := I) (M := M)) (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M)
    (hf : compactFrameForcingContract g Γ A V ξ W)
    (hL : compactTangentTensorEquiv g L =
      vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ)) (j) (x : M) :
    (hf.choose j).val x = g.inner x (((2 : ℝ) • L - A).val x) ((V j).val x) -
      2 * (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun Γ.val x).toLinearMap
        ((LeviCivita g).toFun (V j).val x).toLinearMap := by
  have ht : (2 : ℝ) • vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ) -
      compactTangentTensorEquiv g A = compactTangentTensorEquiv g ((2 : ℝ) • L - A) := by
    rw [← hL, map_sub, map_smul]
  have ha := hf.choose_spec.choose_spec.1 j x
  refine ha.trans ?_
  rw [ht, covariant_pair]
  exact congrArg (fun z => z - 2 * (MetricFiberData.hom
    (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
      ((LeviCivita g).toFun Γ.val x).toLinearMap
      ((LeviCivita g).toFun (V j).val x).toLinearMap)
    (tensorInnerPointwise_interiorProduct_zero g x (((2 : ℝ) • L - A).val x) ((V j).val x))

private lemma frame_smooth (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (Γ A : ℝ → Core (I := I) (M := M))
    (hΓ : JointField (I := I) D (fun t => (Γ t).val))
    (hA : JointField (I := I) D (fun t => (A t).val)) {n : ℕ}
    (V : Fin n → Core (I := I) (M := M)) (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M)
    (hf : ∀ t, compactFrameForcingContract (g t) (Γ t) (A t) V ξ W) :
    (∀ j, JointScalar (I := I) D (fun p => ((hf p.1).choose j).val p.2)) ∧
    ∀ j l, JointScalar (I := I) D (fun p => ((hf p.1).choose_spec.choose j l).val p.2) := by
  obtain ⟨L, hL, _, _, hLs, _⟩ := compact_moving_vector_rough g D hg Γ hΓ
  have hV (j) : JointField (I := I) D (fun _ => (V j).val) :=
    ((V j).val.contMDiff.comp contMDiff_snd).contMDiffOn
  constructor
  · intro j
    have hB : JointField (I := I) D (fun t => (((2 : ℝ) • L t - A t).val)) := by
      apply (((contMDiffOn_const (c := (2 : ℝ))).smul_bundle hLs).add_bundle
        ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hA)).congr
      intro p _
      congr 1
      change (2 : ℝ) • (L p.1).val p.2 - (A p.1).val p.2 =
        (2 : ℝ) • (L p.1).val p.2 + (-1 : ℝ) • (A p.1).val p.2
      simp only [neg_one_smul, sub_eq_add_neg]
    have hs := (pair_smooth g D hg _ _ hB (hV j)).sub
      ((contMDiffOn_const (c := (2 : ℝ))).mul
        (derivative_pair_smooth g D hg _ _ hΓ (hV j)))
    apply hs.congr
    intro p _
    exact frame_a_vector (g p.1) (Γ p.1) (A p.1) (L p.1) V ξ W (hf p.1) (hL p.1) j p.2
  · intro j l
    have hD := moving_covariant_field_regularity g D hg (fun t => (Γ t).val) hΓ
    have hY : JointField (I := I) D (fun t x =>
        (LeviCivita (g t)).toFun (Γ t).val x (gradFun (g t) (ξ l) x)) :=
      hD.clm_bundle_apply (gradient_smooth g D hg (ξ l))
    have hs := (contMDiffOn_const (c := (-2 : ℝ))).mul
      (pair_smooth g D hg _ _ hY (hV j))
    apply hs.congr
    intro p _
    exact (hf p.1).choose_spec.choose_spec.2.1 j l p.2

/-- Original smooth geometry supplies every mixed jet of the exact moving forcing coefficients. -/
theorem inverse_mass_frame_forcing_coefficients
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (D : RealTimeInterval) (hg : MetricFamilySmoothOn D g)
    (X : Core (I := I) (M := M)) (Γ A : ℝ → Core (I := I) (M := M))
    (hΓ : ∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x))
    (hA : ∀ t x, (A t).val x = -vectorReconstructionAt x
      (rawTensorConnLap (g t) 1 0
        (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x) +
      ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x)
    (n : ℕ) (V : Fin n → Core (I := I) (M := M)) (ξ : Fin n → C^∞⟮I, M; ℝ⟯)
    (W : Set M) (hW : IsOpen W) (hc : ∀ j, HasCompactSupport (ξ j))
    (hspan : ∀ x ∈ W, ∀ v : TangentSpace I x,
      v = ∑ l, mvfderiv I (ξ l) x v • (V l).val x) :
    movingFrameForcingCoefficientContract g D Γ A V ξ W := by
  obtain ⟨Γ₀, hΓ₀, _, hΓs, _⟩ := inverse_mass_covariant_regularity q g D hg X
  have he : Γ₀ = Γ := by
    funext t
    ext x
    exact (hΓ₀ t x).trans (hΓ t x).symm
  subst Γ₀
  obtain ⟨G, hG, _, hGs, _⟩ := compact_moving_vector_generator g D hg Γ hΓs
  have he : G = A := by
    funext t
    ext x
    exact (hG t x).trans (hA t x).symm
  subst G
  let H := fun t => completed_frame_forcing (g t) (Γ t) (A t) n V ξ W hW hc hspan
  have hs := frame_smooth g D hg Γ A hΓs hGs V ξ W (fun t => (H t).choose.choose)
  refine ⟨H, hs.1, hs.2, ?_⟩
  intro α O hO hOc hOs r s hrs
  dsimp only
  intro w
  exact ⟨fun j => chart_jet D _ (hs.1 j) α O hO hOc hOs r s hrs w,
    fun j l => chart_jet D _ (hs.2 j l) α O hO hOc hOs r s hrs w⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
