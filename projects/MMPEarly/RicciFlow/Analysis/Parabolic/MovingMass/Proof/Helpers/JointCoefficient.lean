/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.CoreMultiplier
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.CovectorDerivative
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompactDensityProducer
import DifferentialGeometry.Geometry.Connection.ConnectionForm

/-! Joint geometric regularity of the physical coefficient and its connection. -/
noncomputable section
open Bundle CovariantDerivative Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance modelComplete : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [SigmaCompactSpace M] in
/-- Joint regularity of a cotangent homomorphism is tested on genuine smooth sections. -/
theorem cotangent_hom_joint_of_sections {J : Set ℝ} (hJ : IsOpen J)
    (B : ℝ → (x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x →L[ℝ] ℝ))
    (hB : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] ℝ, (fun x : M => TangentSpace I x →L[ℝ] ℝ)⟯,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) p.2 (B p.1 p.2 (Y p.2)))
        (J ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (B p.1 p.2)) (J ×ˢ (univ : Set M)) := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  let e := trivializationAt (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) p.2
  let b := Module.finBasis ℝ (E →L[ℝ] ℝ)
  have he : p.2 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ p.2
  have hframe := e.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e.open_baseSet he
  have hBY : ∀ i, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun q : ℝ × M => (e ⟨q.2, B q.1 q.2 (Y i q.2)⟩).2) p := fun i => by
    have hi := (hB (Y i)).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)
    exact (Bundle.contMDiffAt_totalSpace.mp hi).2
  have hsum : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun q : ℝ × M => ∑ i, b.repr v i • (e ⟨q.2, B q.1 q.2 (Y i q.2)⟩).2) p := by
    apply ContMDiffAt.sum
    intro i _
    exact (contMDiffAt_const (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ))
      (c := (b.repr v i : ℝ))).smul (hBY i)
  apply hsum.congr_of_eventuallyEq
  have hbase : ∀ᶠ q : ℝ × M in 𝓝 p, q.2 ∈ e.baseSet :=
    (e.open_baseSet.preimage continuous_snd).mem_nhds he
  have hYP : ∀ᶠ q : ℝ × M in 𝓝 p, ∀ i, Y i q.2 = e.localFrame b i q.2 :=
    (continuous_snd.tendsto p).eventually hY
  filter_upwards [hbase, hYP] with q hq hYq
  change (e.continuousLinearMapAt ℝ q.2) (B q.1 q.2 (e.symmL ℝ q.2 v)) = _
  have hv : e.symmL ℝ q.2 v = ∑ i, b.repr v i • e.symmL ℝ q.2 (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    congr 1
    ext i
    rw [map_smul]
  rw [hv, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  congr 1
  have hf : e.symmL ℝ q.2 (b i) = Y i q.2 := by
    rw [hYq i, Trivialization.localFrame_apply_of_mem_baseSet (hx := hq),
      Trivialization.symmL_apply e hq]
    simp [Trivialization.basisAt]
  rw [hf]
  exact e.continuousLinearMapAt_apply_of_mem ℝ hq _

/-- The forward density-musical coefficient is jointly smooth on regular time. -/
theorem covCoefficient_family_smooth {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (covCoefficientCLM h (S.base.metric p.1) p.2))
      (D.regular ×ˢ (univ : Set M)) := by
  apply cotangent_hom_joint_of_sections (I := I) (M := M) D.regular_isOpen
    (fun t => covCoefficientCLM h (S.base.metric t))
  intro Y
  have hs := sharp_family_contMDiffOn S.base.metric hS.smoothMetric Y Y.contMDiff
  have hf := ContMDiffOn.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ) (b := Prod.snd)
    (h.contMDiff.comp contMDiff_snd).contMDiffOn hs
  exact (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
    hS.smoothMetric h).smul_bundle hf

/-- The true inverse coefficient is jointly smooth on the same regular-time family. -/
theorem covCoefficient_inverse_family_smooth {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (covCoefficientCLM (S.base.metric p.1) h p.2))
      (D.regular ×ˢ (univ : Set M)) := by
  apply cotangent_hom_joint_of_sections (I := I) (M := M) D.regular_isOpen
    (fun t => covCoefficientCLM (S.base.metric t) h)
  intro Y
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2
        (metricSharp h p.2 (Y p.2).toLinearMap)) :=
    (smooth_sharp_field h Y Y.contMDiff).comp contMDiff_snd
  have hf := ContMDiffOn.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ) (b := Prod.snd)
    (hS.smoothMetric.metricCLMSection_contMDiffOn Subset.rfl) hs.contMDiffOn
  exact (riemannianVolumeDensity_swap_contMDiffOn_of_metricFamilySmoothOn
    hS.smoothMetric h).smul_bundle hf

/-- Joint spatial connection regularity is derived from the full time-space coefficient. -/
theorem coefficientNabla_family_smooth [BoundarylessManifold I M]
    (ref : SmoothRiemannianMetric I M) (h g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hB : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (covCoefficientCLM (h p.1) (g p.1) p.2))
      (J ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => TangentSpace I x →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))
        p.2 (coefficientNablaCLM ref (h p.1) (g p.1) p.2))
      (J ×ˢ (univ : Set M)) := by
  let cov := HomConnection.homBundleCovariantDerivative I M
    (E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ)
    (E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ)
    (cotangentCov (LeviCivita ref)) (cotangentCov (LeviCivita ref))
  have hc : ContMDiffCovariantDerivative cov ∞ := inferInstance
  intro p hp
  exact (hc.contMDiffAt_partial (IP := 𝓘(ℝ, ℝ)) (p := p) (m := ⊤) (n := ∞)
    (σ := fun t => covCoefficientCLM (h t) (g t))
    (hB.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)) (by simp)).contMDiffWithinAt

/-- A compact regular-time cylinder bounds both the actual coefficient and its derivative. -/
theorem compact_family_coefficient_bounds [BoundarylessManifold I M]
    (ref : SmoothRiemannianMetric I M) (h g : ℝ → SmoothRiemannianMetric I M)
    {J T : Set ℝ} (hJ : IsOpen J) (hT : IsCompact T) (hTJ : T ⊆ J)
    {K : Set M} (hK : IsCompact K)
    (hB : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (covCoefficientCLM (h p.1) (g p.1) p.2))
      (J ×ˢ (univ : Set M))) :
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      (∀ t ∈ T, CovBound ref (covCoefficient (h t) (g t)) K C0) ∧
      (∀ t ∈ T, ∀ x ∈ K, ∀ v : TangentSpace I x, ref.inner x v v = 1 → ∀ α,
        covNorm ref x (coefficientNabla ref (h t) (g t) x v α) ≤ C1 * covNorm ref x α) := by
  obtain ⟨C0, hC0, h0⟩ := compact_physical_covector_bound ref (hT.prod hK)
    (fun p : ℝ × M => covCoefficientCLM (h p.1) (g p.1) p.2)
    (hB.continuousOn.mono (prod_mono hTJ (subset_univ K)))
  have hd := (coefficientNabla_family_smooth ref h g hJ hB).continuousOn
  have hb : Continuous (fun p : ℝ × TangentBundle I M => (p.1, p.2.proj)) :=
    continuous_fst.prodMk ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd)
  have hh := hd.comp hb.continuousOn
    (show MapsTo (fun p : ℝ × TangentBundle I M => (p.1, p.2.proj))
      (J ×ˢ (univ : Set (TangentBundle I M))) (J ×ˢ (univ : Set M)) from
        fun _ hp => ⟨hp.1, mem_univ _⟩)
  have heval := hh.clm_bundle_apply (F₁ := E)
    (F₂ := (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) (E₁ := TangentSpace I)
    (E₂ := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x →L[ℝ] ℝ)) continuous_snd.continuousOn
  have hsub : Continuous (fun p : ℝ × MetricUnitTangent ref => (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hu := heval.comp hsub.continuousOn
    (show MapsTo (fun p : ℝ × MetricUnitTangent ref => (p.1, p.2.val))
      (T ×ˢ {p : MetricUnitTangent ref | MetricUnitTangent.base p ∈ K})
      (J ×ˢ (univ : Set (TangentBundle I M))) from
        fun _ hp => ⟨hTJ hp.1, mem_univ _⟩)
  obtain ⟨C1, hC1, h1⟩ := compact_physical_covector_bound ref
    (hT.prod (metricUnitOn_compact ref hK))
    (fun p : ℝ × MetricUnitTangent ref => coefficientNablaCLM ref (h p.1) (g p.1)
      (MetricUnitTangent.base p.2) (MetricUnitTangent.vec p.2)) hu
  refine ⟨C0, C1, hC0, hC1, ?_, ?_⟩
  · intro t ht x hx α
    exact h0 (t, x) ⟨ht, hx⟩ α
  · intro t ht x hx v hv α
    exact h1 (t, (⟨(⟨x, v⟩ : TangentBundle I M), hv⟩ : MetricUnitTangent ref)) ⟨ht, hx⟩ α

/-- One produced constant controls the physical zeroth and first order actions on the cylinder. -/
theorem compact_family_action_bounds [BoundarylessManifold I M]
    (ref : SmoothRiemannianMetric I M) (h g : ℝ → SmoothRiemannianMetric I M)
    {J T : Set ℝ} (hJ : IsOpen J) (hT : IsCompact T) (hTJ : T ⊆ J)
    {K : Set M} (hK : IsCompact K)
    (hB : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (covCoefficientCLM (h p.1) (g p.1) p.2))
      (J ×ˢ (univ : Set M))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ T,
      CovBound ref (covCoefficient (h t) (g t)) K C ∧
      ∀ u : CovectorField I M, CovSmooth u → ∀ x ∈ K,
        covectorGradient ref (covAction (h t) (g t) u) (covAction (h t) (g t) u) x ≤
          C ^ 2 * (covPair ref x (u x) (u x) + covectorGradient ref u u x) := by
  obtain ⟨C0, C1, hC0, hC1, h0, h1⟩ := compact_family_coefficient_bounds ref h g hJ hT hTJ hK hB
  let A := 2 * (Module.finrank ℝ E : ℝ) * C1 ^ 2 + 2 * C0 ^ 2
  have hA : 0 ≤ A := by positivity
  let C := max 1 (max C0 (Real.sqrt A))
  have hC : 1 ≤ C := le_max_left _ _
  have hC0C : C0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hAC : Real.sqrt A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro t ht
  constructor
  · intro x hx α
    exact (h0 t ht x hx α).trans
      (mul_le_mul_of_nonneg_right hC0C (Real.sqrt_nonneg _))
  · intro u hu x hx
    have hb : ∀ β, covPair ref x (covCoefficient (h t) (g t) x β)
        (covCoefficient (h t) (g t) x β) ≤ C0 ^ 2 * covPair ref x β β :=
      fun β => covPair_le_of_covNorm_le ref x _ β hC0 (h0 t ht x hx β)
    have hdb : ∀ (i : Fin (Module.finrank ℝ E)) β,
        covPair ref x (coefficientNabla ref (h t) (g t) x (smoothOrthoFrame ref x i x) β)
          (coefficientNabla ref (h t) (g t) x (smoothOrthoFrame ref x i x) β) ≤
        C1 ^ 2 * covPair ref x β β := by
      intro i β
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      apply covPair_le_of_covNorm_le ref x _ β hC1
      apply h1 t ht x hx _ _ β
      simpa using smoothOrthoFrame_orthonormal_at_center ref x i i
    have he := covectorGradient_product_bound ref (h t) (g t) u hu x C0 C1 hb hdb
    have hm := covPair_nonneg ref x (u x)
    have hg : 0 ≤ covectorGradient ref u u x :=
      Finset.sum_nonneg fun i _ => covPair_nonneg ref x _
    have hsq : A ≤ C ^ 2 := by
      simpa only [Real.sq_sqrt hA] using
        (sq_le_sq₀ (Real.sqrt_nonneg A) (zero_le_one.trans hC)).mpr hAC
    have hcoeff : covectorGradient ref (covAction (h t) (g t) u)
        (covAction (h t) (g t) u) x ≤ A * (covPair ref x (u x) (u x) +
          covectorGradient ref u u x) := by
      dsimp [A]
      nlinarith [mul_nonneg (sq_nonneg C0) hm,
        mul_nonneg (mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) (sq_nonneg C1)) hg]
    exact hcoeff.trans (mul_le_mul_of_nonneg_right hsq (add_nonneg hm hg))

/-- All approved compact coefficient and first-order constants come from the same geometry. -/
theorem compactCoefficientContract [I.Boundaryless] {D : RealTimeInterval} :
    CompactCoefficientContract (I := I) (M := M) (D := D) := by
  intro S hS a b _ hab K hK
  let ref := S.base.metric a
  obtain ⟨Cf, hCf, hf⟩ := compact_family_action_bounds ref (fun _ => ref) S.base.metric
    D.regular_isOpen isCompact_Icc hab hK (covCoefficient_family_smooth S hS ref)
  obtain ⟨Ci, hCi, hi⟩ := compact_family_action_bounds ref S.base.metric (fun _ => ref)
    D.regular_isOpen isCompact_Icc hab hK (covCoefficient_inverse_family_smooth S hS ref)
  obtain ⟨Cr, hCr, hr⟩ := compact_density_bounds_source S hS ref isCompact_Icc hab hK
  let C := max Cf (max Ci Cr)
  have hCfC : Cf ≤ C := le_max_left _ _
  have hCiC : Ci ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCrC : Cr ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 1 ≤ C := hCf.trans hCfC
  have hfsq : Cf ^ 2 ≤ C ^ 2 := (sq_le_sq₀ (zero_le_one.trans hCf)
    (zero_le_one.trans hC)).mpr hCfC
  have hisq : Ci ^ 2 ≤ C ^ 2 := (sq_le_sq₀ (zero_le_one.trans hCi)
    (zero_le_one.trans hC)).mpr hCiC
  refine ⟨C, hC, ?_⟩
  intro t ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx α
    exact ((hf t ht).1 x hx α).trans
      (mul_le_mul_of_nonneg_right hCfC (Real.sqrt_nonneg _))
  · intro x hx α
    exact ((hi t ht).1 x hx α).trans
      (mul_le_mul_of_nonneg_right hCiC (Real.sqrt_nonneg _))
  · intro u hu x hx
    apply ((hf t ht).2 u hu.1 x hx).trans
    apply mul_le_mul_of_nonneg_right hfsq
    exact add_nonneg (covPair_nonneg ref x _) (Finset.sum_nonneg fun i _ => covPair_nonneg ref x _)
  · intro u hu x hx
    apply ((hi t ht).2 u hu.1 x hx).trans
    apply mul_le_mul_of_nonneg_right hisq
    exact add_nonneg (covPair_nonneg ref x _) (Finset.sum_nonneg fun i _ => covPair_nonneg ref x _)
  · intro x hx
    exact ⟨(inv_anti₀ (lt_of_lt_of_le zero_lt_one hCr) hCrC).trans (hr t ht x hx).1,
      (hr t ht x hx).2.trans hCrC⟩
end Pro.MovingMass
