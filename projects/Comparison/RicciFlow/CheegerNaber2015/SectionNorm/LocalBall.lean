import RicciFlow.CheegerNaber2015.SectionNorm.Ball
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Geometry.Operator.Restriction

/-! The corrected mass bound for a bundle and section defined only over the original open ball. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter CovariantDerivative
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Corrected (3.10), including the infimum, for bundles defined only on an open
neighborhood of `B₂(p)`, which may be the ball itself. The sets of integration
are preimages of the original metric balls, so restricting the domain cannot
change their meaning. Both constants are explicit functions of `n`, `κ`, `s`. -/
theorem exists_jordan_local_bundle_norm_mass_bound_on_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {s κ : ℝ} (hs : 0 < s) (hs2 : s < 2)
    (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ)))
    (U : TopologicalSpace.Opens M) (hU : riemannianBallOf g o 2 ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : U → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    [IsContMDiffRiemannianBundle I ∞ F V]
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (W : Cₛ^∞⟮I; F, V⟯) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    let gU := g.restrictOpen U
    let μ := riemannianVolumeMeasure I U gU
    let a := 2 - s
    let b := 2 - s / 2
    let A := (Subtype.val : U → M) ⁻¹' riemannianBallOf g o a
    let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g o b
    let q := Real.sqrt κ
    let n := Module.finrank ℝ E
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧ P ⟂ₘ N ∧
      (∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x, ‖W x‖ * ΔG gU φ x ∂μ) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N) ∧
      (P + N).real A / μ.real A ≤
        (hyperbolicRadialVolume q (n - 1) b / hyperbolicRadialVolume q (n - 1) a) *
          (sectionNormCutoffBound n q a b * (⨅ c : ℝ, (∫ x in B, |‖W x‖ - c| ∂μ) / μ.real B) +
            2 * ((∫ x in B, sectionNormNegativeForcing gU cov W x ∂μ) / μ.real B)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  let a := 2 - s
  let b := 2 - s / 2
  let q := Real.sqrt κ
  let gU := g.restrictOpen U
  let μ := riemannianVolumeMeasure I U gU
  let μM := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g o b
  let A := riemannianBallOf g o a
  let i : U → M := Subtype.val
  have ha : 0 < a := sub_pos.mpr hs2
  have hab : a < b := by dsimp only [a, b]; linarith
  have hb : b < 2 := by dsimp only [b]; linarith
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hr : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    simpa only [q, Real.sq_sqrt hκ] using hRic
  obtain ⟨hD, η, _, hηB, h01, hηA, hΔ⟩ :=
    exists_section_norm_ricci_cutoff g hg hn o ha.le hab hb.le hq hr
  let ηU : C^∞⟮I, U; ℝ⟯ := ⟨fun x => η (i x), η.contMDiff.comp (contMDiff_subtype_val (U := U))⟩
  have hAopen : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hBopen : IsOpen B := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hAB : A ⊆ B := fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal a from hx).trans_le
    (ENNReal.ofReal_le_ofReal hab.le)
  have hBcU : closure B ⊆ U := by
    have hclosed : closure B ⊆ riemannianClosedBallOf g o b := closure_minimal
      (fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal b from hx).le)
      (hg.closedEBall_isCompact o b).isClosed
    intro x hx
    apply hU
    exact (show riemannianEDistOf g o x ≤ ENNReal.ofReal b from hclosed hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hb)
  have hBK := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (hg.isCompact_closure_ball o b) (fun x hx => ⟨⟨x, hBcU hx⟩, rfl⟩)
  have hBc : IsCompact (closure (i ⁻¹' B)) := hBK.of_isClosed_subset isClosed_closure
    (closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage continuous_subtype_val))
  have hηBU : tsupport (ηU : U → ℝ) ⊆ i ⁻¹' B :=
    (tsupport_comp_subset_preimage (η : M → ℝ) continuous_subtype_val).trans (preimage_mono hηB)
  have hc : HasCompactSupport (ηU : U → ℝ) :=
    hBc.of_isClosed_subset (isClosed_tsupport _) (hηBU.trans subset_closure)
  have hΔU (x : U) : |ΔG gU ηU x| ≤ sectionNormCutoffBound (Module.finrank ℝ E) q a b := by
    have hh := laplacian_levi_eq gU ηU.contMDiff x
    change laplacian (LeviCivita gU) gU (fun y : U => η (y : M)) x = ΔG gU ηU x at hh
    rw [← hh, laplacian_restrictOpen g U η η.contMDiff, laplacian_levi_eq g η.contMDiff]
    exact hΔ (x : M)
  have hme : MeasurableEmbedding i :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have hvol (S : Set M) (hS : MeasurableSet S) (hSU : S ⊆ U) : μ.real (i ⁻¹' S) = μM.real S := by
    change (riemannianVolumeMeasure I U (g.restrictOpen U)).real (Subtype.val ⁻¹' S) = _
    rw [Measure.real, Measure.real, ← hme.map_apply, map_riemannianVolumeMeasure_restrictOpen g U,
      Measure.restrict_apply hS, inter_eq_left.mpr hSU]
  have hBU := subset_closure.trans hBcU
  have hvA := hvol A hAopen.measurableSet (hAB.trans hBU)
  have hvB := hvol B hBopen.measurableSet hBU
  have hApos : 0 < μ.real (i ⁻¹' A) := hvA ▸ riemannianBall_volume_real_pos g hg o ha
  have hBpos : 0 < μ.real (i ⁻¹' B) := hvB ▸ riemannianBall_volume_real_pos g hg o (ha.trans hab)
  obtain ⟨P, N, hP, hN, _, _, hPN, _, _, _, hpair⟩ :=
    exists_jordan_bundle_norm_laplacian gU cov hcov W
  let : P.Regular := hP
  let : N.Regular := hN
  refine ⟨P, N, hP, hN, hPN, hpair, ?_⟩
  apply (normalized_jordan_bundle_norm_variation_le gU cov hcov W hPN hpair ηU
    (hAopen.preimage continuous_subtype_val).measurableSet hBc hc hηBU
    (fun x hx => hηA hx) (fun x => (h01 (i x)).1) (fun x => (h01 (i x)).2)
    hD (fun x _ => hΔU x) hApos hBpos).trans
  have hratio : μ.real (i ⁻¹' B) / μ.real (i ⁻¹' A) ≤ hyperbolicRadialVolume q
      (Module.finrank ℝ E - 1) b / hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a := by
    rw [hvA, hvB]
    exact ball_volume_real_ratio_le_hyperbolic g hg o hq ha hab.le hr
  apply mul_le_mul_of_nonneg_right hratio
  apply add_nonneg
  · exact mul_nonneg hD.le (le_ciInf fun c => div_nonneg (integral_nonneg fun _ => abs_nonneg _)
      hBpos.le)
  · exact mul_nonneg (by norm_num) (div_nonneg (integral_nonneg fun _ => le_max_left _ _) hBpos.le)

end DifferentialGeometry
