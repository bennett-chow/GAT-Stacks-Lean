/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalGlobalMassAction
import RicciFlow.Analysis.Sobolev.MovingVectorGradientSpacetime
import RicciFlow.Analysis.Sobolev.MovingGradientSpacetimeIntegral

/-! # Physical spacetime action of the canonical quotient field -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

set_option maxHeartbeats 600000 in
-- The dependent original-field contract exceeded the default 200000 heartbeat limit.
/-- One spacetime gradient density precedes all observations in the joint mass/action bound. -/
def nativeCanonicalSpacetimeActionContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hW : nativeCanonicalWeightedL2Contract S k hT ht) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  ∀ V : O,
    let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∃ F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
      ∃ L : ℝ≥0, 1 ≤ L ∧
        ∀ (χ : M → ℝ) (_hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
          (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
          let ψ := fun (t : Icc (0 : ℝ) T) (x : V.val) => χ x / k (c - t) x
          ∃ A : ℝ, ∃ hA : 0 ≤ A,
            ∃ hs : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (ψ t),
            ∃ ha : ∀ t x, |ψ t x| ≤ A,
            ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ Z : Test,
              ∃! Y : timeL2 (TensorH1Compl qV 1 0) T,
                ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
                  fun r => vectorL2Mul qV (ψ (pt r)) (hs (pt r)) A hA (ha (pt r))
                    (hc.choose V Z (pt r))) ∧ ‖Y‖ ^ 2 ≤ M₀ ∧
                ∃! G : Lp ℝ 2 ((timeMeasure T).prod (riemannianVolumeMeasure I V.val qV)),
                  vectorMetricFamilyGradientSpacetimeContract qV g F.metricBound
                    F.connectionBound L (timeMeasure T) pr (fun r => Y r) G ∧
                  ∀ (θ : M → ℝ) (_hθ : ContMDiff I 𝓘(ℝ) ∞ θ),
                    (∀ x, 0 ≤ θ x) → (∀ x, θ x ≤ 1) →
                    (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1) →
                    let en := fun r => ∫ x : V.val, θ x * k (pr r) x * G (r, x) ^ 2
                      ∂riemannianVolumeMeasure I V.val (g (pr r))
                    let mass := fun t : Icc (0 : ℝ) T => ‖(hW Z t).choose‖ ^ 2
                    Integrable en (timeMeasure T) ∧
                      ∀ t : Icc (0 : ℝ) T,
                        0 ≤ mass t ∧ 0 ≤ (∫ r in (0 : ℝ)..(t : ℝ), en r) ∧
                        mass t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), en r) ≤
                          ∫ x, k c x * q.inner x (Z.val x) (Z.val x)
                            ∂riemannianVolumeMeasure I M q

set_option maxHeartbeats 9600000 in
-- The reduced dependent witness construction exhausted 200000 and 4800000 heartbeats.
open private window_integral from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientSourceBudget in
/-- Realize the same canonical source budget by an actual moving-volume spacetime integral. -/
theorem native_canonical_spacetime_action
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hW : nativeCanonicalWeightedL2Contract S k hT ht) :
    nativeCanonicalSpacetimeActionContract S k hT ht hW := by
  classical
  have hBase := native_canonical_global_mass_action S hS k hk hpos hheat hT hKD hki hkm ht hW
  let FS := (exists_native_coherent_proper_evolution_family S hS hT hKD).choose
  unfold nativeCanonicalSpacetimeActionContract
  intro q O Test pt pr hc V _σV qV g
  let F := FS V
  obtain ⟨L, hL, hDensity⟩ := exists_unique_vectorMetricFamilyGradientSpacetime qV g
    (isSolutionOn_restrictOpen S hS V.val).smoothMetric hKD F.metricBound F.connectionBound
  refine ⟨F, L, hL, ?_⟩
  intro χ hχ hcomp hsupp ψ
  obtain ⟨A, hA, hs, ha, M₀, hM₀, hY⟩ := hBase V χ hχ hcomp hsupp
  refine ⟨A, hA, hs, ha, M₀, hM₀, ?_⟩
  intro Z
  let Y : timeL2 (TensorH1Compl qV 1 0) T := (hY Z).choose
  have hy := (hY Z).choose_spec.1
  have hpr : Continuous pr := by
    apply Continuous.subtype_mk
    exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  obtain ⟨G, hG, hGu⟩ := hDensity (timeMeasure T) pr hpr.measurable
    (fun r => Y r) (Lp.memLp Y)
  refine ⟨Y, ⟨hy.1, hy.2.1, G, ⟨hG, ?_⟩, ?_⟩, ?_⟩
  · intro θ hθ hnθ hlθ hnear en mass
    obtain ⟨Fθ, Aφ, hAφ, haφ, hi, hclock⟩ := hy.2.2 θ hθ hnθ hlθ hnear
    let w := fun r (x : V.val) => θ x * k r x
    let hw := fun r (_hr : r ∈ Icc (c - T) c) =>
      (hθ.mul (k r).contMDiff).comp (contMDiff_subtype_val (U := V.val))
    let B := vectorMetricFamilyWeightedEnergy qV g Fθ.metricBound Fθ.connectionBound
      w hw Aφ hAφ (fun r hr x => haφ r hr x)
    let e := fun r => B (pr r) (Y r) (Y r)
    have he : e =ᵐ[timeMeasure T] en := by
      filter_upwards [vectorGradientSpacetime_weighted_integral qV g F.metricBound
        F.connectionBound Fθ.metricBound Fθ.connectionBound (timeMeasure T) pr
        (fun r => Y r) G hG w hw Aφ hAφ (fun r hr x => haφ r hr x)] with r hr
      exact hr.2
    refine ⟨hi.congr he, ?_⟩
    intro t
    have heq : (∫ r in (0 : ℝ)..(t : ℝ), e r) =
        ∫ r in (0 : ℝ)..(t : ℝ), en r := by
      rw [← window_integral t e, ← window_integral t en]
      apply integral_congr_ae
      filter_upwards [he] with r hr
      rw [hr]
    have hb := hclock t
    change 0 ≤ mass t ∧ 0 ≤ (∫ r in (0 : ℝ)..(t : ℝ), e r) ∧
      mass t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), e r) ≤ _ at hb
    rwa [heq] at hb
  · intro G' hG'
    exact hGu G' hG'.1
  · intro Y' hy'
    apply Lp.ext
    filter_upwards [hy'.1, hy.1] with r hr hr'
    exact vectorH1ToTensorL2_injective qV (hr.trans hr'.symm)

end DifferentialGeometry.PDE.RicciFlow
end
