/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.RicciCutoffGap
import CheegerColdingNaber.Geometry.Operator.IntegratedCutoffDerivativeError
import CheegerColdingNaber.MeasureTheory.L2CutoffError

/-! The same compact tests preserve scalar, gradient and Laplacian limits. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual Ricci cutoffs produce one sequence of globally smooth compact tests
whose scalar, gradient and Laplacian errors all vanish. All three hypotheses
are masses of the original fields on the same geometric collar. No cutoffs or
comparison functions are supplied as assumptions. -/
theorem exists_compact_tests_of_vanishing_collar_masses
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (f : ∀ i, M i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) 2)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∀ μ : ∀ i, Measure (riemannianClosedBallOf (g i) (o i) 1),
      (∀ i, IsFiniteMeasure (μ i)) →
      Tendsto (fun i => ∫ x in {x | (x : M i) ∉ riemannianBallOf (g i) (o i) a},
        (f i x) ^ 2 ∂μ i) atTop (𝓝 0) →
      Tendsto (fun i => ∫ x in {x | (x : M i) ∉ riemannianBallOf (g i) (o i) a},
        normGradSqFun (g i) (f i) x ∂μ i) atTop (𝓝 0) →
      Tendsto (fun i => ∫ x in {x | (x : M i) ∉ riemannianBallOf (g i) (o i) a},
        (laplacian (LeviCivita (g i)) (g i) (f i) x) ^ 2 ∂μ i) atTop (𝓝 0) →
      ∃ u : ∀ i, M i → ℝ,
        (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
        (∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) b) ∧
        (∀ᶠ i in atTop, EqOn (u i) (f i) (riemannianBallOf (g i) (o i) a)) ∧
        Tendsto (fun i => ∫ x, (u i x - f i x) ^ 2 ∂μ i) atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ x, (g i).inner x
          (gradFun (g i) (u i) x - gradFun (g i) (f i) x)
          (gradFun (g i) (u i) x - gradFun (g i) (f i) x) ∂μ i) atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ x,
          (laplacian (LeviCivita (g i)) (g i) (u i) x -
            laplacian (LeviCivita (g i)) (g i) (f i) x) ^ 2 ∂μ i) atTop (𝓝 0) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro μ hfinite hmass henergy hlap
  let : ∀ i, IsFiniteMeasure (μ i) := hfinite
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) 1
  let U (i : ℕ) := riemannianBallOf (g i) (o i) 2
  let V (i : ℕ) := riemannianBallOf (g i) (o i) a
  let S (i : ℕ) : Set (K i) := {x | (x : M i) ∉ V i}
  have hK (i : ℕ) : IsCompact (K i) := (hg i).closedEBall_isCompact (o i) 1
  let : ∀ i, CompactSpace (K i) := fun i => isCompact_iff_compactSpace.mp (hK i)
  have hU (i : ℕ) : IsOpen (U i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hV (i : ℕ) : IsOpen (V i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hS (i : ℕ) : MeasurableSet (S i) :=
    (hV i).measurableSet.compl.preimage measurable_subtype_coe
  have hKU (i : ℕ) : K i ⊆ U i := fun x hx =>
    hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2) |>.mpr
      (by norm_num))
  let C := ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2
  let Good (i : ℕ) := ricciBoundedBelowOn (g i) (U i)
    (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))
  have hcut (i : ℕ) : ∃ χ : M i → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianBallOf (g i) (o i) b ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (Good i → EqOn χ (fun _ => 1) (V i) ∧
        (∀ x, normGradSqFun (g i) χ x ≤ C) ∧
        ∀ x, |laplacian (LeviCivita (g i)) (g i) χ x| ≤ C) := by
    by_cases hi : Good i
    · obtain ⟨χ, hχ, hχc, hχs, hχ01, hχone, hχg, hχl⟩ :=
        exists_smooth_ricci_cutoff_between_radii (g i) (hg i) hn (o i)
          ha hab (by linarith) hi
      refine ⟨χ, hχ, hχc, ?_, hχ01, fun _ => ⟨?_, hχg, hχl⟩⟩
      · intro x hx
        exact (hχs hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hab)).mpr
          (by linarith))
      · intro x hx
        exact hχone (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal a from
          (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal a from hx).le)
    · refine ⟨0, contMDiff_const, HasCompactSupport.zero, ?_, ?_, fun h => (hi h).elim⟩
      · simp only [tsupport_zero, empty_subset]
      · exact fun _ => ⟨le_rfl, zero_le_one⟩
  choose χ hχ hχc hχs hχ01 hχgood using hcut
  let u (i : ℕ) (x : M i) := χ i x * f i x
  have hu (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i) := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxB := hχs i (tsupport_mul_subset_left hx)
    have hxU : x ∈ U i := hxB.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    exact (hχ i).contMDiffAt.mul ((hf i).contMDiffAt ((hU i).mem_nhds hxU))
  have huc (i : ℕ) : HasCompactSupport (u i) := (hχc i).mul_right
  have hus (i : ℕ) : tsupport (u i) ⊆ riemannianBallOf (g i) (o i) b :=
    tsupport_mul_subset_left.trans (hχs i)
  refine ⟨u, hu, huc, hus, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hRic] with i hi
    intro x hx
    change χ i x * f i x = f i x
    rw [(hχgood i hi).1 hx, one_mul]
  · let F (i : ℕ) : C(K i, ℝ) :=
      ⟨fun x => f i x, ((hf i).continuousOn.mono (hKU i)).domRestrict⟩
    let W (i : ℕ) : C(K i, ℝ) := ⟨fun x => u i x, (hu i).continuous.comp continuous_subtype_val⟩
    let c (i : ℕ) := ContinuousMap.toLp 2 (μ i) ℝ (F i)
    let d (i : ℕ) := ContinuousMap.toLp 2 (μ i) ℝ (W i)
    have hc (i : ℕ) : c i =ᵐ[μ i] fun x : K i => f i x :=
      ContinuousMap.coeFn_toLp (p := 2) (μ i) (𝕜 := ℝ) (F i)
    have hd (i : ℕ) : d i =ᵐ[μ i] fun x : K i => u i x :=
      ContinuousMap.coeFn_toLp (p := 2) (μ i) (𝕜 := ℝ) (W i)
    have hnorm : Tendsto (fun i => ‖d i - c i‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      apply squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _) ?_ hmass
      filter_upwards [hRic] with i hi
      have hle := Lp.norm_cutoff_sub_sq_le_collar (c i) (d i) (χ := fun x => χ i x) (hS i)
        (by filter_upwards [hc i, hd i] with x hcx hdx; rw [hdx, hcx])
        (Eventually.of_forall fun x => hχ01 i x)
        (Eventually.of_forall fun x hx => (hχgood i hi).1 (not_not.mp hx))
      convert hle using 1
      apply setIntegral_congr_ae (hS i)
      filter_upwards [hc i] with x hx
      exact fun _ => by rw [hx]
    apply hnorm.congr'
    apply Eventually.of_forall
    intro i
    change ‖d i - c i‖ ^ 2 = ∫ x : K i, (u i x - f i x) ^ 2 ∂μ i
    rw [Lp.norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (d i) (c i), hd i, hc i] with x hx hdx hcx
    simp only [hx, Pi.sub_apply, hdx, hcx]
  · have hbound : Tendsto (fun i =>
        2 * (∫ x in S i, normGradSqFun (g i) (f i) x ∂μ i) +
          2 * C * (∫ x in S i, (f i x) ^ 2 ∂μ i)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero, add_zero] using (henergy.const_mul 2).add (hmass.const_mul (2 * C))
    apply squeeze_zero' (Eventually.of_forall fun i =>
      integral_nonneg fun (x : K i) => metric_inner_self_nonneg (g i) x
        (gradFun (g i) (u i) x - gradFun (g i) (f i) x)) ?_ hbound
    filter_upwards [hRic] with i hi
    exact integral_gradient_cutoff_mul_sub_le_collar (g i) (hK i) (hU i) (hV i) (hKU i)
      (μ i) (hf i) (hχ i).contMDiffOn (fun x _ => hχ01 i x) (hχgood i hi).1
      (fun x _ => (hχgood i hi).2.1 x)
  · have hbound : Tendsto (fun i =>
        4 * (∫ x in S i, (laplacian (LeviCivita (g i)) (g i) (f i) x) ^ 2 ∂μ i) +
          4 * C ^ 2 * (∫ x in S i, (f i x) ^ 2 ∂μ i) +
          8 * C * (∫ x in S i, normGradSqFun (g i) (f i) x ∂μ i)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero, add_zero] using
        ((hlap.const_mul 4).add (hmass.const_mul (4 * C ^ 2))).add (henergy.const_mul (8 * C))
    apply squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun x => sq_nonneg _)
      ?_ hbound
    filter_upwards [hRic] with i hi
    exact integral_laplacian_cutoff_mul_sub_sq_le_collar (g i)
      (hK i) (hU i) (hV i) (hKU i) (μ i) (hf i) (hχ i).contMDiffOn
      (fun x _ => hχ01 i x) (hχgood i hi).1
      (fun x _ => (hχgood i hi).2.1 x) (fun x _ => (hχgood i hi).2.2 x)
end DifferentialGeometry
