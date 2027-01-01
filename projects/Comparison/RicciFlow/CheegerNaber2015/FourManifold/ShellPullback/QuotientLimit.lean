/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.Radial
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.OriginalLimit

/-! Canonical smooth round-quotient shell embeddings on an original pointed cone sequence. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure Metric.SplitCone HarmonicRadius
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

theorem exists_marked_C1_roundShell_subsequence (M : ℕ → Type) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace V (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) {Z : Type} [MetricSpace Z] [CompactSpace Z]
    (S : SmoothAngularLink 4 0 3 Z) (Q : RoundSphereQuotient.{0, 0} V 3) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ f : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q, Diffeomorph.pullbackMetricCross Q.gQuot f = S.linkMetric →
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p (vertex : SplitCone 0 Z) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ e : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q)
      (M (σ i)) ∞, HasC1PullbackConvergence (smoothConeMetric Q.gQuot) (fun i => g (σ i))
        (fun i => e i) (roundShell Q a b) ∧ ∀ ε > 0, ∀ᶠ i in atTop,
        IsMarkedRoundShellApproximation Q (g (σ i)) (p (σ i)) a b ε (e i) := by
  let := S.linkAtlas
  let := S.linkManifold
  let := S.regionAtlas
  let := S.regionManifold
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro f hf hvol hlim
  let A := roundRegularParameters S Q f
  let K := A '' roundShell Q (a/2) (b+1)
  have hAK := (isCompact_roundShell Q (b := b+1) (half_pos ha)).image A.continuous
  have hne := (roundShell_nonempty Q (half_pos ha) (by linarith : a/2 ≤ b+1)).image A
  obtain ⟨τ,hτ,⟨W⟩⟩ := hlim.exists_expandingPointedComparisons
  obtain ⟨σ,E,d,hσ,_hd,hS,hG,hC1,hmark,hback,⟨B,hB⟩,hcap⟩ :=
    exists_marked_C1_embeddings_off_codimensionFour_axis (fun i => M (τ i)) (fun i => g (τ i))
      (by decide) (fun i => hg _) (fun i => p (τ i)) (hδ.comp hτ.tendsto_atTop)
      (hτ.tendsto_atTop.eventually hRic) hv vertex S hAK hne (hτ.tendsto_atTop.eventually hvol) W
  let W' := W.reindex σ hσ
  let F i := A.toPartialDiffeomorph.trans (E i)
  let α := τ ∘ σ
  have hIn (z : positiveRadius × Q.Q) (hz : z ∈ roundShell Q a b) : A z ∈ K :=
    mem_image_of_mem _ ⟨(half_le_self ha.le).trans hz.1,hz.2.trans (by linarith)⟩
  refine ⟨α,hτ.comp hσ,F,?_,fun ε hε => ?_⟩
  · intro θ O B hO hθ hB hBO hBK
    have ht := hC1 (A ∘ θ) O B hO (A.contMDiff.comp_contMDiffOn hθ) hB hBO
      (fun z hz => hIn _ (hBK hz))
    have halign := pullback_roundRegularParameters S Q f hf
    have heq (z : V) (hz : z ∈ O) :
        pullbackMetricCoefficients S.regionMetric (A ∘ θ) z =
          pullbackMetricCoefficients (smoothConeMetric Q.gQuot) θ z := by
      ext v w
      rw [← halign, pullbackMetricCoefficients_apply, pullbackMetricCoefficients_apply,
        Diffeomorph.pullbackMetricCross_inner,
        mfderiv_comp z (A.contMDiff.mdifferentiable (by simp) _)
          ((hθ.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp))]
      rfl
    have hd (z : V) (hz : z ∈ B) :
        pullbackMetricCoefficients S.regionMetric (A ∘ θ) =ᶠ[𝓝 z]
          pullbackMetricCoefficients (smoothConeMetric Q.gQuot) θ :=
      Filter.eventually_of_mem (hO.mem_nhds (hBO hz)) heq
    exact ⟨ht.1.congr_right (fun z hz => heq z (hBO hz)),
      ht.2.congr_right (fun z hz => (hd z hz).fderiv_eq)⟩
  let t := min (min (a/2) (1:ℝ)) (ε/4)
  have ht : 0 < t := lt_min (lt_min (half_pos ha) zero_lt_one) (by positivity)
  have ht₁ : t ≤ a/2 := (min_le_left ..).trans (min_le_left ..)
  have ht₂ : t ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  have htε : t ≤ ε/4 := min_le_right ..
  have hd₀ : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hW := eventually_radial_comparison W' (max B (b+1)) ht
  filter_upwards [hW,hd₀.eventually_lt_const ht,hcap (b+1),
    Metric.tendstoUniformlyOn_iff.mp hmark t ht] with i hrad hsmall hcap' hmark'
  have hrad' (x : M (α i)) (hx : dist x (p (α i)) ≤ max B (b+1)) :
      |dist (W'.map i x) vertex - dist x (p (α i))| < t := hrad x hx
  refine ⟨fun z hz => ⟨trivial,hS i (hIn z hz)⟩,?_,?_,?_⟩
  · have hm := isRoundShellMetricApproximation_comp Q S.regionMetric (g (α i)) A
      (pullback_roundRegularParameters S Q f hf) (E i) (hG i)
    intro z hz u w
    exact (hm z hz u w).trans (by gcongr; linarith)
  · intro z hz
    have hw := hrad' (E i (A z)) ((hB i _ (hIn z hz)).trans (le_max_left ..))
    have hnear : dist (A z).val (W'.map i (E i (A z))) < t := hmark' _ (hIn z hz)
    have hR : dist (A z).val vertex = z.1.val := roundRegularParameters_radius S Q f z
    have hdiff := abs_dist_sub_le (A z).val (W'.map i (E i (A z))) vertex
    change |dist (E i (A z)) (p (α i)) - z.1.val| < ε
    rw [hR] at hdiff
    rw [abs_lt] at hw ⊢; rw [abs_le] at hdiff
    constructor <;> linarith
  · intro x hx hx'
    change a ≤ dist x (p (α i)) at hx
    change dist x (p (α i)) ≤ b at hx'
    have hb1 : dist x (p (α i)) < b+1 := by linarith
    have hh := hrad' x (hb1.le.trans (le_max_right ..))
    have hy := abs_lt.mp hh
    have hmem := mem_image_roundShell_of_radius S Q (half_pos ha) f (W'.map i x)
      (by linarith : a/2 ≤ _) (by linarith : _ ≤ b+1)
    have htarg := hcap' x hb1 (self_subset_cthickening _ hmem)
    refine ⟨⟨htarg,trivial⟩,?_⟩
    have hnear : dist ((E i).symm x).val (W'.map i x) < 2/((i:ℝ)+1) := hback i x htarg
    have hdiff := abs_dist_sub_le ((E i).symm x).val (W'.map i x) vertex
    have hR := roundRegularParameters_radius S Q f (A.symm ((E i).symm x))
    change dist (A (A.symm ((E i).symm x))).val vertex = _ at hR
    rw [A.apply_symm_apply] at hR
    rw [hR] at hdiff
    change |(A.symm ((E i).symm x)).1.val - dist x (p (α i))| < ε
    rw [abs_lt] at hh ⊢; rw [abs_le] at hdiff
    have hfrac : 2 / ((i:ℝ)+1) < 2*t := by
      convert mul_lt_mul_of_pos_left hsmall (by norm_num : (0:ℝ) < 2) using 1; ring
    constructor <;> linarith

end DifferentialGeometry.FourManifold
