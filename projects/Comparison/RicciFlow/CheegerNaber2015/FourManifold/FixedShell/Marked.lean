/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.Original
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.Alignment
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.Radial

/-! The smooth quotient coordinates realized in the original manifolds on every compact shell. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Metric.SplitCone DifferentialGeometry.Geometry
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "E" => Coordinates 4
variable {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- On every fixed annulus strictly inside the punctured limit ball, the same true
spherical quotient parametrizes original smooth charts. Both radial markings and the
original metric through its first derivatives are controlled on that one sequence. -/
theorem exists_marked_C1_roundShell_subsequence_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
      (riemannianBallOf (g i) (p i) 1))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (b : Y) (R : RoundRadialModel b)
    {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) (hu : u < 4) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ _C : ExpandingPointedComparisons p b,
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ e : ∀ i, PartialDiffeomorph J (𝓡 4)
      (positiveRadius × R.quotient.Q) (M (σ i)) ∞,
      HasC1PullbackConvergence (smoothConeMetric R.quotient.gQuot) (fun i => g (σ i))
        (fun i => e i) (roundShell R.quotient a u) ∧ ∀ ε > 0, ∀ᶠ i in atTop,
        IsMarkedRoundShellApproximation R.quotient (g (σ i)) (p (σ i)) a u ε (e i) := by
  let := R.region.atlas
  let := R.region.manifold
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C
  let l := min a 1 / 4
  let c := (max u 1 + 4) / 2
  have hl : 0 < l := div_pos (lt_min ha zero_lt_one) (by norm_num)
  have hla : l < a := by dsimp [l]; linarith [min_le_left a 1]
  have hl₁ : l < 1 := by dsimp [l]; linarith [min_le_right a 1]
  have hx : max u 1 < 4 := max_lt hu (by norm_num)
  have huc : u < c := by dsimp [c]; linarith [le_max_left u 1]
  have hc₁ : 1 < c := by dsimp [c]; linarith [le_max_right u 1]
  have hc : c < 4 := by dsimp [c]; linarith
  obtain ⟨D⟩ := R.region.nonempty_radialDilation (sq_pos_of_pos hl) (show c ^ 2 < 16 by nlinarith)
  obtain ⟨A,hF,hAs,hAt⟩ := R.exists_partial_parameters D hl hl₁ hc₁
  let Q := R.quotient
  have hr (z) (hz : z ∈ A.source) : dist (A z).val b = z.1.val := by
    rw [hF]
    exact R.radius_parameters D hl hl₁ hc₁ _ (by rwa [hAs] at hz) _
  have hm (z) (hz : z ∈ A.source) (v w : TangentSpace J z) :
      R.region.metric.inner (A z) (mfderiv J (𝓡 4) A z v) (mfderiv J (𝓡 4) A z w) =
        (smoothConeMetric Q.gQuot).inner z v w := by
    rw [hF]
    exact R.parameters_isometric_differential D hl hl₁ hc₁ z (by rwa [hAs] at hz) v w
  let t := (l + a)/2
  let T := (u + c)/2
  have ht : l < t := by dsimp [t]; linarith
  have hta : t < a := by dsimp [t]; linarith
  have huT : u < T := by dsimp [T]; linarith
  have hT : T < c := by dsimp [T]; linarith
  let K := A '' roundShell Q t T
  have hS (z : positiveRadius × Q.Q) (hz : z ∈ roundShell Q t T) : z ∈ A.source :=
    hAs.symm ▸ (show z.1.val ∈ Ioo l c from ⟨ht.trans_le hz.1,hz.2.trans_lt hT⟩)
  have hcompact : IsCompact K := (isCompact_roundShell Q (hl.trans ht)).image_of_continuousOn
    (A.contMDiffOn_toFun.continuousOn.mono hS)
  have hne : K.Nonempty :=
    (roundShell_nonempty Q (hl.trans ht) (hta.le.trans (hau.trans huT.le))).image A
  obtain ⟨σ,E',d,hσ,_hd,hsrc,hg',hC1,hmark,hback,⟨B,hB⟩,hcap⟩ :=
    exists_marked_C1_embeddings_of_fixed_window g hg p hδ hδ₀ hRic hv hvol hpin b R.region
      hcompact hne C
  let W := C.reindex σ hσ
  have hsub : roundShell Q a u ⊆ roundShell Q t T :=
    fun _ hz => ⟨hta.le.trans hz.1,hz.2.trans huT.le⟩
  have hIn : MapsTo A (roundShell Q a u) K := fun _ hz => mem_image_of_mem _ (hsub hz)
  refine ⟨σ,hσ,fun i => A.trans (E' i),hasC1PullbackConvergence_partial_comp hm _ _ hC1
    (hsub.trans hS) hIn,fun ε hε => ?_⟩
  let η := min (min (a-t) (T-u)) (ε/4) / 4
  have hη : 0 < η := div_pos (lt_min (lt_min (sub_pos.mpr hta) (sub_pos.mpr huT))
    (by positivity)) (by norm_num)
  have hmin := min_le_left (min (a-t) (T-u)) (ε/4)
  have h₁ : 4*η ≤ a-t := by dsimp [η]; linarith [hmin.trans (min_le_left ..)]
  have h₂ : 4*η ≤ T-u := by dsimp [η]; linarith [hmin.trans (min_le_right ..)]
  have hε' : 4*η ≤ ε/4 := by dsimp [η]; linarith [min_le_right (min (a-t) (T-u)) (ε/4)]
  have hd₀ : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_radial_comparison W (max B T) hη,hd₀.eventually_lt_const hη,
    hcap T,Metric.tendstoUniformlyOn_iff.mp hmark η hη] with i hrad hsmall hcap' hmark'
  refine ⟨fun z hz => ⟨hS _ (hsub hz),hsrc i (hIn hz)⟩,?_,?_,?_⟩
  · have happrox := isRoundShellMetricApproximation_partial_comp hm (g (σ i)) (E' i) (hg' i)
    intro z hz v w
    exact (happrox z hz v w).trans (by gcongr; linarith)
  · intro z hz
    have hw := hrad (E' i (A z)) ((hB i _ (hIn hz)).trans (le_max_left ..))
    have hnear : dist (A z).val (W.map i (E' i (A z))) < η := hmark' _ (hIn hz)
    have hdiff := abs_dist_sub_le (A z).val (W.map i (E' i (A z))) b
    rw [hr z (hS _ (hsub hz))] at hdiff
    change |dist (E' i (A z)) (p (σ i)) - z.1.val| < ε
    rw [abs_lt] at hw ⊢
    rw [abs_le] at hdiff
    constructor <;> linarith
  · intro x hx hx'
    change a ≤ dist x (p (σ i)) at hx
    change dist x (p (σ i)) ≤ u at hx'
    have hxT := hx'.trans_lt huT
    have hh := hrad x (hxT.le.trans (le_max_right ..))
    have hy := abs_lt.mp hh
    let y := W.map i x
    have hyt : t ≤ dist y b := by dsimp [y]; linarith
    have hyT : dist y b ≤ T := by dsimp [y]; linarith
    let w : puncturedFourBall b := ⟨y,⟨(hl.trans ht).trans_le hyt,hyT.trans_lt (hT.trans hc)⟩⟩
    have hw : w ∈ A.target := hAt.symm ▸
      (show markedRadius b w ∈ Ioo l c from ⟨ht.trans_le hyt,hyT.trans_lt hT⟩)
    have hrw := hr _ (A.map_target hw)
    rw [A.right_inv hw] at hrw
    have hk : y ∈ Subtype.val '' K := ⟨w,⟨A.symm w,⟨hyt.trans_eq hrw,hrw.symm.trans_le hyT⟩,
      A.right_inv hw⟩,rfl⟩
    have htarget := hcap' x hxT (self_subset_cthickening _ hk)
    let z := (E' i).symm x
    have hnear : dist z.val y < 2/((i:ℝ)+1) := hback i x htarget
    have hdiff := abs_le.mp (abs_dist_sub_le z.val y b)
    have hfrac : 2/((i:ℝ)+1) < 2*η := by
      convert mul_lt_mul_of_pos_left hsmall (by norm_num : (0:ℝ) < 2) using 1; ring
    have hz : z ∈ A.target := hAt.symm ▸ (show markedRadius b z ∈ Ioo l c from
      ⟨by change l < dist z.val b; linarith,
       by change dist z.val b < c; linarith⟩)
    refine ⟨⟨htarget,hz⟩,?_⟩
    have hrz := hr _ (A.map_target hz)
    rw [A.right_inv hz] at hrz
    change |(A.symm z).1.val - dist x (p (σ i))| < ε
    have he : (A.symm z).1.val = dist z.val b := hrz.symm
    rw [he,abs_lt]
    constructor <;> linarith

end DifferentialGeometry.FourManifold
