/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBandRecenter
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Geometry.Metric.Convergence.EuclideanMarkedSheet
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

/-! # Converting a polar whole-band sheet into a cylinder capturing a prescribed point -/
noncomputable section
open Set Filter Manifold Function DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Euc 4) Y] [IsManifold I₄ ∞ Y]

/-- Whole-link chart provided by a single sheet in logarithmic polar coordinates. -/
def polarBandChart {A : ℝ} (f : Euc 4 → Y)
    (h : IsLocalDiffeomorphOn I₄ I₄ ∞ f (roundBandOpen (-A) A))
    (hi : InjOn f (roundBandOpen (-A) A)) : PartialDiffeomorph Ic I₄ RoundCylinder Y ∞ :=
  roundPolarDiffeomorph.trans
    (RicciFlow.Geometry.partialDiffeomorphOfInjOnOpen f (roundBandOpen (-A) A).isOpen h hi)

omit [IsManifold I₄ ∞ Y] in
theorem polarBandChart_source {A : ℝ} (f : Euc 4 → Y)
    (h : IsLocalDiffeomorphOn I₄ I₄ ∞ f (roundBandOpen (-A) A))
    (hi : InjOn f (roundBandOpen (-A) A)) :
    (polarBandChart f h hi).source = univ ×ˢ Ioo (-A) A := by
  ext x
  change (x ∈ univ ∧ roundPolarMap x ∈ roundPolarMap '' (univ ×ˢ Ioo (-A) A)) ↔ _
  simp [roundPolarMap_injective.mem_set_image]

omit [IsManifold I₄ ∞ Y] in
theorem polarBandChart_apply {A : ℝ} (f : Euc 4 → Y)
    (h : IsLocalDiffeomorphOn I₄ I₄ ∞ f (roundBandOpen (-A) A))
    (hi : InjOn f (roundBandOpen (-A) A)) (x : RoundCylinder) :
    polarBandChart f h hi x = f (roundPolarMap x) := rfl

private theorem inverse_polar_derivative (x : RoundCylinder) (v : TangentSpace Ic x) :
    mfderiv I₄ Ic roundPolarDiffeomorph.symm (roundPolarMap x) (mfderiv Ic I₄ roundPolarMap x v)
      = v := by
  have hd := mfderiv_comp_apply x
    (roundPolarDiffeomorph.symm.mdifferentiableAt (by simp)
      (roundPolarDiffeomorph.map_source (mem_univ x)))
    (roundPolarMap_localDiffeomorph.mdifferentiable (by decide) x) v
  have he : roundPolarDiffeomorph.symm ∘ roundPolarMap = id := funext fun z =>
    roundPolarDiffeomorph.left_inv (mem_univ z)
  have hm := congrArg (fun f : RoundCylinder → RoundCylinder =>
    (mfderiv Ic Ic f x v : Euc 3 × ℝ)) he
  exact hd.symm.trans (hm.trans (by simp; rfl))

/-- The geometric quadratic bounds on a compact whole cylinder follow from the
actual stage tensors converging on the wider polar sheet. -/
theorem eventually_polarBandChart_quadratic [T2Space Y] {A W : ℝ} (hWA : W < A)
    (t : Iio (0 : ℝ)) (G : ℕ → SmoothRiemannianMetric I₄ Y) (f : ℕ → Euc 4 → Y)
    (h : ∀ n, IsLocalDiffeomorphOn I₄ I₄ ∞ (f n) (roundBandOpen (-A) A))
    (hi : ∀ n, InjOn (f n) (roundBandOpen (-A) A))
    (hc : MapCInfConvergenceOnCompacts (roundBandOpen (-A) A)
      (fun n => pullbackMetricCoefficients (G n) (f n))
      (pullbackMetricCoefficients (cylinderSliceMetric t) roundPolarDiffeomorph.symm)) :
    ∀ᶠ n in atTop, ∀ x ∈ (univ : Set RoundLink) ×ˢ Icc (-W) W, ∀ v : TangentSpace Ic x,
      let F := polarBandChart (f n) (h n) (hi n)
      let w := mfderiv Ic I₄ F x v
      (G n).inner (F x) w w ≤ 2 ^ 2 * (cylinderSliceMetric t).inner x v v ∧
        (cylinderSliceMetric t).inner x v v ≤ 2 ^ 2 * (G n).inner (F x) w w := by
  let U := roundBandOpen (-A) A
  let K := (univ : Set RoundLink) ×ˢ Icc (-W) W
  have hKU : K ⊆ univ ×ˢ Ioo (-A) A := fun x hx =>
    ⟨mem_univ _,by linarith [hx.2.1],by linarith [hx.2.2]⟩
  have hKR : roundPolarMap '' K ⊆ U := image_mono hKU
  have hcompact : IsCompact ((Subtype.val : U → Euc 4) ⁻¹' (roundPolarMap '' K)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage'
      ((isCompact_univ.prod isCompact_Icc).image roundPolarMap_smooth.continuous)
      (by simpa only [Subtype.range_coe] using hKR)
  have hc' := intrinsic_convergence_of_marked_sheet U G (cylinderSliceMetric t) f
    roundPolarDiffeomorph.symm h (roundBandInverse_isLocalDiffeomorphOn (-A) A) hc
  filter_upwards [hc'.eventually_quadratic_bounds hcompact (show 0 < (1 / 2 : ℝ) by norm_num)]
    with n hn x hx v
  let y : U := ⟨roundPolarMap x,hKR (mem_image_of_mem _ hx)⟩
  let w := mfderiv Ic I₄ roundPolarMap x v
  have hh := hn y (mem_image_of_mem _ hx) w
  have h₁ := localPullMetric_inner (G n) (fun z : U => f n z)
    (isLocalDiffeomorph_restrict_open U (h n)) y w w
  have h₂ := localPullMetric_inner (cylinderSliceMetric t)
    (fun z : U => roundPolarDiffeomorph.symm z.val)
    (isLocalDiffeomorph_restrict_open U (roundBandInverse_isLocalDiffeomorphOn (-A) A)) y w w
  have he : roundPolarDiffeomorph.symm (roundPolarMap x) = x :=
    roundPolarDiffeomorph.left_inv (mem_univ x)
  have hd := mfderiv_comp_apply x
    ((h n y).mdifferentiableAt (by decide)) (roundPolarMap_localDiffeomorph.mdifferentiable
      (by decide) x) v
  change mfderiv Ic I₄ (f n ∘ roundPolarMap) x v = _ at hd
  have hmodel : (roundBandMetric t (-A) A).inner y w w = (cylinderSliceMetric t).inner x v v := by
    refine h₂.trans ?_
    rw [mfderiv_restrict_open]
    exact congrArg₂ (fun (z : RoundCylinder) (w : Euc 3 × ℝ) =>
      (cylinderSliceMetric t).inner z w w) he (inverse_polar_derivative x v)
  unfold roundBandMetric at hmodel
  rw [h₁,hmodel] at hh
  rw [mfderiv_restrict_open] at hh
  dsimp only [y,w] at hh
  let v' := mfderiv Ic I₄ (f n ∘ roundPolarMap) x v
  change (G n).inner (f n (roundPolarMap x)) v' v' ≤ 2 ^ 2 * (cylinderSliceMetric t).inner x v v ∧
    (cylinderSliceMetric t).inner x v v ≤ 2 ^ 2 * (G n).inner (f n (roundPolarMap x)) v' v'
  simp only [v',hd]
  have hn₀ : 0 ≤ (cylinderSliceMetric t).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((cylinderSliceMetric t).pos x v hv).le
  have numeric (A B : ℝ) (hB : 0 ≤ B)
      (h : (1-1 / 2) * B ≤ A ∧ A ≤ (1 + 1 / 2) * B) : A ≤ 2 ^ 2 * B ∧ B ≤ 2 ^ 2 * A := by
    constructor <;> linarith [h.1,h.2]
  exact numeric _ _ hn₀ hh

/-- A marked physical point stays in a uniform middle slab whenever one point of the
inner sheet remains within controlled ambient distance. All maps and distances
here are those of the original approximating sequence. -/
theorem eventually_mark_in_polar_middle [T2Space Y] {A W b r d s L : ℝ}
    (hWA : W < A) (t : Iio (0 : ℝ)) (G : ℕ → SmoothRiemannianMetric I₄ Y)
    (f : ℕ → Euc 4 → Y) (h : ∀ n, IsLocalDiffeomorphOn I₄ I₄ ∞ (f n) (roundBandOpen (-A) A))
    (hi : ∀ n, InjOn (f n) (roundBandOpen (-A) A))
    (hc : MapCInfConvergenceOnCompacts (roundBandOpen (-A) A)
      (fun n => pullbackMetricCoefficients (G n) (f n))
      (pullbackMetricCoefficients (cylinderSliceMetric t) roundPolarDiffeomorph.symm))
    (q : RoundLink) (hd : 0 ≤ d)
    (hdiam : ∀ x y, riemannianEDistOf (scaleMetric (-4 * (t : ℝ))
      (by linarith [show (t : ℝ) < 0 from t.2])
      (roundMetric (E := Euc 4) (n := 3))) x y ≤ ENNReal.ofReal d)
    (hs : 0 < s) (hr : 2 * (d + s) < r) (hb : 12 * r < b) (hW : d + b < W)
    (hL : L ≤ 5 * r) (hL₀ : 0 ≤ L) (p : ℕ → Y)
    (hnear : ∀ᶠ n in atTop, ∃ y ∈ f n '' (roundBandOpen (-s) s : Set (Euc 4)),
      riemannianEDistOf (G n) (p n) y < ENNReal.ofReal L) :
    ∀ᶠ n in atTop, ∃ x ∈ (univ : Set RoundLink) ×ˢ Ioo (-b) b,
      f n (roundPolarMap x) = p n := by
  filter_upwards [eventually_polarBandChart_quadratic hWA t G f h hi hc,hnear] with n hn hnear
  let F := polarBandChart (f n) (h n) (hi n)
  obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,hclose⟩ := hnear
  exact exists_mark_in_middle_band _ (G n) F q hd hdiam hs hr hb hW hL hL₀
    (by rw [show F.source = _ from polarBandChart_source _ _ _]
        exact fun z hz => ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩)
    (fun z hz v => (hn z hz v).1) (fun z hz v => (hn z hz v).2) (p n)
    ⟨x,⟨mem_univ _,Ioo_subset_Icc_self hx.2⟩,
      (riemannianEDistOf_comm (G n) _ _).trans_le hclose.le⟩

end BryantBlueprint.SphericalEnd
