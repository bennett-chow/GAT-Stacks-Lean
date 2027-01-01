-- Ricci Flow Stacks Project. Cusp geometry in curvature −1/4.
-- DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CuspThickDistanceWindow_S26
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CuspThickDistanceDist_S26
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.TruncationLevelDiam
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CuspThickDistanceVolume_S26
import DifferentialGeometry.Analysis.Integration.Measure.ExponentialTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SmoothBallVolumeContinuity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # The one-dimensional metric limit at the end of a hyperbolic cusp

The model has curvature −1/4, so lengths tangent to its horotori scale
as exp(−s/2). All distances in the estimates below are ambient Riemannian
distances of the complete model, including paths leaving the cusp. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject

universe u
variable {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y) (q : Fin T.count)

/-- The point with torus coordinate x and height s in the chosen cusp.
The estimates below use only nonnegative heights. -/
def cuspPointAt (x : Torus) (s : ℝ) : Y.Carrier := T.cuspMap q (x,halfSpaceOneLift s)

private theorem height_of_lift {s : ℝ} (hs : 0 ≤ s) : (halfSpaceOneLift s).val 0 = s :=
  (show max s 0 = s by exact max_eq_left hs)

/-- The height difference bounds the ambient distance below, even if a path
leaves the coordinate chart. -/
theorem cusp_height_difference_le_distance (x y : Torus) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ENNReal.ofReal (t-s) ≤ riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · rw [riemannianEDistOf_comm]
    have hout : cuspPointAt T q x s ∉ T.cuspMap q '' {p : CuspHalfSpace | s < p.2.val 0} := by
      rintro ⟨p,hp,he⟩
      have heq : p = (x,halfSpaceOneLift s) := (T.cuspEmbedding q).isEmbedding.injective he
      rw [heq] at hp
      exact (lt_irrefl s) (by simpa only [mem_ofPred_eq,height_of_lift hs] using hp)
    have h := Ch12.ofReal_height_sub_le_edist_S26 T q (y,halfSpaceOneLift t) hs
      (by simpa only [height_of_lift (hs.trans ht)] using hlt) hout
    simpa only [height_of_lift (hs.trans ht),cuspPointAt] using h
  · simp

/-- A vertical segment high in a cusp realizes the ambient distance. -/
theorem cusp_vertical_distance (x : Torus) {s t : ℝ} (hs : 2 ≤ s) (ht : s ≤ t) :
    riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q x t) = ENNReal.ofReal (t-s) := by
  refine le_antisymm ?_ (cusp_height_difference_le_distance T q x x (by linarith) ht)
  have h := Ch12.edist_cusp_ray_le_S26 (Ch12.truncationAtLevel_C1 T hs) q x (z:=t-s) (sub_nonneg.mpr ht)
  rw [Ch12.truncationAtLevel_cuspMap_C1, Ch12.truncationAtLevel_cuspMap_C1] at h
  simpa only [height_of_lift (le_refl (0:ℝ)),height_of_lift (sub_nonneg.mpr ht),zero_add,sub_add_cancel,cuspPointAt] using h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace in
/-- A uniform horizontal travel bound at every depth in this particular cusp. -/
theorem cusp_horizontal_distance_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y : Torus) {s : ℝ}, 2 ≤ s →
      riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y s) ≤
        ENNReal.ofReal (Real.exp (-s/2)*D) := by
  have htwo : (2:ℝ) ≤ 2 := le_refl _
  obtain ⟨D,hD,hs⟩ := Ch12.truncationAtLevel_slice_diam_C1 T htwo q
  refine ⟨D,hD,?_⟩
  intro x y s hs'
  obtain ⟨f,hf,h0,h1,hv⟩ := hs x y (z:=s-2) (by linarith)
  have hspeed (a : ℝ) (_ : a ∈ Ioo (0:ℝ) 1) :
      Real.sqrt (Y.metric.inner (f a) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) f a 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) f a 1)) ≤ Real.exp (-s/2)*D := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Real.exp_pos _).le hD,?_⟩
    simpa only [show (2:ℝ)+(s-2)=s by ring] using (hv a).1
  have hd := riemannianEDistOf_le_of_curve_speed_bound Y.metric (γ:=f) zero_le_one
    (hf.contMDiffOn.of_le (by simp)) hspeed
  rw [h0,h1,Ch12.truncationAtLevel_cuspMap_C1,Ch12.truncationAtLevel_cuspMap_C1] at hd
  simpa only [height_of_lift (sub_nonneg.mpr hs'),sub_add_cancel,sub_zero,ENNReal.ofReal_one,mul_one,cuspPointAt] using hd

/-- Height is an additive approximation to the ambient distance on every
bounded-depth window. The error is at most the cost of traveling across one
torus at the lower endpoint. -/
theorem cusp_interval_distance_bounds :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y : Torus) {s t : ℝ}, 2 ≤ s → s ≤ t →
      ENNReal.ofReal (t-s) ≤ riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) ∧
      riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) ≤
        ENNReal.ofReal (t-s+Real.exp (-s/2)*D) := by
  obtain ⟨D,hD,hcross⟩ := cusp_horizontal_distance_bound T q
  refine ⟨D,hD,?_⟩
  intro x y s t hs ht
  refine ⟨cusp_height_difference_le_distance T q x y (by linarith) ht,?_⟩
  have h := (riemannianEDistOf_triangle Y.metric (cuspPointAt T q x s) (cuspPointAt T q y s) (cuspPointAt T q y t)).trans
    (add_le_add (hcross x y hs) (cusp_vertical_distance T q y hs ht).le)
  rwa [←ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hD) (sub_nonneg.mpr ht),add_comm] at h

/-- Traveling horizontally at the starting height and then vertically gives
one bound in either direction, also for a ball centered at a moving point. -/
theorem cusp_travel_from_start :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y : Torus) {s t : ℝ}, 2 ≤ s → 2 ≤ t →
      ENNReal.ofReal |t-s| ≤ riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) ∧
      riemannianEDistOf Y.metric (cuspPointAt T q x s) (cuspPointAt T q y t) ≤
        ENNReal.ofReal (|t-s| + Real.exp (-s/2)*D) := by
  obtain ⟨D,hD,hcross⟩ := cusp_horizontal_distance_bound T q
  refine ⟨D,hD,?_⟩
  intro x y s t hs ht
  have hvertical : riemannianEDistOf Y.metric (cuspPointAt T q y s) (cuspPointAt T q y t) = ENNReal.ofReal |t-s| := by
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),cusp_vertical_distance T q y hs h]
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),riemannianEDistOf_comm,cusp_vertical_distance T q y ht h]
  constructor
  · rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact cusp_height_difference_le_distance T q x y (by linarith) h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),riemannianEDistOf_comm]
      exact cusp_height_difference_le_distance T q y x (by linarith) h
  · have bound := (riemannianEDistOf_triangle Y.metric (cuspPointAt T q x s) (cuspPointAt T q y s) (cuspPointAt T q y t)).trans
      (add_le_add (hcross x y hs) hvertical.le)
    rwa [←ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hD) (abs_nonneg _),add_comm] at bound

/-- On a ball of fixed radius the height coordinate contains every offset of
the corresponding interval. Its distortion on the entire height window is
at most the width of the widest horotorus there, tending to zero with depth. -/
theorem cusp_ball_interval_approximation {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun S : ℝ => Real.exp (-(S-R)/2)*D) atTop (𝓝 0) ∧
      ∀ {S : ℝ}, 2 ≤ S-R → ∀ θ : Torus,
        riemannianBallOf Y.metric (cuspPointAt T q θ S) R ⊆
          T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0-S| < R} ∧
        (∀ u : ℝ, |u| < R → riemannianEDistOf Y.metric (cuspPointAt T q θ S) (cuspPointAt T q θ (S+u)) = ENNReal.ofReal |u|) ∧
        ∀ x y : Torus, ∀ u v : ℝ, |u| ≤ R → |v| ≤ R →
          |u-v| ≤ (riemannianEDistOf Y.metric (cuspPointAt T q x (S+u)) (cuspPointAt T q y (S+v))).toReal ∧
          (riemannianEDistOf Y.metric (cuspPointAt T q x (S+u)) (cuspPointAt T q y (S+v))).toReal ≤
            |u-v|+Real.exp (-(S-R)/2)*D := by
  obtain ⟨D,hD,htravel⟩ := cusp_travel_from_start T q
  have minus : Tendsto (fun S : ℝ => (S-R)/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b+R)] with S hS
    linarith
  have decay : Tendsto (fun S : ℝ => Real.exp (-(S-R)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp minus)
  refine ⟨D,hD,by simpa only [zero_mul] using decay.mul_const D,?_⟩
  intro S hS θ
  have hs : 2 ≤ S := by linarith
  have hheight : (halfSpaceOneLift S).val 0 = S := height_of_lift (by linarith)
  refine ⟨?_,?_,?_⟩
  · simpa only [cuspPointAt,hheight] using Ch12.ball_subset_window_S26 T q (θ,halfSpaceOneLift S) hR (by rw [hheight]; linarith)
  · intro u hu
    have hmin : 2 ≤ S+u := by linarith [(abs_lt.mp hu).1]
    by_cases hu0 : 0 ≤ u
    · simpa only [add_sub_cancel_left,abs_of_nonneg hu0] using cusp_vertical_distance T q θ hs (show S ≤ S+u by linarith)
    · rw [riemannianEDistOf_comm,cusp_vertical_distance T q θ hmin (by linarith),abs_of_neg (by linarith : u<0)]
      congr 1; ring
  · intro x y u v hu hv
    have hu' : 2 ≤ S+u := by linarith [(abs_le.mp hu).1]
    have hv' : 2 ≤ S+v := by linarith [(abs_le.mp hv).1]
    obtain ⟨lo,hi⟩ := htravel x y hu' hv'
    have he : |S+v-(S+u)| = |u-v| := by rw [show S+v-(S+u)=v-u by ring, abs_sub_comm]
    rw [he] at lo hi
    have hlo := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) lo
    have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hlo
    rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hD))] at hhi
    refine ⟨hlo,hhi.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hD))⟩
    linarith [(abs_le.mp hu).1]

/-- An inner height slab lies in the ambient ball about a deep point. For
the outer slab the radius alone suffices. The inner loss is the cost of
crossing a single torus at the center's height. -/
theorem cusp_ball_slab_bounds :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Torus, ∀ {S R : ℝ}, 0 < R → 2 ≤ S-R →
      T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0-S| < R-Real.exp (-S/2)*D} ⊆
        riemannianBallOf Y.metric (cuspPointAt T q x S) R ∧
      riemannianBallOf Y.metric (cuspPointAt T q x S) R ⊆ T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0-S| < R} := by
  obtain ⟨D,hD,htravel⟩ := cusp_travel_from_start T q
  refine ⟨D,hD,?_⟩
  intro x S R hR hS
  have hs : 2 ≤ S := by linarith
  have hheight := height_of_lift (show 0 ≤ S by linarith)
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    change |p.2.val 0-S| < R-Real.exp (-S/2)*D at hp
    have hpos := mul_nonneg (Real.exp_pos (-S/2)).le hD
    have hh : 2 ≤ p.2.val 0 := by linarith [(abs_lt.mp hp).1]
    have h := (htravel x p.1 hs hh).2
    change riemannianEDistOf Y.metric (cuspPointAt T q x S) (T.cuspMap q p) < ENNReal.ofReal R
    have he : cuspPointAt T q p.1 (p.2.val 0) = T.cuspMap q p := congrArg (T.cuspMap q) (Prod.ext rfl (halfSpaceOneLift_val_zero_self p.2))
    rw [he] at h
    exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  · simpa only [cuspPointAt,hheight] using Ch12.ball_subset_window_S26 T q (x,halfSpaceOneLift S) hR (by rw [hheight]; linarith)

end RicciFlowStacksProject
end

/-!
# Exact mass of a cusp slab

The density and image calculations below adapt CuspThickDistanceVolume_S26,
by Ziyang Qin and the DifferentialGeometry contributors, revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f, under the Apache License, Version
2.0. We use equality in the pullback metric in both directions and integrate
the full exponential density on both sides of the horotorus.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Function
open DifferentialGeometry DifferentialGeometry.Integral.Measure GC.Endpoint
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Collapse GC.LongTime GC.LongTime.Ch12
open scoped Manifold ContDiff ENNReal Real
namespace RicciFlowStacksProject
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private local instance : MeasurableSpace E₃ := borel E₃
private local instance : BorelSpace E₃ := ⟨rfl⟩
universe u
variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H) (i : Fin T.count)

/-- The cusp Jacobian is exactly the exponential density times the reference torus density. -/
theorem cusp_angular_volume_density {v : E₃} (hv0 : 0 < v 2) :
    paramDensity H.metric (T.cuspMap i ∘ cuspAngleParam) v =
      cuspAngleConstant * (Real.exp (-v 2) *
        paramDensity (T.cusp i).torusMetric torusAngleParam (cuspCoordEquiv v).1) := by
  set gT := (T.cusp i).torusMetric
  set u := (cuspCoordEquiv v).1
  set B : LinearMap.BilinForm ℝ E₃ :=
    (cuspModelForm gT u (v 2)).compl₁₂ cuspCoordEquiv.toLinearMap cuspCoordEquiv.toLinearMap
    with hB
  have hBapp : ∀ x y : E₃, B x y = cuspModelForm gT u (v 2) (cuspCoordEquiv x) (cuspCoordEquiv y) :=
    fun x y => rfl
  have hsqrt : Real.sqrt (LinearMap.BilinForm.toMatrix
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E₃) B).det =
      cuspAngleConstant * (Real.exp (-v 2) * paramDensity gT torusAngleParam u) :=
    sqrt_det_toMatrix_cuspModelForm_comp gT u (v 2)
  have hsymm : ∀ x y, B x y = B y x := by
    intro x y
    rw [hBapp, hBapp, cuspModelForm_apply, cuspModelForm_apply, gT.symm]
    ring
  have hparam : MDifferentiableAt 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v :=
    (hasMFDerivAt_cuspAngleParam hv0).mdifferentiableAt
  have hmap : MDifferentiableAt halfCollarModel (𝓡 3) (T.cuspMap i) (cuspAngleParam v) :=
    (T.cuspEmbedding i).contMDiff.mdifferentiableAt (by simp)
  have hchain : ∀ x : E₃, mfderiv 𝓘(ℝ, E₃) (𝓡 3) (T.cuspMap i ∘ cuspAngleParam) v x =
      mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) (cuspAngleParam v)
        (mfderiv 𝓘(ℝ, E₃) halfCollarModel cuspAngleParam v x) := by
    intro x
    rw [mfderiv_comp v hmap hparam]
    rfl
  have heq (x : E₃) : H.metric.inner ((T.cuspMap i ∘ cuspAngleParam) v)
      (mfderiv 𝓘(ℝ,E₃) (𝓡 3) (T.cuspMap i ∘ cuspAngleParam) v x)
      (mfderiv 𝓘(ℝ,E₃) (𝓡 3) (T.cuspMap i ∘ cuspAngleParam) v x) = B x x := by
    rw [hchain]
    change H.metric.inner (T.cuspMap i (cuspAngleParam v)) _ _ = _
    rw [T.cuspIsometry i]
    exact metric_inner_mfderiv_cuspAngleParam (T.cusp i) hv0 x x
  have hpos (x : E₃) : 0 ≤ B x x := (heq x) ▸ metric_inner_self_nonneg H.metric _ _
  have lo := rpow_mul_sqrt_det_le_paramDensity H.metric (T.cuspMap i ∘ cuspAngleParam) v hsymm hpos
    (zero_le_one : (0:ℝ) ≤ 1) (fun x => by rw [one_mul]; exact (heq x).symm.le)
  refine le_antisymm (Ch12.paramDensity_cuspMap_cuspAngle_le_S26 T i hv0) ?_
  simpa only [Real.one_rpow,one_mul,hsqrt] using lo

/-- Integrating the cusp density gives the actual volume in the complete model. -/
theorem cusp_volume_image_at_positive_height {S : Set (Torus × ℝ)}
    (hS : MeasurableSet[borel (Torus × ℝ)] S) (hSd : ∀ p ∈ S, 0 < p.2) :
    riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric
        (T.cuspMap i '' ((fun p : Torus × ℝ => (p.1, halfSpaceOneLift p.2)) '' S)) =
      (@Measure.prod Torus ℝ (borel Torus) _
          (riemannianVolumeMeasure torusModel Torus (T.cusp i).torusMetric) volume).withDensity
            (fun p => ENNReal.ofReal (Real.exp (-p.2))) S := by
  set KS := cuspAngleSet S with hKSdef
  set U : Set E₃ := {v | 0 < v 2} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop : Continuous fun v : E₃ => v 2)
  have hKU : KS ⊆ U := fun v hv => hSd _ hv.2
  have hKm : MeasurableSet KS := measurableSet_cuspAngleSet hS
  have hΨ : ContMDiffOn 𝓘(ℝ, E₃) (𝓡 3) 1 (T.cuspMap i ∘ cuspAngleParam) U :=
    ((T.cuspEmbedding i).contMDiff.of_le (by exact_mod_cast le_top)).comp_contMDiffOn
      ((contMDiffOn_cuspAngleParam.mono fun v (hv : 0 < v 2) => hv.le).of_le
        (by exact_mod_cast le_top))
  have hinj : InjOn (T.cuspMap i ∘ cuspAngleParam) KS := by
    intro v hv v' hv' h
    exact injOn_cuspAngleParam ⟨hv.1, (hKU hv).le⟩ ⟨hv'.1, (hKU hv').le⟩
      ((T.cuspEmbedding i).isEmbedding.injective h)
  have hT : T.cuspMap i '' ((fun p : Torus × ℝ => (p.1, halfSpaceOneLift p.2)) '' S) =
      (T.cuspMap i ∘ cuspAngleParam) '' KS := by
    rw [image_lift_eq_image_cuspAngleSet, image_comp]
  rw [hT, riemannianVolumeMeasure_image_eq H.metric hUo hKm hKU hΨ hinj,
    ← setLIntegral_cuspAngleSet_eq (T.cusp i).torusMetric hS]
  refine setLIntegral_congr_fun hKm fun v hv => ?_
  rw [cusp_angular_volume_density T i (hKU hv)]


/-- Integrating the density from a to b subtracts two exponential tails. -/
theorem cusp_slab_volume {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric
      (T.cuspMap i '' {p : CuspHalfSpace | a < p.2.val 0 ∧ p.2.val 0 < b}) =
      riemannianVolumeMeasure torusModel Torus (T.cusp i).torusMetric univ *
        ENNReal.ofReal (Real.exp (-a)-Real.exp (-b)) := by
  let : MeasurableSpace Torus := borel Torus
  let : BorelSpace Torus := ⟨rfl⟩
  let W : Set (Torus × ℝ) := univ ×ˢ Ioo a b
  have hW : MeasurableSet[borel (Torus × ℝ)] W :=
    measurableSet_borel_of_prod (MeasurableSet.univ.prod measurableSet_Ioo)
  have hE : {p : CuspHalfSpace | a < p.2.val 0 ∧ p.2.val 0 < b} =
      (fun p : Torus × ℝ => (p.1,halfSpaceOneLift p.2)) '' W := by
    ext p
    constructor
    · intro hp
      exact ⟨(p.1,p.2.val 0),⟨mem_univ _,hp⟩,Prod.ext rfl (halfSpaceOneLift_val_zero_self p.2)⟩
    · rintro ⟨⟨x,s⟩,hs,rfl⟩
      change a < (halfSpaceOneLift s).val 0 ∧ (halfSpaceOneLift s).val 0 < b
      change a < max s 0 ∧ max s 0 < b
      rw [max_eq_left (ha.trans hs.2.1.le)]
      exact hs.2
  rw [hE,cusp_volume_image_at_positive_height T i hW (fun p hp => ha.trans_lt hp.2.1)]
  let μ := riemannianVolumeMeasure torusModel Torus (T.cusp i).torusMetric
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-s))
  let ν := (volume : Measure ℝ).withDensity f
  have hf : Measurable f := by dsimp [f]; fun_prop
  change (μ.prod volume).withDensity (fun p => f p.2) (univ ×ˢ Ioo a b) = _
  rw [←prod_withDensity_right hf,Measure.prod_prod]
  congr 1
  change ν (Ioo a b) = _
  have tail (t : ℝ) : ν (Ioi t) = ENNReal.ofReal (Real.exp (-t)) :=
    (withDensity_apply _ measurableSet_Ioi).trans (lintegral_exp_neg_Ioi t)
  have closed : ν (Ici b) = ν (Ioi b) := by
    rw [withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ioi,
      restrict_Ioi_eq_restrict_Ici]
  rcases lt_or_eq_of_le hab with h | rfl
  · have sub : Ici b ⊆ Ioi a := fun x hx => h.trans_le hx
    have seteq : Ioo a b = Ioi a \ Ici b := by ext x; simp
    have hfin : ν (Ici b) ≠ ⊤ := by rw [closed,tail]; exact ENNReal.ofReal_ne_top
    rw [seteq,measure_sdiff sub measurableSet_Ici.nullMeasurableSet hfin,closed,tail,tail,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  · simp

end RicciFlowStacksProject
end

/-! # Volume per unit horotorus area for a deep hyperbolic cusp ball -/
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
open GC.Endpoint GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject
universe u

variable {Y : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation Y) (q : Fin T.count)

/-- The reference flat torus area multiplied by the area scale at height s. -/
def cuspSectionAreaAt (s : ℝ) : ℝ :=
  (riemannianVolumeMeasure torusModel Torus (T.cusp q).torusMetric univ).toReal * Real.exp (-s)

theorem cuspSectionAreaAt_pos (s : ℝ) : 0 < cuspSectionAreaAt T q s := by
  let : MeasurableSpace Torus := borel Torus
  let : BorelSpace Torus := ⟨rfl⟩
  let g := (T.cusp q).torusMetric
  let μ := riemannianVolumeMeasure torusModel Torus g
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  exact mul_pos (ENNReal.toReal_pos (ne_of_gt (isOpen_univ.measure_pos μ univ_nonempty)) (measure_ne_top μ univ)) (Real.exp_pos _)

/-- A height interval of half-width r has exact volume 2 sinh(r) times the area
of its middle horotorus. -/
theorem cusp_symmetric_slab_volume {S r : ℝ} (hr : 0 ≤ r) (hS : r ≤ S) :
    (riemannianVolumeMeasure (𝓡 3) Y.Carrier Y.metric
      (T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0-S| < r})).toReal =
      cuspSectionAreaAt T q S * (2*Real.sinh r) := by
  have hset : {p : CuspHalfSpace | |p.2.val 0-S| < r} =
      {p : CuspHalfSpace | S-r < p.2.val 0 ∧ p.2.val 0 < S+r} := by
    ext p
    change |p.2.val 0 - S| < r ↔ _
    rw [abs_lt]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  have hleft : Real.exp (-(S-r)) = Real.exp (-S)*Real.exp r := by rw [←Real.exp_add]; congr 1; ring
  have hright : Real.exp (-(S+r)) = Real.exp (-S)*Real.exp (-r) := by rw [←Real.exp_add]; congr 1; ring
  have hn := sub_nonneg.mpr (Real.exp_le_exp.mpr (show -(S+r) ≤ -(S-r) by linarith))
  rw [hset,cusp_slab_volume T q (sub_nonneg.mpr hS) (by linarith),ENNReal.toReal_mul,ENNReal.toReal_ofReal hn]
  rw [hleft,hright,cuspSectionAreaAt,Real.sinh_eq]
  ring

/-- Bounds for the full ambient ball, divided by the area at its center
height. The error in the inner half-width is the diameter scale of one torus. -/
theorem cusp_ball_volume_area_bounds :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Torus, ∀ {S r : ℝ}, 0 < r → 2 ≤ S-r → Real.exp (-S/2)*D ≤ r →
      2*Real.sinh (r-Real.exp (-S/2)*D) ≤ (ballVolume Y.metric (cuspPointAt T q x S) r).toReal/cuspSectionAreaAt T q S ∧
      (ballVolume Y.metric (cuspPointAt T q x S) r).toReal/cuspSectionAreaAt T q S ≤ 2*Real.sinh r := by
  obtain ⟨D,hD,hslabs⟩ := cusp_ball_slab_bounds T q
  refine ⟨D,hD,?_⟩
  intro x S r hr hS hgap
  let μ := riemannianVolumeMeasure (𝓡 3) Y.Carrier Y.metric
  let V := fun r : ℝ => μ (T.cuspMap q '' {p : CuspHalfSpace | |p.2.val 0 - S| < r})
  let gap := Real.exp (-S/2)*D
  have hg0 : 0 ≤ gap := mul_nonneg (Real.exp_pos _).le hD
  have fin (M : Set Y.Carrier) : μ M ≠ ⊤ := ne_top_of_le_ne_top Y.finite_volume.ne (measure_mono (subset_univ _))
  obtain ⟨hL,hU⟩ := hslabs x hr hS
  have lo : (V (r-gap)).toReal ≤ (ballVolume Y.metric (cuspPointAt T q x S) r).toReal := ENNReal.toReal_mono (fin _) (measure_mono hL)
  have hi : (ballVolume Y.metric (cuspPointAt T q x S) r).toReal ≤ (V r).toReal := ENNReal.toReal_mono (fin _) (measure_mono hU)
  have hmodel (d : ℝ) (hd : 0 ≤ d) (hdS : d ≤ S) : (V d).toReal = cuspSectionAreaAt T q S * (2*Real.sinh d) :=
    cusp_symmetric_slab_volume T q hd hdS
  rw [hmodel (r-gap) (sub_nonneg.mpr hgap) (by linarith)] at lo
  rw [hmodel r hr.le (by linarith)] at hi
  constructor
  · apply (le_div_iff₀ (cuspSectionAreaAt_pos T q S)).mpr
    change (2*Real.sinh (r-gap))*cuspSectionAreaAt T q S ≤ _
    rwa [mul_comm] at lo
  · apply (div_le_iff₀ (cuspSectionAreaAt_pos T q S)).mpr
    simpa only [mul_comm] using hi

/-- The limiting ball volume per unit area, for any moving center on the
horotorus and any radii tending to a positive R. -/
theorem deep_cusp_ball_volume_per_area {ι : Type*} {l : Filter ι} (s r : ι → ℝ) (θ : ι → Torus)
    {R : ℝ} (hR : 0 < R) (hs : Tendsto s l atTop) (hr : Tendsto r l (𝓝 R)) :
    Tendsto (fun j => (ballVolume Y.metric (cuspPointAt T q (θ j) (s j)) (r j)).toReal /
      cuspSectionAreaAt T q (s j)) l (𝓝 (2*Real.sinh R)) := by
  obtain ⟨D,hD,hballs⟩ := cusp_ball_volume_area_bounds T q
  let e := fun j => Real.exp (-(s j)/2)*D
  have hhalf : Tendsto (fun j => s j/2) l atTop := by
    apply tendsto_atTop.mpr
    intro A
    filter_upwards [tendsto_atTop.mp hs (2*A)] with j hj
    linarith
  have hdec : Tendsto e l (𝓝 0) := by
    simpa only [e,neg_div,Function.comp_def,zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hhalf)).mul_const D
  have hl : Tendsto (fun j => 2*Real.sinh (r j-e j)) l (𝓝 (2*Real.sinh R)) := by
    simpa only [sub_zero,Function.comp_def] using (Real.continuous_sinh.continuousAt.tendsto.comp (hr.sub hdec)).const_mul 2
  have hu : Tendsto (fun j => 2*Real.sinh (r j)) l (𝓝 (2*Real.sinh R)) :=
    (Real.continuous_sinh.continuousAt.tendsto.comp hr).const_mul 2
  have bounds := (show ∀ᶠ j in l, 0 < r j ∧ r j < R+1 ∧ e j < r j from
    ((hr.eventually_const_lt hR).and ((hr.eventually_lt_const (show R < R+1 by linarith)).and
      (hdec.eventually_lt hr hR))))
  let V (j : ι) := (ballVolume Y.metric (cuspPointAt T q (θ j) (s j)) (r j)).toReal/cuspSectionAreaAt T q (s j)
  have pair : ∀ᶠ j in l, 2*Real.sinh (r j-e j) ≤ V j ∧ V j ≤ 2*Real.sinh (r j) := by
    filter_upwards [bounds,tendsto_atTop.mp hs (R+3)] with j hj ht
    exact hballs (θ j) hj.1 (by linarith [hj.2.1] : 2 ≤ s j-r j) hj.2.2.le
  exact hl.squeeze' hu (pair.mono fun _ h => h.1) (pair.mono fun _ h => h.2)

end RicciFlowStacksProject
end

#print axioms RicciFlowStacksProject.cusp_height_difference_le_distance
#print axioms RicciFlowStacksProject.cusp_vertical_distance
#print axioms RicciFlowStacksProject.cusp_interval_distance_bounds
#print axioms RicciFlowStacksProject.cusp_ball_interval_approximation
#print axioms RicciFlowStacksProject.cusp_ball_slab_bounds
#print axioms RicciFlowStacksProject.cusp_angular_volume_density
#print axioms RicciFlowStacksProject.cusp_volume_image_at_positive_height
#print axioms RicciFlowStacksProject.cusp_slab_volume
#print axioms RicciFlowStacksProject.cusp_symmetric_slab_volume
#print axioms RicciFlowStacksProject.cusp_ball_volume_area_bounds
#print axioms RicciFlowStacksProject.deep_cusp_ball_volume_per_area
